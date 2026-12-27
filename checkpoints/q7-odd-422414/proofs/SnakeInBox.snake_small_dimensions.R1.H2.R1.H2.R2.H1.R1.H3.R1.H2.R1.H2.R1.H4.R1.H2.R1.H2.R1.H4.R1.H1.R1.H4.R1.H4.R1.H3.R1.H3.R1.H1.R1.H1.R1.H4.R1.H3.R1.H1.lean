import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577934 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524493969) (lf 6510338079) (lf 131951865233436)) (node (lf 113811198697607) (lf 68723570860061) (lf 130307900334283) (lf 548918)) (node (lf 711654513434574986) (lf 58829979607051) (lf 576527280542384184) (lf 15369683030)) (node (lf 783718705347707014) (lf 6241820693) (lf 3318163) (lf 783718705347707014))) (node (node (lf 10134610055) (lf 102816485367955) (lf 106993846205060452603936802) (lf 126454441230366)) (node (lf 12013723795) (lf 1515697) (lf 132507057627309) (lf 113262180548666)) (node (lf 10671546511) (lf 1695823) (lf 8255266875) (lf 15033213024)) (node (lf 58827026571307) (lf 14430036119) (lf 102264245534736) (lf 58827026571307))) (node (node (lf 11476787339) (lf 12685058197) (lf 61029808136231) (lf 14362632278)) (node (lf 47830836371463) (lf 1876169) (lf 132507057660081) (lf 737347)) (node (lf 1843357) (lf 53331750412361) (lf 909375) (lf 1015909)) (node (lf 4094009387) (lf 136904298930391) (lf 10200834072) (lf 4094009387))) (node (node (lf 43433863536651) (lf 16711622809) (lf 66527500755017) (lf 102266258800686)) (node (lf 7969822186296669536392) (lf 1646665) (lf 2007157) (lf 1015875)) (node (lf 1482915) (lf 8855446076609772716176) (lf 3195173) (lf 16644014200)) (node (lf 4058562945234340462606) (lf 4501428942383386017818) (lf 10201563160) (lf 4058562945234340462606)))) (node (node (node (lf 1597575) (lf 132503030849681) (lf 6376054815) (lf 10940039198)) (node (lf 1187857) (lf 12685107357) (lf 129758144512202) (lf 737334)) (node (lf 414364153013288980) (lf 927853687049044106) (lf 16712016089) (lf 133055269191766)) (node (lf 3825606697) (lf 14295916693) (lf 3211625) (lf 3825606697))) (node (node (lf 13355901063) (lf 837768498751226002) (lf 8634112179769926238370) (lf 136350046027806)) (node (lf 7748434236364146507923) (lf 614467) (lf 7584211047) (lf 12483076154)) (node (lf 15100797085) (lf 4058707078016750108686) (lf 4722929499901061333052) (lf 131956428636256)) (node (lf 90068884478223274941366282) (lf 48934106603545) (lf 117657408552976) (lf 90068884478223274941366282))) (node (node (lf 13624500363) (lf 279253966913945622) (lf 15638257891) (lf 1876003)) (node (lf 87421443301511) (lf 1026937276964864194) (lf 132506990543024) (lf 1876035)) (node (lf 1008893188419813520) (lf 62128917192777) (lf 8658067569) (lf 133056342933606)) (node (lf 12684992683) (lf 123709622493337) (lf 10201096216) (lf 12684992683))) (node (node (lf 96216999387275) (lf 4501284810151336230938) (lf 136905372803273) (lf 117659421818926)) (node (lf 50031738724379) (lf 14027399367) (lf 134706483601589) (lf 123159127523406)) (node (lf 1482925) (lf 63228026216531) (lf 3326251) (lf 1482925)) (node (lf 96218744414351) (lf 68725987057755) (lf 95667980976156) (lf 96218744414351)))) (node (node (node (lf 1335443) (lf 16174686377) (lf 4722803383716721393744) (lf 10603749406)) (node (lf 7674638247921714299016) (lf 4228341815) (lf 129207784521898) (lf 15435874358)) (node (lf 17044242358287) (lf 7315497035) (lf 8389615731) (lf 827482)) (node (lf 11342766217) (lf 9003002018649834406036) (lf 3187075) (lf 11342766217))) (node (node (lf 900812294652559497) (lf 4094107701) (lf 860261) (lf 442403)) (node (lf 1237015) (lf 1663171) (lf 7449960527) (lf 131953878499386)) (node (lf 1302673) (lf 113813078204559) (lf 1056891) (lf 15435874405)) (node (lf 102816082649227) (lf 48934106505241) (lf 126453501706256) (lf 102816082649227))) (node (node (lf 17043571204107) (lf 66524279136309) (lf 128108608413863) (lf 15436374118)) (node (lf 711652314142883974) (lf 47834057990151) (lf 63228563054643) (lf 15436636262)) (node (lf 417827) (lf 123709085573321) (lf 8657969249) (lf 133056611369066)) (node (lf 15906349229) (lf 136903761928345) (lf 10201284632) (lf 15906349229))) (node (node (lf 96217938927759) (lf 103916399583387) (lf 9150634525732254580904) (lf 15369355310)) (node (lf 50029859659787) (lf 15638077641) (lf 2040039) (lf 128656685744206)) (node (lf 1368103) (lf 133604958691475) (lf 3178821) (lf 1368103)) (node (lf 96768768655502) (lf 53332555702301) (lf 13087506460) (lf 96768768655502)))) (node (node (node (lf 1006706695) (lf 63225610018867) (lf 15101272273) (lf 10603937822)) (node (lf 3422773267) (lf 4228309023) (lf 68727060930605) (lf 16643981366)) (node (lf 423372451913842702) (lf 14832771277) (lf 8255332459) (lf 16107044954)) (node (lf 15637881001) (lf 423386749323591702) (lf 86871082516496) (lf 15637881001))) (node (node (lf 2885902347) (lf 16443154611) (lf 1908965) (lf 1597475)) (node (lf 30238650327059) (lf 1646787) (lf 7449731119) (lf 13825065027)) (node (lf 1286297) (lf 114363102445710) (lf 1007727) (lf 16108003440)) (node (lf 6862972516324592599178) (lf 66526963769369) (lf 136349106503696) (lf 6862972516324592599178))) (node (node (lf 25840603766799) (lf 12416622745) (lf 15503777959) (lf 16241680498)) (node (lf 963857191810515078) (lf 118211393151111) (lf 549502383035138098) (lf 16107724912)) (node (lf 1466531) (lf 132506252353741) (lf 3293443) (lf 136355548954736)) (node (lf 61026049777679) (lf 67626072694811) (lf 128653061865496) (lf 61026049777679))) (node (node (lf 113810124955787) (lf 103366643826842) (lf 59930565173323) (lf 133052584837166)) (node (lf 102814874558611) (lf 1663051) (lf 1892567) (lf 13825441870)) (node (lf 56628540137479) (lf 1744981) (lf 3211591) (lf 56628540137479)) (node (lf 62125695688721) (lf 121510263619740) (lf 123155772080156) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 6376087639) (lf 133051376877596)) (node (lf 113811198828687) (lf 68723570810909) (lf 130307900334251) (lf 1597494)) (node (lf 837755303000948874) (lf 99740291179273090748661770) (lf 576527280542253112) (lf 126458199326806)) (node (lf 1035923583082487970) (lf 14564368595) (lf 3260771) (lf 1035923583082487970))) (node (node (lf 11208351879) (lf 133603213615283) (lf 106994141352965631956762658) (lf 128653464518686)) (node (lf 14161207443) (lf 12617973936) (lf 1067481769849749676) (lf 117660227125306)) (node (lf 87421510402190) (lf 44535523139655) (lf 8255135803) (lf 15369764960)) (node (lf 58827831894059) (lf 972895731106496662) (lf 9664225296) (lf 58827831894059))) (node (node (lf 13624270987) (lf 16443220149) (lf 495453140528414790) (lf 1335386)) (node (lf 47832447049751) (lf 1745101) (lf 132506789224625) (lf 1597530)) (node (lf 1253521) (lf 62128917192783) (lf 778303) (lf 1876092)) (node (lf 3020251149) (lf 123709622509721) (lf 95667712540696) (lf 3020251149))) (node (node (lf 25840603750407) (lf 1116994424494424216) (lf 108807751488355205353373736) (lf 11677491246)) (node (lf 1269787) (lf 7047028807) (lf 68727597867123) (lf 1597564)) (node (lf 1417385) (lf 1728595) (lf 3309861) (lf 1417385)) (node (lf 97318524510375) (lf 1810525) (lf 86871887822876) (lf 97318524510375)))) (node (node (node (lf 1204363) (lf 11879686289) (lf 6375989279) (lf 95668115193886)) (node (lf 360297316978098184) (lf 12685058205) (lf 129758144512170) (lf 15033172022)) (node (lf 414364153013288972) (lf 1053954476615417994) (lf 16712016057) (lf 136353804124246)) (node (lf 7046897705) (lf 16443449557) (lf 3244397) (lf 7046897705))) (node (node (lf 13356032135) (lf 1089970077883973778) (lf 8929260084949279064226) (lf 10604216350)) (node (lf 1220629) (lf 680003) (lf 7584211023) (lf 15369453626)) (node (lf 10671562897) (lf 114912858300615) (lf 4722929499901061201980) (lf 133055940280416)) (node (lf 102816082665643) (lf 53332287348809) (lf 9664413712) (lf 102816082665643))) (node (node (lf 42333143965709) (lf 279253966913847318) (lf 128108608643239) (lf 1335397)) (node (lf 118207768879239) (lf 1630279) (lf 132506722107568) (lf 1597541)) (node (lf 1335331) (lf 62128917192721) (lf 8658067553) (lf 136354877866086)) (node (lf 15906218155) (lf 136903762026649) (lf 13087473688) (lf 15906218155))) (node (node (lf 87420906365063) (lf 4501284810151336165402) (lf 136905372803241) (lf 11677679662)) (node (lf 32437673615379) (lf 14564270279) (lf 136905641074869) (lf 13825253454)) (node (lf 1876141) (lf 50033618214931) (lf 3277107) (lf 1876141)) (node (lf 792729753094504590) (lf 53332555816989) (lf 10469425180) (lf 792729753094504590)))) (node (node (node (lf 1597587) (lf 132503030800529) (lf 576514084926357592) (lf 13087522846)) (node (lf 1812111379) (lf 4228341807) (lf 1941613) (lf 15704342582)) (node (lf 423355409148067854) (lf 6241787981) (lf 8389615723) (lf 1876058)) (node (lf 15637749927) (lf 1761367) (lf 3219847) (lf 15637749927))) (node (node (lf 2885787659) (lf 7852204085) (lf 893029) (lf 1335350)) (node (lf 30238650343447) (lf 1728707) (lf 7449960495) (lf 133053390143546)) (node (lf 15100797073) (lf 114363102478534) (lf 1056879) (lf 15436914790)) (node (lf 129205167055019) (lf 66526426882073) (lf 128652524994576) (lf 129205167055019))) (node (node (lf 25839664226315) (lf 31339772715033) (lf 15504007367) (lf 15704342563)) (node (lf 963857191877664914) (lf 98531217785703672605851654) (lf 549502933931933778) (lf 15704342595)) (node (lf 811043) (lf 132505178595529) (lf 3162371) (lf 136355146301546)) (node (lf 15906218125) (lf 9150593986187843240136) (lf 123155503644696) (lf 15906218125))) (node (node (lf 113810124972175) (lf 102816351084699) (lf 9150666052578913616040) (lf 126455514972206)) (node (lf 50031738740763) (lf 14027399305) (lf 2040023) (lf 131955220676686)) (node (lf 30239724216359) (lf 133605092909203) (lf 3227973) (lf 30239724216359)) (node (lf 96218677297294) (lf 68725987057693) (lf 113260167282716) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 63225878470707) (lf 123709823844560) (lf 123155906297886)) (node (lf 5570256915) (lf 4228243487) (lf 110016382146554406048989228) (lf 1015862)) (node (lf 3468267126078467915790) (lf 15906513101) (lf 8255332443) (lf 16241279066)) (node (lf 15637749897) (lf 423386749323493398) (lf 10939924496) (lf 15637749897))) (node (node (lf 5033385995) (lf 12685090997) (lf 1941733) (lf 1597603)) (node (lf 47830836371475) (lf 1679555) (lf 1974385) (lf 13826023502)) (node (lf 15100780697) (lf 113813011087502) (lf 1007711) (lf 16241279077)) (node (lf 8633913991695816810658) (lf 123709622509781) (lf 9664692240) (lf 8633913991695816810658))) (node (node (lf 43432789811215) (lf 16711622837) (lf 1044962122311188646) (lf 16644333688)) (node (lf 48932092846089) (lf 127007486173319) (lf 16443662563) (lf 16241942642)) (node (lf 1859747) (lf 132506252353737) (lf 3326211) (lf 16107143280)) (node (lf 4058562945784431853606) (lf 4501428942933745877066) (lf 131951596797976) (lf 4058562945784431853606))) (node (node (lf 113811198697611) (lf 103366643761306) (lf 4501501009324950700074) (lf 136351119769646)) (node (lf 102814874558603) (lf 50033081294923) (lf 136355684073686) (lf 14362034262)) (node (lf 96218610196615) (lf 5973385299) (lf 3162443) (lf 96218610196615)) (node (lf 11879702701) (lf 6510338139) (lf 15369207836) (lf 11879702701))))) (node (node (node (node (lf 1204359) (lf 11879702673) (lf 6376087631) (lf 136349911810076)) (node (lf 6420178585566483398790) (lf 12685107381) (lf 130307900137643) (lf 13825065014)) (node (lf 837756402512576650) (lf 129206509478091) (lf 576527279736946744) (lf 128657222615126)) (node (lf 1035920284480454790) (lf 14832804051) (lf 3309923) (lf 1035920284480454790))) (node (node (lf 13355835527) (lf 133602810945683) (lf 106994141370980030466244642) (lf 131951999451166)) (node (lf 12013756563) (lf 1597507) (lf 1080994217999302828) (lf 12482986042)) (node (lf 10671595665) (lf 4058707078566841499718) (lf 68727329366109) (lf 126458870415456)) (node (lf 58827026554891) (lf 1777753) (lf 13087408144) (lf 58827026554891))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 495453140528414758) (lf 15033172003)) (node (lf 87421443301523) (lf 1876173) (lf 132506990739664) (lf 15033172035)) (node (lf 1843353) (lf 53331750412305) (lf 576527829895462974) (lf 128658296356966)) (node (lf 7315365933) (lf 136903762043081) (lf 10200989720) (lf 7315365933))) (node (node (lf 43433863536647) (lf 1531963) (lf 136905372803303) (lf 13087653934)) (node (lf 32437673631771) (lf 5973352521) (lf 68727597867061) (lf 117661569302606)) (node (lf 1482921) (lf 50033618231379) (lf 3326245) (lf 1482921)) (node (lf 97318524510351) (lf 53332555817045) (lf 10469269532) (lf 97318524510351)))) (node (node (node (lf 1335435) (lf 16174686381) (lf 1843297) (lf 10603642910)) (node (lf 14026940559) (lf 12684992669) (lf 1062978719843958954) (lf 827446)) (node (lf 14832345243) (lf 1053955576127045770) (lf 136905641238713) (lf 14362312790)) (node (lf 11879653543) (lf 14564368533) (lf 3285391) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 8929278099347788546210) (lf 11677319203)) (node (lf 117108257235091) (lf 811075) (lf 7584210991) (lf 126456320278586)) (node (lf 1302681) (lf 114912858300559) (lf 4722929499900524331068) (lf 136354475212896)) (node (lf 129204361732267) (lf 66526963769431) (lf 123154966773776) (lf 129204361732267))) (node (node (lf 918828892453707914) (lf 279253416822489110) (lf 15638257863) (lf 1876131)) (node (lf 118208171532435) (lf 56630151028807) (lf 1085497268139327664) (lf 1876163)) (node (lf 319523) (lf 123709085573325) (lf 8658034801) (lf 15436054630)) (node (lf 12685025453) (lf 136904298930377) (lf 113259898847256) (lf 12685025453))) (node (node (lf 96216999387271) (lf 4501284809600976371738) (lf 132506789159081) (lf 123156980039726)) (node (lf 50029859659795) (lf 15638012103) (lf 1103514964915290292) (lf 15369617486)) (node (lf 1876149) (lf 63228026183699) (lf 3309875) (lf 1876149)) (node (lf 96768768688294) (lf 68725718605853) (lf 102265050841116) (lf 96768768688294)))) (node (node (node (lf 873787397950750854) (lf 16174686353) (lf 576514084926357584) (lf 113260301500446)) (node (lf 3422740499) (lf 4228341791) (lf 68727060930667) (lf 16107044918)) (node (lf 423372451913875478) (lf 14027432139) (lf 8389615707) (lf 15435874394)) (node (lf 12416589993) (lf 48934106587159) (lf 83572547584016) (lf 12416589993))) (node (node (lf 1812062219) (lf 12416622771) (lf 958565) (lf 12482723875)) (node (lf 47830836387863) (lf 1859779) (lf 7449927759) (lf 136351925076026)) (node (lf 1843359) (lf 936862535504150670) (lf 1056863) (lf 15704342629)) (node (lf 129204361715851) (lf 66526963769429) (lf 131951059927056) (lf 129204361715851))) (node (node (lf 43431850270731) (lf 66524279136297) (lf 15504007335) (lf 15704809578)) (node (lf 963853893275631750) (lf 118211393167559) (lf 549502933931933746) (lf 15705071722)) (node (lf 1368227) (lf 132506252353743) (lf 3187075) (lf 15704490090)) (node (lf 1433647) (lf 9150562459341049888920) (lf 15369175064) (lf 1433647))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 1925227) (lf 128654538260526)) (node (lf 87421711769747) (lf 15638143177) (lf 1990887) (lf 133054732320846)) (node (lf 30239724199943) (lf 963886882651390098) (lf 3293509) (lf 30239724199943)) (node (lf 1450033) (lf 123709890928797) (lf 117658213859356) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 63225610002451) (lf 1859683) (lf 10604027934)) (node (lf 12013707411) (lf 1548473) (lf 132507057873101) (lf 12482797626)) (node (lf 10671579287) (lf 15906611405) (lf 8255332411) (lf 16643981402)) (node (lf 1400875) (lf 423386199232135190) (lf 95667175669776) (lf 1400875))) (node (node (lf 13624254603) (lf 12416622741) (lf 2007269) (lf 13825761358)) (node (lf 47832446984211) (lf 1679561) (lf 62129856946257) (lf 14362001475)) (node (lf 1286289) (lf 1712209) (lf 1007679) (lf 16242221170)) (node (lf 8633859947400709554314) (lf 136903762043093) (lf 85772107743256) (lf 8633859947400709554314))) (node (node (lf 43433863553039) (lf 12416524441) (lf 1908841) (lf 1335420)) (node (lf 396347555212083220) (lf 7896134315035445444742) (lf 16309313715) (lf 16643981379)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 3350935) (lf 136355683172466)) (node (lf 4058562945784431853582) (lf 4501428942933745877018) (lf 133051108442136) (lf 4058562945784431853582))) (node (node (lf 96217938911367) (lf 102816283967642) (lf 4501501009324950503466) (lf 11677958190)) (node (lf 102815008776339) (lf 58829979639883) (lf 2039929) (lf 123159664394326)) (node (lf 127005338443943) (lf 6241820755) (lf 3342667) (lf 127005338443943)) (node (lf 132503030849709) (lf 6510338135) (lf 126454307012636) (lf 132503030849709))))) (node (node (node (node (lf 1335431) (lf 16174686383) (lf 6376087583) (lf 10469998620)) (node (lf 7600770206283894702214) (lf 12685107373) (lf 129207851638955) (lf 14362001462)) (node (lf 1286173) (lf 129206509461643) (lf 16712114409) (lf 131955757547606)) (node (lf 1384489) (lf 16443416787) (lf 3342691) (lf 1384489))) (node (node (lf 11208417415) (lf 133603213598867) (lf 133606435250403) (lf 133051511095326)) (node (lf 14161240211) (lf 581699) (lf 7584211051) (lf 123157785346106)) (node (lf 1302685) (lf 4058707078566841499662) (lf 4722929499901061333084) (lf 128657893703776)) (node (lf 90067113590792198824411146) (lf 53332287348821) (lf 113259361976336) (lf 90067113590792198824411146))) (node (node (lf 13624369291) (lf 279253966913945638) (lf 495452590436827174) (lf 15033720928)) (node (lf 118207768879251) (lf 1876181) (lf 132506990739632) (lf 15033983072)) (node (lf 1843345) (lf 62127843434513) (lf 8658067577) (lf 131956831289446)) (node (lf 11879686315) (lf 136904298930389) (lf 102264782405656) (lf 11879686315))) (node (node (lf 43433863667727) (lf 4501284810151336230954) (lf 132506789404841) (lf 113261375242286)) (node (lf 50029859676187) (lf 5436416009) (lf 136905641320629) (lf 13825163342)) (node (lf 1876137) (lf 63228026200147) (lf 3309867) (lf 1876137)) (node (lf 97318524477583) (lf 53332555817037) (lf 10940022812) (lf 97318524477583)))) (node (node (node (lf 1597579) (lf 11879653521) (lf 53332555800657) (lf 102265185058846)) (node (lf 14027202705) (lf 851282596235411612) (lf 129758144315562) (lf 1876022)) (node (lf 1302559) (lf 5436448843) (lf 1121530463204868280) (lf 15033172058)) (node (lf 12416524455) (lf 16443482325) (lf 3252619) (lf 12416524455))) (node (node (lf 900812294115631238) (lf 3825639475) (lf 827491) (lf 11678277678)) (node (lf 954848893111279762) (lf 1630403) (lf 7449960551) (lf 128655343566906)) (node (lf 15100797081) (lf 114912858267791) (lf 4612235521360850026556) (lf 15033401440)) (node (lf 129205167038635) (lf 53332287348761) (lf 15369109520) (lf 129205167038635))) (node (node (lf 1171471) (lf 1515577) (lf 15638257831) (lf 15435874339)) (node (lf 118208171532423) (lf 56630687948871) (lf 1990771) (lf 15435874371)) (node (lf 352291) (lf 132505178595533) (lf 8658034785) (lf 131957099724906)) (node (lf 15906250925) (lf 123709622395033) (lf 117657945423896) (lf 15906250925))) (node (node (lf 113809185431687) (lf 103916399648939) (lf 8855486620552901755048) (lf 11677769774)) (node (lf 32437673615371) (lf 14564335817) (lf 2040051) (lf 126457662455886)) (node (lf 1026919682631073954) (lf 102157552558725185994768402) (lf 3350935) (lf 1026919682631073954)) (node (lf 96768768688270) (lf 53332555767837) (lf 10469531676) (lf 96768768688270)))) (node (node (node (lf 1105927) (lf 1466419) (lf 576514084926324816) (lf 117658348077086)) (node (lf 5570224147) (lf 4228309039) (lf 68727060930637) (lf 16241279030)) (node (lf 423372451913875470) (lf 15906480331) (lf 8389615675) (lf 15704342618)) (node (lf 15637815465) (lf 423386749323591750) (lf 85771570872336) (lf 15637815465))) (node (node (lf 5033287691) (lf 12685058227) (lf 1876195) (lf 12483584058)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 7449927727) (lf 12483264570)) (node (lf 10537345169) (lf 114363102478478) (lf 1056831) (lf 15705350250)) (node (lf 129205167022219) (lf 66526963769417) (lf 133050571571216) (lf 129205167022219))) (node (node (lf 43431850270727) (lf 66524279136281) (lf 127008828350631) (lf 16107044899)) (node (lf 963857191877664902) (lf 127008023109831) (lf 549502933931802674) (lf 16107044931)) (node (lf 1400995) (lf 132505178595473) (lf 3195139) (lf 133057014022256)) (node (lf 61026049810471) (lf 51133398278171) (lf 126454038577176) (lf 61026049810471))) (node (node (lf 96217938911371) (lf 103366643826858) (lf 61030211084363) (lf 131953073193006)) (node (lf 102815008792731) (lf 15638012041) (lf 1990871) (lf 136353267253326)) (node (lf 56628540203047) (lf 1089987672217763986) (lf 3342661) (lf 56628540203047)) (node (lf 26941189333009) (lf 123709890863261) (lf 10469720092) (lf 26941189333009)))) (node (node (node (lf 11208302727) (lf 92487031319405306755432466) (lf 63229100089443) (lf 15369224222)) (node (lf 10403111059) (lf 1548465) (lf 132507057873069) (lf 13087752250)) (node (lf 10671579279) (lf 15906480269) (lf 8255266907) (lf 1015898)) (node (lf 32438747504683) (lf 14564384967) (lf 9664118800) (lf 32438747504683))) (node (node (lf 10403045515) (lf 16443187381) (lf 1892455) (lf 14362001443)) (node (lf 30238650327047) (lf 1745097) (lf 132507057856689) (lf 14362894422)) (node (lf 15100780689) (lf 53331750412365) (lf 909407) (lf 16644874360)) (node (lf 8633913990596238000266) (lf 123709622509769) (lf 86871619387416) (lf 8633913990596238000266))) (node (node (lf 25840603750411) (lf 16711622825) (lf 66528037642343) (lf 11677384750)) (node (lf 396347555212083208) (lf 8486466154191170060422) (lf 1099011914909499570) (lf 16644595832)) (node (lf 1417379) (lf 8265082710607389065360) (lf 3178789) (lf 16241361010)) (node (lf 4058562945784431820814) (lf 4501428942933745811482) (lf 136349643374616) (lf 4058562945784431820814))) (node (node (lf 113810124955783) (lf 1548349) (lf 4501501008774590709802) (lf 12482723894)) (node (lf 102815008776331) (lf 50033081278475) (lf 576527280542384216) (lf 14362124374)) (node (lf 127005338427527) (lf 7852433491) (lf 3342675) (lf 127005338427527)) (node (lf 11879702697) (lf 6510338127) (lf 128653330300956) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c25583ff0649 0x12a425586ee8ec7 0x1d9e17782c88ecb 0x1da619d82e9066d) (w 0x1dae3a384ad0ce5 0x1dac25484b70ced 0x1db60bb84468ed7 0x4523b7c3b90bad)) (q (w 0xee42ed477181e6 0x1c923b9c7590e52 0x1a9a3b7c74b0ede 0x117c27f477581e6) (w 0x1c5407986ac8eef 0x1d1c1a585b08ef3 0x18941a585988ef7 0x1dfe25485448efb))) (q (q (w 0xce43b3c3150ecd 0x1e0e0d981f28f03 0x76a3c2c17703b5 0xfac30041db833a) (w 0x3f413c47878e32 0x182c0d9860e8f13 0x1e361a584168f17 0x1e3e28f85210d49)) (q (w 0x1e4625384af0e8d 0x1e4e1fd83fd0df5 0x1e5637e84030e1d 0x3cc08b47938f26) (w 0x1e063c0833a8f2f 0x1e661fd84010c31 0x1e6438784070c35 0x1e6e1d684168f33)))) (q (q (q (w 0x1e760ac82270029 0x1e7e176845108e1 0x1e860f78043091d 0xa643d1c0b30231) (w 0x1e9e1aa84c48f4b 0x523d4c25902dd 0x1a123d5c6bf0c82 0x44a3d6c65f0106)) (q (w 0x100c30c41138802 0x1ec6148860e8f5f 0x1ece35285150d6d 0x190e36186430029) (w 0x1ed632e86e30029 0x1ede32386c70029 0x18de34f86370029 0x159415b855d0aed))) (q (q (w 0x1eee16b83328f73 0x1b9a3d4c25d0f51 0x1ba23dec66b0106 0x19b23dfc7b700f2) (w 0x92a3e0c6e90106 0x20c33447c3849e 0x1f163e083fd0dca 0x521a6c34d0591)) (q (w 0xfec38f464d8c9a 0x18cc00a47c78e5e 0xeb434c46338d06 0x5ba3e4c68b0d0e) (w 0x1904334828503fe 0x1f2e0e686a30e02 0x14aa3e6c08303dd 0x19040b747cf8a22))))) (q (q (q (q (w 0x15c415b47d18e02 0x1d0c32e816e8fa7 0x5742ae85648cbb 0x10241fe861a8abb) (w 0x3fc07e86428acb 0x1f5e0d981ec8fab 0x1f6607f80770245 0x1f6e07f80fd0029)) (q (w 0x48a3eec1b3091d 0x81c15147df8106 0x1f8e1fe84148fc3 0xf723f2c5470c55) (w 0x151c39647e786d2 0xabc16f47e98a96 0x1abc29187168fd7 0x1ebc30b478f8f1e))) (q (q (w 0x102420386fa8f5f 0x129c31147af8f5e 0x12d430a47ed8c4a 0x101c38e47ef8c42) (w 0x199400a47f18c52 0x12d438147f38c5e 0x18f400a47f58dca 0x100430b463d8d76)) (q (w 0x188a2b2c5650dfa 0x1c3a3fbc627083e 0x7ba3fcc5f901ce 0x1ff603d87fb8362) (w 0x132a3ffc29b03bd 0xbc423848018326 0x1d3a401c4c9098e 0x17f2402c4af0952)))) (q (q (q (w 0x201e356862101ca 0x202617782f50995 0x3c023848f0859 0x19a41d6867a9017) (w 0x19b42598726901b 0x1cbc1f6870e901f 0x74424748118bf2 0xc6c252448f8392)) (q (w 0xb0c1b048138876 0x138c2814815857e 0x206616d8338902f 0x206e0b1816904c5) (w 0x8aa40ec3930f25 0x207e13b827b014a 0x19b40bb805903c1 0x14fc40f819d0356))) (q (q (w 0x1c9434586470a86 0x208610d8268903f 0x207c35380e50502 0x9643d4861b0bf2) (w 0x150c29d812d0272 0x1cac34587230c8e 0x14ec26a47a9853a 0x1c9c392841f103f)) (q (w 0x208e396872f09c6 0xce419d83150615 0x101401586e9104b 0x1f6c08f870f03e2) (w 0x1ea440d81bd0f32 0x11415086470d8e 0x16b409887988f53 0x1a9c13c82770f52)))))) (q (q (q (q (q (w 0xa7441182170436 0x13dc395868b09f2 0x1ea6397881d0dfa 0x132c263831b0945) (w 0x40a40ec1670332 0xb640164823800a 0xabc15983a2805b 0x1a240bb8714904f)) (q (w 0x20ae1dc85029053 0x14ec416c21b09a9 0x20c610b84d4905f 0x52419c49508f9) (w 0x128a41ac0cf019a 0x131c1a784a38876 0x13dc3a448378996 0x13d4384483989f2))) (q (q (w 0x9e241cc8390e06 0x174241dc2350476 0x1c6c271812d1056 0x93c29a879309ee) (w 0x1f1c3cc87a907f6 0x1ea63d483fb0e3a 0x78241ec21b0499 0x68c0f0483f833a)) (q (w 0x6f2420c5430a7e 0x210e13c827d0392 0x1ea63d484f30f25 0x1e403f87db1085) (w 0x210e202870e80f3 0x1b1c03c88458dd2 0x16442a948478c8e 0x574000855f1093)))) (q (q (q (w 0x1e620d2c1a1034a 0x13c42086a7108e 0x1682423c21703aa 0x212e350860f00e6) (w 0x1e643ea806b0b55 0xffc1fd884b04fa 0x5c0d2406b8802 0x47c0ea8611010a)) (q (w 0x85c0a8827d007e 0xfec352484b833a 0x187403c86ea909b 0x2134425864b0d96) (w 0x674035808903ee 0x87410c81e103be 0x13c2a1853f1082 0x10041ff821703aa))) (q (q (w 0x1ae42383fb0e36 0x1bc431180790d5d 0x1d441ff84010436 0x1ac39386d50caa) (w 0x1e4a035c21703aa 0x132a035c06b09ee 0x138c3144089865a 0x150c035824683ef)) (q (w 0x187642187c080d7 0x18741fd83ff0f79 0x1ae035861d8f32 0x1ae03581770c39) (w 0x1ac39284f90f29 0x1a8c04180788c3b 0x159432086bf0dca 0x1c5203cc3fd07fe))))) (q (q (q (q (w 0x18743c983fb09f2 0x13c4385406b80d6 0x20e4386870309c6 0xfec03586888c3b) (w 0x1bae0b884468c97 0x1ae035864b0d15 0x1cb409682570ba5 0x174c09687988c97)) (q (w 0x13cc345872d04ae 0x18523cac06b0f26 0x4b42e847bd8f7a 0x95c3ca83fb0f32) (w 0x13e4385406b80d6 0x1c0a421c74b1083 0x210e42184f109e6 0x14ec417883100f1))) (q (q (w 0xff40358843083e 0x13cc38e48318f2a 0x1ac3ca83fb1062 0x1c7427187c680d7) (w 0x7de0fb862a9063 0xa1c0b7846b106d 0x1c1c03c86a3046e 0x7d40fc81a30546)) (q (w 0x150c29f81df03c2 0x1904380804f0f52 0x1b9403985a90f8a 0xff4279856507fe) (w 0x15943e281770f2a 0x20c427e84f31086 0xffc1fe871700d6 0x1c22035c79507f6)))) (q (q (q (w 0x1c2a03cc4ef09e6 0x1e43ae856589ee 0x1e4c27b871a8c83 0x1e541fd806b0f53) (w 0x1a1c27b869680d7 0x20c614087ce8f8b 0x1e541fd806b0d11 0x15542a9800080d7)) (q (w 0xba617487ea8f2b 0x20aa41bc2170499 0x1254296482b84ae 0x212e10384ca908f) (w 0x135a426c0290671 0x86c133484f89c6 0x214e12b824a90a3 0xba619d82e9066d))) (q (q (w 0x21560f7819d04d5 0x7cc0f881c7037d 0x216610b824890af 0x7ca42dc1710495) (w 0x215e42b815502ae 0x60a42ec41f08fd 0xbcc018418382aa 0xa8a016c183005a)) (q (w 0x58c0b28211051e 0xfec1ff86e68063 0x20ac2e84183908a 0x1a2429a8845825a) (w 0x1c6c279871d09c6 0x207a42fc4f707f6 0x107c279872d09c6 0x1cac27c87250e4e))))))) (q (q (q (q (q (q (w 0x1e4c3e3885f09ee 0x3fc16c8824903f 0x1243db48258fb6 0xe8406780cd0676) (w 0x85c412812304fa 0x138c41786a7103e 0x1cb4392872b083e 0x1b1c32387270d16)) (q (w 0x1ac3e3818310be 0x1e4c27b84f909e6 0x95c281406b8f32 0x20961a982c8903f) (w 0x1bda417c17703c1 0x48a42fc6e509e6 0x138c42248618162 0x1e4c27987c70e3a))) (q (q (w 0x1a243cc83fb0a6a 0x1ea61fd87a907f6 0x1f1e0ad84370855 0x149c249883f0915) (w 0x150c29f853b0a6a 0x138c36387c700d6 0x1cac39784f30e5a 0x13e4392817709ee)) (q (w 0x49c40887a90d16 0x1e64091804f0f82 0x1ea43c981830642 0x1efc183833a8f83) (w 0xe8406780cd106a 0xe8619086470d8e 0x1efe02280470921 0x3d440888310bf1)))) (q (q (q (w 0x14d43ed86a70f6e 0x1e6439786470d8e 0x191e093879881eb 0x874000805303c1) (w 0x157c2aa8553048e 0x5dc0c3825702ba 0x19b401685d30b5a 0x6740d9812d0262)) (q (w 0x124c0e282830916 0x17e408185270a56 0x14d419c86471022 0x19142a1853f0a76) (w 0x1439287210d8a 0x1efc07a82d9002e 0x1f0436384f90f8e 0x138c03587990742))) (q (q (w 0x1cac39784f30e5a 0x60c3d4868b09ee 0x1efc07a807f0f26 0x1cac27183a10f82) (w 0x13e427b872d0f8e 0x1e4c3cc818309e6 0x1ea439786c700d6 0x1cb4271872a805b)) (q (w 0x1242029c4f309ee 0x77a035c0410086 0xac0f840f582ee 0x61e0d981ee8307) (w 0x1a1a141c21b048d 0x86c26c43a189e6 0x13c4277842a8aa7 0x95c05982488aab))))) (q (q (q (q (w 0x191610d82488abf 0x191e0e481cd03dd 0x173a3c9c18d03dd 0x15ea3ccc257025a) (w 0x138c37c457b8b22 0x1ea61aa841a8b23 0x1f0603f80830fe5 0x48a418c3b30a09)) (q (w 0x140241ac07f004e 0x20c19b483f88be 0x13240cb8470908b 0xefc1644863898a) (w 0xf3416448658776 0x219e2498526879b 0x1112434c4e30a01 0xd441a6486b82ee))) (q (q (w 0x21b6041833a86a3 0x15c2437c3550665 0x15c615b80011092 0x77a1adc35b0591) (w 0x5720efc5a903f2 0x3a42fa47b98f72 0x100c33548498df6 0xfb429648718cd2)) (q (w 0x10a621b842890e7 0x1c6243ac4ef0cf5 0x2d408a48778a46 0x115c3e348798812) (w 0xfec2a5854490f7 0x13dc27c842a90fb 0xbec17f85708857 0xbfe072887885f7)))) (q (q (q (w 0x45243fc211098d 0x220e0798881852a 0x15c2442c0f307bd 0xb22443c36b06ca) (w 0xf32444c3cf0792 0xd641ad43c7878e 0xbf407383de86b3 0xbf423f435b8a3e)) (q (w 0xb2418d848c879b 0x9da246c2ef0ece 0x45a3b3c2390486 0x39408a488b80b6) (w 0xee4282488d852a 0xf7a448c45f111f 0x7ca449c51507d2 0x1dac2a247938f26))) (q (q (w 0x225e3c6859c912b 0x46244cc0b70735 0x151c33e489b80b6 0x227e061839a913b) (w 0x452450c3eb0825 0x19f2451c2990186 0xee420948a58a2a 0x22a61f48412914f)) (q (w 0xe6a455c345082d 0xfa429348ad859e 0x22c61f98412915f 0x1512459c2990a89) (w 0x19f245ac673096a 0x22bc33e48b787d2 0xada45cc8a509c2 0x22dc20945778aee)))))) (q (q (q (q (q (w 0x22f628b85449177 0x19da45fc2990cbd 0x117c22148c18eee 0x231633b876b1187) (w 0x14542708493115d 0x231433948c78cfa 0x232619e8414918b 0x19f4465c3e90821)) (q (w 0xb7c199833d101a 0x462466c4ef0cca 0x13c30580c30532 0x95c28248cf8cbe) (w 0x19b409a88ce91a3 0x21c416f833b119a 0x19ac33284f70cd2 0x233e28a8544919b))) (q (q (w 0x1292469c0e31125 0x151246ac4910396 0x6dc3ce48d7880a 0x235c148866111b3) (w 0x197c33284df0922 0x235e25a88d691b7 0xa4433087db04f9 0x236c26e848311ae)) (q (w 0x19f428a889f0c16 0x18bc40688b90cbe 0x101425a84930cca 0x17a23edc669059e) (w 0x4d430548b987da 0x197c46dc89f11af 0x237e20e88c491bb 0x2356161867111aa)))) (q (q (q (w 0x19b4167840511b9 0x13dc33484ef0fb6 0x19cc33588cd0cce 0x23861b582fa91bb) (w 0x170a471c12f0c15 0x239e1d988e5828a 0x19ec3ed866d11ba 0x199c27b866909de)) (q (w 0x1f6e339866b119a 0xc92460c8c10ce5 0x199c25a88cd859e 0xcf446088dd86aa) (w 0x19cc463866d0836 0x13bc33d866905f2 0x138427b88710cd6 0x19b21c7c38f0716))) (q (q (w 0x230640683b311ca 0x19ec27b8669071e 0x22a4335438f89de 0x23a633684f710e2) (w 0x19f2475c343082d 0xa6446b48e991d2 0x23be2a288ed8cbe 0x170c05b82570491)) (q (w 0x3a413443c98792 0xfd42f488f18502 0x27433083c90722 0x199c18380150f3a) (w 0x18bc28a88ef096a 0x19a432f86730cca 0x85c277867b09ee 0x23a433e84df11da))))) (q (q (q (q (w 0xe3c27b88710cd6 0x19a446087db0902 0xe3e277867b09ee 0xe4619b80250665) (w 0x14021e4c33d0821 0x231c33547db849e 0x231e1d9881e9183 0x230433681450b86)) (q (w 0x19ec27b86690cbe 0x22ea460c4e109de 0x13dc2778871101a 0xe6245dc66b0cda) (w 0x30c2a2811b07b2 0x13c03f860b0532 0xb2c16786670676 0x197c339876b11aa))) (q (q (w 0xe3c277867b0cd2 0xf6627b88710cd6 0x236a46ac3550721 0x13dc334865f059e) (w 0x19cc1ec88d50cce 0x22ec27b8871071e 0x22ce459860a87b3 0x19ec33488e707b1)) (q (w 0xf6645d84f709de 0xf7a459c8b30cbd 0x22cc07b85e907da 0x12940e8827b01c6) (w 0x19f433586710a2a 0x8a40b484a49167 0x19c4317876b1166 0x23442e14229800a)))) (q (q (q (w 0x844265814508ba 0x18bc111816f0cbe 0xd54277867b0ce2 0x50445c88849167) (w 0x22cc33088d70a2a 0xb0c114849f0cfa 0x239c27b88710cd6 0x1204242830909be)) (q (w 0x199445d83d905f2 0x13dc33480030586 0xe3c46084ef0cf6 0x227443a422989ea) (w 0x138429342298452 0xccc1c882de871f 0x20341a1841085bf 0x238a1ecc54907d2))) (q (q (w 0x106c47383d5113e 0x199c16783d90cda 0x21c416f867b0cd6 0x13dc277865f0cd2) (w 0xc6c18e83170ce6 0xb2433e849d0cee 0x13d433886650452 0xf6616783968453)) (q (w 0x21d618e831b0835 0x15123bbc4e10eed 0x2034209489f880e 0x15ce2b982b69167) (w 0x170c305812b112d 0x20341cc80b70186 0x19dc44e86690cbe 0x95c47248978cf6)))))))) (q (q (q (q (q (q (q (w 0x239c28248bb8cbe 0x21c444b866d1176 0x8a41b1867708be 0x13dc33484f50ce6) (w 0x225e277867b113a 0x19ec44e880d1151 0xb3c47383969183 0x230433687a90cce)) (q (w 0xe0c1c2866b10e2 0x225c24e867d0592 0x13bc33986690cf6 0x8a41b184f509ee) (w 0x452114c6650ce2 0xff420848978166 0xc1416f48c18686 0x2356164835111a3))) (q (q (w 0xada46dc0e307bd 0xfa433542b78aea 0xa6428a889e8aeb 0xc141e482de913f) (w 0x153427f43c98cce 0x153c20848e388be 0x2216291888491cb 0x12d4221c2cf0885)) (q (w 0x148c07483de91cf 0x23be28a889491d3 0xd82479c35510c5 0x1ce16f833b00e6) (w 0x122c24480490611 0x182a46fc8df11eb 0x22dc47248bf917e 0x218c19e866b11cb)))) (q (q (q (w 0x131c106816e91ef 0x199446f48f990fe 0x19cc33382cf0586 0x19a411484ef0cf6) (w 0x23841ee48df89ee 0x12d4223817907be 0x3dc45c4179859e 0xa1413c80e302f2)) (q (w 0x131c43f820d02de 0x1984473845d08c2 0x18bc31686630522 0x14541bc86710cde) (w 0x199c25a889f0c16 0x107426e85450cbe 0x19ec332851511ea 0x12d433e82c309de))) (q (q (w 0x19ac27b86690cce 0x5e6114867311be 0x235c3b5889f0cbd 0x5e433588f30cfa) (w 0x5e627782290ce2 0xde6333834311c9 0x197c14c88ef0cf9 0xa41b0833888c3)) (q (w 0x89c3e081230262 0x137c02488d904e6 0x9f21b0c48b0912 0x1cc17c848711a6) (w 0x107426e88c50596 0x1994148866106c2 0x203433b83790cbe 0x13dc277867b0586))))) (q (q (q (q (w 0x19b4230860b0452 0x1ce33e88ef02f2 0x23921b0c28904f1 0x5e4336880d067a) (w 0x13bc43184f70cf6 0x19ac03986710452 0x19cc25a88ce80e7 0x19f4335866711da)) (q (w 0x199403984f711aa 0x23041e441798ce2 0x19dc3348665116e 0x19b440688f70cd6) (w 0x19c403982c902f2 0x19ec27b82290cca 0x22ec280407389de 0x19cc33b845f09c2))) (q (q (w 0x21c403984ef0cf6 0xcf446e417989ee 0x19cc338817910c6 0x122417c84ef0cd2) (w 0x13dc438807309b6 0x117447c41798452 0xc5416484e909fe 0x20343bb867710c6)) (q (w 0x136c24481790cda 0x19c4317807309c2 0x19ec33982290cca 0x227427b887109de) (w 0x1312039c4ef0cf6 0x13d4039417988ca 0xde62a4854480e7 0x1f1a1e4c0e71115)))) (q (q (q (w 0xabc43d4461856a 0x10a60ad842889b7 0xdd20c0c1550301 0x10f427643758566) (w 0x10b60ad842c89d3 0x8aa16ec2af05b9 0xacc1bb422b82b2 0x6e60ab81b88567)) (q (w 0x6fa0ddc1570375 0x55c0de41bf82ae 0xc261588308837b 0x1e7a0c2c1550309) (w 0xac418543778872 0xc36158830c8617 0x11ca237c43908dd 0x10ec25244738872))) (q (q (w 0x11c621c8470894b 0x10aa276c15b0aa9 0x53c0d4442b82b6 0xc0e15483028353) (w 0x87a218c43108c5 0x10cc24d421f82a2 0xdbe155836e88c7 0xb4a0d3c14f034d)) (q (w 0x54c21142d3854e 0x10860a984208847 0x1e92212c1530849 0x153c41544018802) (w 0x155620388828937 0x1e32317c3fb1125 0x1e6438546618aa2 0x1dde28a887c8cef)))))) (q (q (q (q (q (w 0x157a3c6c15b1015 0x53c0d2455f8532 0x1e6614c8248834b 0xbea3cfc3fd0735) (w 0xa5417f42fb8552 0x1e9628a83da85ff 0x222a3e0c3ff082d 0xfec45447c78816)) (q (w 0x20ae15588869017 0xf72438c5510821 0x153c448487b87f6 0x220e1d7889890fb) (w 0x22acc5590001 0x155c000455b8ab6 0x155e2b0815c8003 0x20aec56302b9))) (q (q (w 0x164c2ab40018b26 0x15862c785728aaf 0x15622b1c58d0b05 0x160415b45598b02) (w 0x15a62b78568856f 0x522adc56f0ab5 0x58400a415582aa 0x56e0ad801482c3)) (q (w 0x520a5c14b0029 0x56400a415782ae 0x57e0af801482b3 0x522b7c6090029) (w 0x196400a45738ca2 0x160e2f380148b03 0x522c6c65b0029 0x166c00a458f8caa)))) (q (q (q (w 0x1e003816e802b 0x5ba006c00d02dd 0x18ec0b740118022 0x108e156842282df) (w 0x1092210c2ad0841 0x10bc2114425855a 0x108621784208847 0x1932212c42f0849)) (q (w 0xad421445938d9a 0x10b621b842c8b37 0x13b21bbc19306ed 0xad421544ed856a) (w 0x56e15a815a8857 0x5ba0a5c6390295 0x184c2b7416f8d9a 0x15ce36885728adf))) (q (q (w 0x160a2c0c6db0b01 0x1b7c2c645838be2 0x163e36a858e8b1b 0x228a00ac5a50029) (w 0x101c44245a58812 0x1826022878c8bcf 0xcca31dc54b1015 0x1614212464d8596)) (q (w 0x12bc17e88cc8ca3 0x196625785448cab 0x73c0b184710995 0x1b46431865b8946) (w 0x1e36006800702b1 0x1322405c51f0a89 0x3cc1344885863a 0x15b62ac856c910f))))) (q (q (q (q (w 0x202a445c0e70b49 0x10c185480b8962 0x128a448c3390666 0x224e26284cb039e) (w 0x21e244cc3ed06b5 0x30c08c489d81ce 0xdb61b682fa913f 0x101428d83dd07be)) (q (w 0x22a620f84429147 0x22e629684930991 0xf6c26984790a4d 0x22ee07483dc88f3) (w 0x10c00187eb0671 0x146c2a248c18616 0xecc05a8398918b 0x39c44b865e919b))) (q (q (w 0x5142f4860b0b86 0x2252469c141026a 0x8c0aa489589f2 0x182c1e485e891ab) (w 0xf621e4c141026a 0x138c47143d986d2 0x236628c854491af 0x19f246ec04f0675)) (q (w 0x125c3dc48df89c6 0xda426944978932 0x134e05a81188933 0xf723dcc49f098d) (w 0xf6a470c0e707da 0xc8c20848e58a36 0xda4191c39707b6 0x19e427b880c91cf)))) (q (q (q (w 0x23be27b867891db 0x149c3e781c508c5 0x45c00d88a2838b 0x17a430580e7022a) (w 0xd142ce81370256 0x4ae316866f082a 0x170a09bc4f910c5 0xedc1da83b90256)) (q (w 0x1352095c4130cf6 0x162c0e24463883a 0x22dc09541c58ac2 0x23ba2b0c8ed0257) (w 0xd4194458b8256 0x7417d879507be 0x1614212839b088e 0x104419f82b70fa6))) (q (q (w 0xb3c191836506d6 0x13d4339801d896a 0x19bc23a822905c2 0x4ac33c862d0cc6) (w 0x8a62b0858b0cd2 0xb441cd801b0651 0xd0419f882b05a3 0xf7c23e84110072)) (q (w 0x8a433a84b105fa 0xc8c316866f0926 0x8a62b0858b0cd2 0x23d400e84270ce5) (w 0x11d403982bd05c2 0x18b4331866f0cca 0xc8c1b186790642 0x11fc1678422803b))))))) (q (q (q (q (q (q (w 0x1e5401a80390652 0xadc3e9858505a2 0xf7c2088341067e 0x7433a84b105fa) (w 0xc8c1b583650452 0x198c337858b0cd2 0x762b0812b0c5a 0x7201cc4270911)) (q (w 0x19aa00ec66b116e 0x8aa00ec01d114a 0x9f413d8073846e 0x8a612b887c8257) (w 0x31e06580c70fe5 0x124424481af0949 0x16741e4866a8197 0x7600e866d028e))) (q (q (w 0x105215bc2fd064d 0xd0c20a42d187e6 0xbee24e848885c3 0xb22191c4690591) (w 0xb2219fc3c5077a 0x13121a0c3d10796 0x2941154365893a 0x721dec27704f6)) (q (w 0x19ac28d88b509e2 0xd9c1b643c58cf2 0xd961ac836486db 0xa8a1e4c0f30c5d) (w 0x13bc1e243cb850e 0xbe4326401d803a 0xe5a1e2c39707b6 0xbac16f43d186d2)))) (q (q (q (w 0x104c33644238666 0x1f4c2bd83028ac3 0x16161a584148af7 0x162e33a85190cb1) (w 0xeac1d3803b0af5 0xe9e1e283db07ba 0x10541d3830f07b5 0x7433386630cde)) (q (w 0xda428d84750cd2 0xe9e46484f30cd2 0xe9c33a84af1189 0x19e433584f10ce6) (w 0xda41e243a78cda 0x12440208336878b 0xc1417d462d860e 0x193627187ce85f7))) (q (q (w 0x225432cc51b0cd5 0xb5419588628ccb 0x31c1ed83630746 0xc4424483070cd6) (w 0x19c429381c50926 0x12ec23a86630cde 0x199c33e867b09c6 0x13e4338842b003a)) (q (w 0x170c1da83b7074a 0x19ec2b086650772 0x19643368679074e 0x13e4339858b0cf2) (w 0x12f429340c78cf2 0x19aa0e2c4e30822 0x199c208833d078a 0x20343348679003a))))) (q (q (q (q (w 0x196433683a7018e 0xbb4199401d8cf2 0xc4618b84c4818f 0x2092195c3050665) (w 0xaf446843a7869e 0xaf416183d2897b 0x162e06185548ac3 0x224a32cc3170cb5)) (q (w 0x1964431465b8622 0x1996233887e8cb3 0x22ca333c22704f9 0x19b400e84f709de) (w 0x19be2498488803b 0x19f227fc4e309fd 0x7600e866d0aea 0xe620c0c18d0301))) (q (q (w 0x19c605a857586d2 0x74339c8d30cd5 0x19d62a5867c803b 0x23923e7c3eb07bd) (w 0x19d400e47f386d2 0x74339866c803b 0x19ce1a582d0803b 0x14a233ac3f30a55)) (q (w 0x14b2406c53d0a6e 0x1074222482587e6 0x225629b84129057 0x1a4a451c12d117d) (w 0x12c434248a58a3e 0x12b43d648b38d26 0xfac20a48b58956 0x23160d9827c916f)))) (q (q (q (w 0x18ea468c4170d15 0xee420b48d38772 0x109e213849091cb 0x1a62476c3390d09) (w 0xfa434448ef8772 0xebc1fe841691e7 0x211e289884691eb 0x23de07580ef0ab5)) (q (w 0xb2247cc07503dd 0x9f21fac3f707ea 0x23ee13d83f7846e 0x1a3c008800d0c65) (w 0x12ac45a88ec91fb 0x219e271886691db 0x197a47fc3450b3d 0x1a5425c8901840e))) (q (q (w 0x12ac34a84cb0956 0x1a6a481c2ef05ea 0x79c0c0490591e6 0x1a5426581818046) (w 0x1a4c21684a708b6 0xe9420941e78d06 0x2416482853f0a66 0x116c34884b71201)) (q (w 0x132c26281810902 0x1a5a480c6850666 0x1a4430684f50ce2 0x240434a84a9116a) (w 0x1e04448853f0d12 0xf3c1df85c50d0e 0x240c34289050d16 0xafc17a82eb05de)))))) (q (q (q (q (q (w 0xe943478683057a 0x1a4427a81e685d7 0x1a1419c8693095e 0x22420f3c6930962) (w 0x79c23284f90ac2 0x129c34a84af0d22 0xbd634984b10d0a 0xf3e175814507a9)) (q (w 0x13e41e782c31121 0x79c23284b10d0a 0x12bc34884a70d2a 0x23f20f3c2f50d26) (w 0x142426242f5800e 0x239c1e28684879f 0xcfc345868707d2 0x1a6c1e7849d078e))) (q (q (w 0x14cc1d2868f0d06 0x1a5c0f3853f0a72 0x14e429988ae867f 0x14cc29343c589c6) (w 0x19c430643cf8a72 0xf3c1f685eb0252 0x222443285c50d0e 0x1a6c27183c50d16)) (q (w 0x1a3c3418493093a 0x1a5c0f3853f074a 0x14cc1d284fe8253 0x4a4262845d0d2e) (w 0x4a634d833f0d32 0x1a2219fc44f03d9 0x64c0f641298252 0x89447e82030996)))) (q (q (q (w 0x127c240848509be 0xe2c1c184ef10c6 0xc1c04082c90c66 0x1a0c1998339060a) (w 0x79c09482eb0d1e 0x12dc32f84b50d0a 0x4a609484f50d22 0x896255832b0d09)) (q (w 0x171444486610d15 0x1a643438369119a 0x18342cf84f109f2 0x1a2419c88ed00ea) (w 0x197c29f83a5044a 0x1a1427a8697095a 0x1a5425486910956 0x1a0c34781e70252))) (q (q (w 0x79e03681f08253 0x14fc29983a51195 0x896094869b067a 0x1a2411284190d15) (w 0x8240f741298252 0xe2e0d9827a844b 0x7c21e2c5550cfd 0x7f40f744ff8986)) (q (w 0x13fe22784fe8ac3 0xdd2338c07b0675 0xf4434b47818706 0x22be22c81f09113) (w 0x22d63c9818503e5 0x1a2222cc45903e5 0x2222465c69707a2 0xb2c29f83a509ea))))) (q (q (q (q (w 0xb2c1d283d09113 0xf46343853f0252 0xd3c24e84ed10c5 0x1a44254869505f6) (w 0xe446548cd8d1e 0xe616b86870596 0xf3c09d83ed0bd5 0xf5434b84e30d12)) (q (w 0x13c427a869907a6 0x14fc01c84930d36 0x233416b83050586 0xe609483a505d6) (w 0x1a221e7c48503e5 0x4a41cf869707a2 0xcc401583ce87a3 0xd5416f88630fd6))) (q (q (w 0x1a5409483c710ca 0x1a4425b865f0952 0xbac01c83d109ea 0x1a2a01cc6830d1e) (w 0x136a01cc039120a 0x222434343cf899e 0x1a4c257869105ae 0xe634481290072)) (q (w 0x13121e8c20903e1 0x2414345844d0832 0x12d434884ab0d2a 0xf4e09480390d0a) (w 0xac1eac20703e1 0x127443282dd004a 0x197c482868b07a6 0x12ac25c86930d2a)))) (q (q (q (w 0x4a401c86850962 0x96347868305d6 0x13ea01cc0830671 0xc2a094c42909be) (w 0xe419d82dd862a 0xf4e1a287c085d7 0xc2226dc22304ed 0x2226248848b062e)) (q (w 0x9e217ac68f05e9 0xe8434c48cb844e 0x612466c3b9075e 0xffc43848e78326) (w 0x5f40f648718686 0xa1c14282f491db 0x9ec052827691fb 0x167c1a2868a9203))) (q (q (w 0x1eb403888fe9207 0xd1c2cf47ad8cbe 0xbf41ef48ff8d2a 0x96412e82f4920b) (w 0x39c2038116920f 0xb6403783389213 0x11ee249847a80df 0x562485c19d08fd)) (q (w 0xb7419c490d8142 0x1cac20f844685bb 0x24460d8812a921f 0x932489c4e30935) (w 0x5540f9491582e2 0xac4436491782ae 0x8341e54919855e 0xc00580d49237))))))))) (q (q (q (q (q (q (q (q (w 0x24760bb872481ab 0xd4c44982ed0671 0x214e05b8852923f 0x1faa490c07f1031) (w 0x11a426242ed85da 0x122c18b84909247 0x1740338598924b 0x185402c85a6924f)) (q (w 0x15444754927924e 0xa6c14b860c91d7 0x24ae03381189253 0x122a48ec91d0d15) (w 0x14f43e7492d893e 0x15642b347cf8a86 0x1c2c041a7834e 0x1a2b3c73d001a))) (q (q (w 0x1e32497c1ff03f6 0x7b2498c1ff03f6 0x5bc006800702ae 0x24ce006800702aa) (w 0x1aac00680070c6d 0x340038642926b 0x1a941488688926f 0x1ec63d8860c9273)) (q (w 0x24ee2a1853d07bd 0x5bc499493d85fa 0x7bc03b861e9267 0x187a49fc1b1001a) (w 0x250e0038941825a 0x250c49f85931265 0x422c9c2f50532 0xbd414c85931282)))) (q (q (q (w 0xfc480856e8b27 0x24fe0f781ed0046 0x25062a185370829 0x6ac49fc93f04f5) (w 0x7b401f88d49287 0x1a0c0d588d583de 0x9ec0d589010532 0xa1c0d5812d1286)) (q (w 0x97612e82590b26 0x164e09689291145 0xa5433f425d84ba 0x4449a48a38532) (w 0x228c09687b0928b 0xbf43e7425d84ba 0x22fe49488be928f 0x9ea12ec2a104b9))) (q (q (w 0x228c3d8494981fe 0x252e48088d49147 0x9ea499c0111265 0x25360d5894b9296) (w 0x253e309861f1266 0xaca4a8c36909ad 0x342b742b3870a 0xada4a9c61f000e)) (q (w 0x444a94955868e 0x7dc28049538c3e 0x14dc28049578c4e 0x256e0fe88d492b3) (w 0x25562a1854112a9 0x131c265831b0945 0x257e03e864692bb 0x3144b0c0fd0245))))) (q (q (q (q (w 0x1dc03e816092c7 0x259e1a2841492cb 0x150c2a08345056d 0x14f4231848a856f) (w 0x25a622f882a88c7 0x7b211dc23b04ed 0xca24b5c195031e 0xe141ba496d85fa)) (q (w 0x25be03e8122870b 0x25c60d5864704f5 0x167a4b9c3eb12cd 0x8d411d4975856e) (w 0xd141a586f28477 0xfa41f5860692ef 0x17b44a386a492f3 0x3fc4bdc6af0d42))) (q (q (w 0x3f44bd497d81c6 0x251c3ea497b81c6 0x163c31e85830c6e 0x25ee071897d12f6) (w 0x1a9c07f80fd0f6d 0x18141dc85bc92fb 0x1c741dc85d092ff 0x260e1dc88a09303)) (q (w 0x22aa4c2c3590995 0x261e1dc85430a6e 0xbd24c4c34505a1 0x1a2a49ac9350522) (w 0x25d6349868512ea 0x1a9c35782b70b41 0x25d64ba82910d42 0x262e35383eb0bd9)))) (q (q (q (w 0x1aaa4c6c3eb0bd5 0x263e00882f50522 0x24e24c8c4f90309 0x49c2f585371142) (w 0x1a6409a868b0772 0xa4412e85c509e6 0x63c0c249398a86 0x264e0f781ed00fa)) (q (w 0x13dc35988170d6d 0x1ad41dc824f0a6e 0x97449c85c709e6 0x265609a86a6902f) (w 0x5240bc939102e 0x24e603e807100ee 0x7ba00ac1310029 0x33c00a81b10542))) (q (q (w 0x16e200ac939102e 0x150c29b84f3114e 0x16ac07b859707d6 0x4c409a85950b5a) (w 0x24e400a812304ba 0x14dc4504015902e 0x16e41dc85ab0a86 0x4d42cb85ad09e6)) (q (w 0x48c0388595024e 0x97400a80fd019a 0x33c4b74015902e 0x25be14e82789273) (w 0x1c6c39582b70de9 0x17444c3871c932f 0x150429e83cd09e6 0x260c2f9498784ba)))))) (q (q (q (q (q (w 0x217c2e687bd1333 0x9742a18537130e 0xf3438747bd8726 0x14f420f87bd0dd2) (w 0xf3602789970a82 0x1c5437782b70e49 0xf3627c804f079a 0x1c9c3dec34511c9)) (q (w 0xf3437887530bb2 0x150c29b84f3026a 0x540ea810f04ba 0x20c40b81b3033a) (w 0x334091896f0f3a 0x205c0d8893902ae 0x4d44b986c6879b 0x1aec2f885430a6e))) (q (q (w 0xf34472c6c31232 0x97c00343cd802a 0x21f438e496f84b6 0x1c3c38a871912de) (w 0x21f612787130ba2 0x17fc38b89730e4d 0x25ce2a185370de2 0xd144a3897f0f81)) (q (w 0x243c39247c18a6e 0x11ea3e0c5410f82 0x21f438d8803083e 0x9742a0853d0e2a) (w 0x17344cc86e888f7 0x25cc23d87c110be 0x11ee12e85430a6e 0x173437489990dcd)))) (q (q (q (w 0x9742a1853710be 0x20441d288aa8f83 0xf7c1f083630746 0xbf42a1853d0a6e) (w 0x1c3c3de871c86c7 0x14dc3e083630ba2 0x13cc1c9825d0a86 0x1f3c1b6887a86c7)) (q (w 0x1d143a883eb059a 0x1bc42ff87170e4e 0x14f41b186530e6a 0x11ec27c84f7002e) (w 0xac13182eb02da 0x13e40f88171031e 0xe4c12e84f709e6 0x6ac0d8819d002a))) (q (q (w 0x55a166c8170366 0xa8409a82cd11ca 0x38c08f811d01fa 0x205c0d88015079a) (w 0x47c13d4015824e 0x54150829d03de 0x25b43874015902e 0x150c2a087270dd2)) (q (w 0x19ac14b8688859b 0x19b414b868a86c7 0xf361f988a686db 0x25e42fb83f30e3d) (w 0x16462c886f488f7 0x194e2dd84e30b6d 0x19ea39ac5370a05 0x14dc2e185e91306))))) (q (q (q (q (w 0x22823dec25d0a86 0xa5c2e285eb119a 0x14dc1b683630f7a 0x13cc00a825d0a86) (w 0x9f200ac135024e 0xa5c33443638456 0x13bc11547bd8d0e 0x205e2a188948f83)) (q (w 0x1742cf485f875e 0x167414b859e90f7 0x8142c2859e8b3b 0x9d22c2c5430a6e) (w 0x7fc00882850442 0x15ba43ec1e503f6 0xbd244ac6330532 0x2222450c9530532))) (q (q (w 0x6cc24848ab8366 0x4a627a812891cb 0x150429e82fd08f9 0x1e7e05b879e88fb) (w 0xfe615e82bf07f1 0x1a2a408c47b1021 0x1892487c61b0532 0x1cd24a3c6950532)) (q (w 0x18a431383b903ee 0x25ce1f6868892db 0x20c627b88310c2d 0x137c0d984f50851) (w 0x4c46580a71202 0x150c29b83cc8853 0x7b40d9895c879b 0x137c27b838492f3)))) (q (q (q (w 0x260e0bf81f0870b 0x55c4a9817b03cd 0x79e30981ab0362 0x7b4036806902a9) (w 0x79e30981e703de 0x8040bd806d03d5 0x8401381f080db 0x80c0fe8952930f)) (q (w 0x2666161835e932f 0x266e31585150c31 0x26760f88041037d 0x6540c7816312d6) (w 0x65623284c6831f 0x22ea4cfc04f03dd 0x147c30c48bb8a46 0x40421481bc9343))) (q (q (w 0x88c13b8279008a 0x268e17e8618837b 0x18624d2c4df0c4d 0x145c31549a787d2) (w 0x153c3b049a98c1e 0x1a2a4d5c7e90e5e 0x228c46689ad826a 0xecc2e249af8b8a)) (q (w 0x9944d749b18d32 0xbc423949af8522 0xeb41d985d29367 0x177c1d7872c936b) (w 0xee42e749b7936a 0xee42df49b98dfa 0x26dc4dc870a9377 0x26f61f588ba936f))))))) (q (q (q (q (q (q (w 0x26fe2e683af0dc9 0x270639383af0bb1 0x270e2ee83af0e55 0x26ba4e2c04103d9) (w 0xa543d849af825a 0x178a3d8c265135e 0x50c09c85990ce6 0x1e860da87a0935f)) (q (w 0x249a4e2c9c503e1 0x254a1aec35506ba 0x189a4e3c25f04b6 0x64c0f849c989ea) (w 0x33448b49cb832e 0x247e15e891e939b 0x273e15e830b0ed1 0x188a4e8c46b12b9))) (q (q (w 0x1fea4e9c299026a 0x3fc09149d580ee 0x3dc455897a93af 0x1edc0ad89190246) (w 0x9944b089d702aa 0x246431e4961826a 0x6c4486497b82aa 0x15f24ebc27904f6)) (q (w 0x83c17a45698ad2 0x394134420f8416 0x138412242f58502 0x9a429580ab042e) (w 0x2ae28b82810212 0x13b2084c2b50859 0x10dc215442d886e 0xace05382b28857)))) (q (q (q (w 0x1e32276c9b51371 0xd4c491457d8022 0x19362a3864c86a7 0x15d23c6c549108d) (w 0x263c49a48478806 0x182621b86089247 0x19521adc40506b5 0x101c4704655880a)) (q (w 0x23c628a88f091c3 0x1e5a44cc4051131 0x10141ec4797880e 0x227e204889e87b3) (w 0xb82475c3ff11d5 0xff444142e18aa2 0x4de27981369107 0x69a2bdc2a90af5))) (q (q (w 0x58c4e841a7829e 0x263e2a38544926b 0xf82219c433092d 0x100c1ed44978806) (w 0x26e61fd8414936b 0xde2204c40909a5 0x153c20b44d3894e 0x26be2a889ae93b3)) (q (w 0x104a0e2c53f0389 0x1406b453f87f6 0x12418440d381a6 0x15f206bc4890916) (w 0x1454470457d82de 0xa5614a879691c3 0xb823cbc299113d 0x89c21442e187fe))))) (q (q (q (q (w 0xffe0058910844f 0x202a214c511131d 0x152c168480b880a 0xbae04182ea913f) (w 0x1fca269c51309a5 0x4b44d744038806 0x71629981c48fe7 0x244622a84dd08c1)) (q (w 0x25124d7c81b0795 0x12a446149458d56 0x14dc09a88d09187 0x1ec614887b10a86) (w 0x208a16bc2d71169 0x206c15148238006 0x9943d888a291a3 0x1a541a589ac8f63))) (q (q (w 0x276e10282070b3e 0x81c47f49dd83e2 0x277432f48ff840a 0xa4413288a30526) (w 0x4d448149dd8f62 0xa4413288a30262 0x114447349038f62 0xd2c34544518056)) (q (w 0x1a5409881350b3e 0xcf419c84510996 0xa4448186850f62 0x276c4ee82651146) (w 0xa4c32f82651146 0x26b232fc7b10522 0x228c3d8865f0f5a 0xa46148829304ca)))) (q (q (q (w 0xa4e2a185371161 0x197e37c83450b75 0x1eb62cb83450be5 0x121402481cb037d) (w 0x20c42281ef0f63 0x26b615e84a29207 0xc224edc2810c99 0x11744ae49dd862a)) (q (w 0xb1421d80d693bf 0x10ec26349e1886e 0x26b423849e38872 0x14f429b8674935b) (w 0x273e4e787ea8ceb 0x12417449e585d6 0x11602288d493cf 0x16624f4c5431159))) (q (q (w 0xd1c4f5c61b028e 0x1240dc49ed8686 0x1ba20dcc48b0912 0x125a4f7c5ad068e) (w 0x1ec2b7449786d2 0x211c30c49f18102 0x122c49284a493e7 0x27d60088916894b)) (q (w 0x7fc0b7892f001a 0x442c6492f83f6 0x27de39f8007001a 0x27e638788470df9) (w 0x138c38649fb8e56 0xe7c19949fd8e12 0x1b4432c887505be 0x51c04383550992)))))) (q (q (q (q (q (w 0x4c002820713c6 0x14f429b88b893ff 0x81c31583f304fe 0x183c3f082890bc6) (w 0xe0c0704a018522 0x28041d380ad0152 0x9c414480750292 0x243c009819b04de)) (q (w 0x11ac236846713fe 0xa141e5893312f2 0x7b40d987e113c6 0xa4430781f1138a) (w 0xf342df40ad840e 0x243c05680870286 0x178c315800513fe 0x6cc4e281f10512))) (q (q (w 0x18a4233846d03da 0xf2c499897908d6 0xa4430787e1050a 0x2622056c20713c6) (w 0x189a1c1c5430a6e 0x95c4ac81f71062 0xe0c48781450b7e 0x79c4f885990c2a)) (q (w 0x11742358629015a 0x183429b81f112f2 0x24cc14485e30c56 0x183c3f082850796) (w 0x2b610389e30522 0xf3601f891104f9 0xd54043883180d6 0x81c0d981ef011a)))) (q (q (q (w 0x2564168890e92b3 0x5ec265895d067a 0x18ac2f180ad0326 0xf2c14282891266) (w 0x278c2a185370fc2 0x2b6148860f040e 0x25b2168c1b3127d 0x6644a7823f044e)) (q (w 0x24040d589c712ba 0xb4412e85bf049e 0x24fe10382910c1e 0x15bc00781b11295) (w 0xa443078207127e 0x1cd61dc8734927f 0x24fe487829d127d 0x140d5895b04f5))) (q (q (w 0x1174447494f8012 0x271c4ae862912b3 0x93c29b893f129e 0xa74168825d0b7e) (w 0x243c10382910c1e 0x18a429b8956927f 0x664499823f037a 0x93c4f1895d08ba)) (q (w 0x250c4e3814105a2 0xa44307829d127e 0x2b6056893f840e 0x25b24a1c09f0201) (w 0x27fc12b890f09ee 0x272c233846d0c52 0x9f40d9895d126a 0x254c005809f0142))))) (q (q (q (q (w 0x1f8410383cb050a 0x34c2df860d127e 0x34e148860f015a 0x166448789890c29) (w 0x22540f381450ffa 0x18ac2a1853701a2 0x1f8414485e3050a 0x183c0568987127e)) (q (w 0x2692068c2070522 0x166c33a84e103ee 0x243c4ae893508ce 0x34c13e81450366) (w 0x34404f80a10146 0x254c315827f015a 0x178c10383cb050a 0x183c49f87e10512))) (q (q (w 0x9fc3f040a18522 0x119c0d989fe8147 0x9f4236846b1396 0x2b600587e111fa) (w 0x1a6c23588ef0525 0x1a12068c7e111fa 0x150c29b87fd12ce 0x166c1b884de81a7)) (q (w 0x6cc13783a70d2e 0x1a640f680870c9a 0x199423581931396 0x138424984c70992) (w 0x14f429b852b0a5a 0x34c44a801313c6 0x1a6c09c85eb07e6 0x9743f0827f11fa)))) (q (q (q (w 0x50c2cf81450d16 0x81c05082991146 0x2041c1868481a7 0x1a6c069817b03e2) (w 0x167c34585eb11fa 0x50c0a281390fc2 0xa64451820704ba 0x39c49e40d38142)) (q (w 0xa6434286930d12 0xa2434d85eb12e6 0x81c45181ed0366 0x25e20f3c0a10532) (w 0x2040f387e10332 0x81c0b1817b03e2 0x14dc44741e79146 0xc080883a86e3))) (q (q (w 0x243c0a08263000a 0x17144bc845d06e2 0x253c4b78699049e 0x1f84069820713c6) (w 0xa6445181e711fa 0x26b440143838142 0x257433ac20713c6 0x7bc0d988ef840e)) (q (w 0x25bc1c1817f0046 0x1f8410389e3129e 0xa6445181e711fa 0xd540a441e78142) (w 0xc7c026438386ae 0x1a1c4d88504809b 0x132c22e867509f2 0x93c06985370706)))))))) (q (q (q (q (q (q (q (w 0x278c008825b0d32 0x79c0d88895040e 0x228c47e87e10356 0x1a2a18fc0a10532) (w 0xc7c0a0895d12b2 0x1f8412d824f0d32 0x278c29b88fd0022 0xa6406985c5040e)) (q (w 0x6c444a81ab0142 0x1f8218fc1e71146 0x6ac1038289103a 0x2b448745059146) (w 0x1f84068827104de 0x17ac1c184cb0332 0x1714103831f0a0a 0x2254050829901a6))) (q (q (w 0x2b60f388a30362 0x7c44e5844f0309 0x79c1038147010e 0x96c447869884df) (w 0x14dc12781990022 0x1a2c068845d0532 0x228c10389e304de 0x79c44a80d30b8a)) (q (w 0x34605082990bd6 0x6c40d5820712ba 0xdc2056c0ad1146 0x93c12d869913be) (w 0x14143f0868b0022 0x225405682890282 0x81c4f181b10356 0xa6406985c51146)))) (q (q (q (w 0x9ea056c1e70142 0x217a137c8a3007e 0x1a6c344868707d2 0x1a2c4b5818509f2) (w 0x228c14481410fc2 0x28414c80d30b8a 0xc7e10381ed03ce 0xe0c265833f11cd)) (q (w 0x64c4ae433f840e 0xa6413788fd050e 0x7bc0f688a30142 0x26ba137c207015a) (w 0x132c06888e708ca 0xcfc1378087011a 0x2b40f681ef063e 0x79c06988a3040e))) (q (q (w 0x24040c988fc815b 0x1a404688950996 0x7b40f380a10532 0x228c05681b303de) (w 0x20c40f640d1840e 0x2b40d9820703de 0x200447e426f9146 0x225404389010706)) (q (w 0x7bc18f80d104de 0x79c05681b303da 0xa6410388a301a6 0xfc04340a18142) (w 0xa1c1428932815b 0x28605088be81a3 0x27a2069c3ed0c99 0x2d445641e78766))))) (q (q (q (q (w 0x1cf4271874284df 0x138c2b3431f8e7e 0x34008858d0f6a 0x40218fc31f000e) (w 0x440ad433f800a 0x113e21b8007001a 0x1c6a1e5c1fb0795 0x1a4a282c60307da)) (q (w 0xa642f5467593a6 0x23cc20a47438bc6 0x167c1a585430a6e 0x243c09e80a1128e) (w 0x2502400c7430282 0x200414c85990696 0x1d0c0a0890f027a 0xa644d380a1128e))) (q (q (w 0x1d0c0a0890f1002 0x186414c86889003 0xe241c382449063 0x2040c1833a870f) (w 0xe2623186268307 0xe2414c84630d2d 0x118e1f688308713 0x138c34c488f9002)) (q (w 0x189a479c697115b 0x23ce479829903ee 0x185247ec8ff0d09 0x22fc47e829913da) (w 0xa8a47ec0a1128e 0x19d247fc25f03fe 0x20ce0ce81b31066 0x240413d80470201)))) (q (q (q (w 0x150429e8833127b 0x9fc0508947117e 0xbe44518801020e 0x185c05b88469067) (w 0x24fe2df860d0c4e 0x18524a0c8f30a4d 0x1a1a4a7c6850532 0x14dc29349579362)) (q (w 0x19d24acc88f0a7a 0x256e24984950fba 0x6cc4b6c42d0921 0x20c41ad893e92e7) (w 0x110a1adc145074a 0x150430b86210fee 0xe8445486908887 0x117422182990d2e))) (q (q (w 0x13bc278835b0a1e 0x14f429b852709c2 0x256c44788010a82 0x25cc33a80a1128e) (w 0xd6e45188bf1066 0x110e13b89010f81 0xd6c12d88a10356 0x228c45f827f11fe)) (q (w 0xef21adc94f09e6 0x22fc45188a10356 0x11bc17880c68ceb 0x108c1578332818f) (w 0xd3220cc4190847 0xcec3b48337055e 0x143c3b384eb03ca 0x96c15180c70832)))))) (q (q (q (q (q (w 0x13cc278867502da 0x22fc47f835b09de 0x20cc13f80a11146 0x9141c380ae818f) (w 0x149c270822709be 0x1f74450859b0446 0xf2c151881303fe 0x41c13f853d0a6e)) (q (w 0x256c0a2888f1002 0x22fc05089471066 0xe3c113434d9146 0xa843fe8183112a) (w 0x14f429b84fb069a 0x20cc4ad888f04fe 0x228c45f80a1128e 0xa643484183818e))) (q (q (w 0xd6e27b8940869b 0x223c29e85370306 0x2844a3883312b6 0x60e06388a3117e) (w 0x1faa1a6c34d0c41 0x14dc1ad438787f2 0xe1c20d435b8a7a 0xe44199835b0846)) (q (w 0x223c40081070306 0x2844a3883312b6 0x60e06388a3117e 0x14dc0c184f51281) (w 0x20cc4ad888f0a7a 0x228c45f80a1128e 0x256c4ac4183818e 0x22fc05089471066)))) (q (q (q (w 0x2dc0f3435b9146 0x16fc30686290c2e 0x1f144ab826e83cf 0xd340f382990b8a) (w 0x23cc26784f709ea 0x150c0c1894f06b6 0x252a063c0c7028a 0xb844a341838366)) (q (w 0x31c487888f0142 0x5ec0de88a083cf 0x22540f781f10356 0xb443fe822713e2) (w 0x23e20dec8bf1146 0x9744e381490356 0x89e45f88a30546 0x89c27081bd11e5))) (q (q (w 0x41c06381e7129e 0x14dc293827f1002 0x5220dec88f0a7a 0x150c0de82050fe6) (w 0x41c0508947117e 0x6f6063890f1002 0x1a6403788ff1321 0x17141d783b90d0e)) (q (w 0x167c03a814303e2 0x104c20a833d0696 0x14dc0de82990b0a 0x9fc05089470a86) (w 0x253c063890f111e 0x1a4a037c8bf03ce 0x1f72063c6230532 0x125406381b3127a))))) (q (q (q (q (w 0x2004083806f0926 0x251c45f88a304fe 0x5fc230406f8142 0x20411181f3020f) (w 0x24044a588951262 0x10dc45f88a304ee 0x225446d8666837b 0x23b40bd83ed08c2)) (q (w 0xa7c450874303da 0x6f414382850512 0x150c29e83071062 0x122c3ee82b105f2) (w 0x31c45184930366 0x22fc0508947092a 0x243c3e7883083cf 0x2254333814701c6))) (q (q (w 0x23b40bd8461010e 0x1d0c0f781ed0f42 0xa14144829f1142 0xbe40d9848b050e) (w 0x89e45f88a30fba 0xe24292893b1061 0x85c07189310446 0x9dc480827b1296)) (q (w 0xac421b81e7044e 0x6cc3ee848b05f2 0x22fc2498495018e 0x79e05089471146) (w 0xac4023810702a9 0xc9c02781f3094a 0x88c479896d05f2 0x7fc47e88a1101a)))) (q (q (q (w 0x2842a1854103f6 0x253c45f81e700de 0x228c13d890104ee 0xac415d80ca808f) (w 0xf3404340cb856a 0x7bc0f68023028e 0x32c4a58287094a 0x41e05088a3117e)) (q (w 0x1d0c0838825121d 0x14f429b894b0512 0x22fc06581e700de 0x11a083c8a30142) (w 0xcd2023c107053e 0x11840f9881308ae 0x88c183807b0c12 0x228413b827b037a))) (q (q (w 0x7ec0ff829f094a 0x228c05088bf0196 0x1d0c4398830820f 0x11c083894b0512) (w 0x22fc29e85370196 0x79c03780a11146 0x251c1f6878c808f 0x11c063806f0142)) (q (w 0xfa43c641079062 0x41c3a18141121e 0x1bc05089471062 0x251a023c047018e) (w 0x31c03780a10f1a 0x22fc45180470366 0x11c1f48830808f 0x1d0c231804680df))))))) (q (q (q (q (q (q (w 0x11e037890f0282 0x188a037c3af0525 0x11c31540c79346 0x5561d98846820f) (w 0x122a0dec99703d9 0x25720f3c4a5039e 0x235c3124227935a 0xb460ff88ec84df)) (q (w 0x1fb4256878b0c16 0x12a431043358c4a 0x6f219ac625066a 0x12bc30586230366) (w 0x64c2338621096e 0x6f446484ca837b 0x254c13283350422 0x152c0168287050a))) (q (q (w 0x178c315861b07e6 0xcb404341bd8512 0x186219ac49100d6 0x152c0168107119e) (w 0x6f630d81bd0c56 0xb421a6c5111391 0x4d42df435b8366 0x440038156870f)) (q (w 0x34003863c8713 0x7b21c8c6ed0022 0x1a121e6c21102f6 0x9aa20cc6ef02ee) (w 0x107c435426b8522 0x12cc3a244238966 0x3942fb4457896e 0x11be08b829508c7)))) (q (q (q (w 0x2082292c0590ffd 0x3cc23145438a3a 0xa5c0bb828288c7 0x2dc1d788468b0b) (w 0x30c05985ce8c13 0x17742a788a68c17 0x1eda33ac02d0e56 0x1d0e0068011000e)) (q (w 0x7ba141c2910505 0x1da60018023037e 0x1e2e07480f30bc5 0x1f0620284070c29) (w 0x1a1a3eec0e70bd9 0x1fae30585c5016a 0x15ca3a1c7230e85 0x1ccc0068011000e))) (q (q (w 0x159e00885668fe7 0x1643fbc1770ffd 0x203602c89089003 0x9a2409c3570995) (w 0x5dc42942698522 0x209614885449043 0x20c614887eb0229 0x185a419c04f0529)) (q (w 0x27f4280486b80b2 0x223e28d86fa90e7 0x157244ac1d11295 0x20b2128c25504a2) (w 0x1c3428b870913fa 0x20b607986fa8abb 0x17d2034c0690ff5 0x1ec0f747fb8272))))) (q (q (q (q (w 0x228e4fe84d49143 0x229e0ca81cb12b9 0x22a610181fd0fa1 0xf2617c83c90df5) (w 0x185c14888870df5 0x22fe07187de910f 0xa44079883310a9 0x1bec10386a30a2e)) (q (w 0x133c41c84a90e0e 0x155437d48338c2e 0x185c464c1390fd6 0x1a8c41982810bea) (w 0xa444c786409067 0x236e3d784cf0a2e 0x2152479c4010b9d 0x5c40f648558522))) (q (q (w 0x1a8c41988da91f3 0x221e28b88869067 0xa042fa81391061 0x1bec3d780f3110e) (w 0x1c24343821b0c2e 0x9aa418c8330d46 0x13d43814833833a 0xb433986fc910f)) (q (w 0x236e09688308ce7 0xb438589b713b1 0x1bf41a584ef0dfa 0x1c1c10285a9026a) (w 0x236e46d8831040e 0x23c447ec1270be9 0x20c437d821b0522 0x1a8c34388db0e12)))) (q (q (q (w 0x19ce2a4867291b7 0x1b94481c9030991 0x19cc19e83450e0e 0x17d42a583f3082a) (w 0x49c01686fd0b52 0x20c446d81350262 0x145c14882f48ce7 0x8dc11a87e085eb)) (q (w 0xbdc17984ca9063 0xbde267883885e7 0x23e246dc02311cd 0x147441248f9833a) (w 0x24ee2578702921f 0x150a234c4691309 0xa4444b45438522 0x153441f493f81ca))) (q (q (w 0x25062788702907f 0x10c2339c6730e19 0xb8e222844705c6 0x1a1c14888511071) (w 0x12dc38686a30a2e 0x109a218c6730cd2 0x1c221e4c70d0792 0x6740eb83c90506)) (q (w 0x1bf435186870862 0x12dc38184b30e0a 0x221a0ebc6730cd2 0xf242ae4427896e) (w 0x67c12885870842 0x1bfc0eb8431033a 0x185c35186870c7e 0x1c0c25987050dfa)))))) (q (q (q (q (w 0x1c2c3398669096e 0xa0446485f483af 0x1a8c30b870d03ae 0x946148826683af) (w 0x85440942678436 0x12dc4a081d68793 0x22f20ebc6730cd2 0xb438686fd0a96)) (q (w 0x75e0eb86a30522 0xa04218c0e50a85 0x18fe0a385a88abb 0xa4408d81450fd5) (w 0x1a8c0eb8617105a 0x18fe02c863e8237 0x19a431f87af0235 0x46e33981d70c2e))) (q (q (w 0xb428b84270a89 0x19a414886fd0a96 0x75e38686a30ce6 0x1c242a181271091) (w 0x18fc14088fc8c7f 0x1c3434386a303ae 0x46e08d81350236 0x185a0ebc1310b51)) (q (w 0xe9420d463f8fd6 0x137c05383848ce7 0x20b61aa84ca870b 0x132426584a10645) (w 0x1e4440287448647 0x1d4425886f48943 0x144c28a87168f23 0x1bdc1a287e2900b)))) (q (q (q (w 0x1c6a3f1c413075a 0x15b410f48498a22 0x1d841f4871c8adb 0x221e0d5895c90a3) (w 0x7c245ec63b0d11 0xaac1ce48c98102 0x2642b64941854e 0x2044c1409982a2)) (q (w 0x15b60d9893482a3 0x21224a3c07b0f25 0xb3c3b648498a2a 0x7440e68194929f) (w 0x1d7c28d871e92af 0x256e04081f292b3 0x1f824b6c4a70e31 0xeb42dc497381a2))) (q (w 0x1bca3f1c7e30826 0x1e6a4c1c4b1094e 0x1e6a3d6c6050f5a 0x1eb41f987610cbe) (w 0x79b8fc6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,118209916428351),(14,95663820357678),(18,14563532854),(22,1835103),(24,1085469777127088284),(28,936862535235526815),(34,7158129430351393734795),(35,10604224575),(38,1067447680156934282),(41,1008924522420543584),(52,842269899086766219),(53,129207784038539),(54,788223404620783751),(55,4612122915424226746393),(57,133053592002706),(60,16711041110),(68,8892375592454631850127),(76,282270278373146871828672757766),(80,16174530623),(81,132503500611645),(85,31240590312485579380233183539824402458),(86,7600770212331275804806),(99,1053929179525505054),(101,131957167513787),(104,8412566580757278351528),(105,4612231017210325729309),(106,117657945956491),(107,1062978719843991756),(122,33249260347934903160397838),(131,10603716638),(132,16242262243),(137,436866208030179342),(141,14362820694),(148,614092012926716688527108096178),(149,1089973925570625682),(155,8892393618398818992328),(165,80273610948643),(168,1040445325188653191),(170,4464630029828476837910),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,14905419600110310195234),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(188,1121528814205984976),(192,11879637135),(193,8670843516337842946223),(194,126455112851590),(195,1058448728581857422),(199,1053944579802652841),(202,1121528814205984944),(210,2170465435547780508135207559380998),(211,163425616307353245215308726278),(212,10994736874783114616842),(220,8707921672960638042284),(221,1053944579064430763),(222,1008910232930467870),(223,1053944578930204810),(226,2535603294400293739227754827317336),(235,117658415185936),(237,6309281903255759478822),(239,4340792216068984735397028978540558),(243,1080993118353236138),(251,1116979576859156510),(263,98967925956662),(271,11289920815357093109778),(274,1085463728873414798),(275,614091106010991057464523587752),(276,4464621029226963197977),(277,133052988022930),(285,102816753819818),(296,549472143847866410),(302,12416393279),(307,4501523500931586908202),(308,549472143847866394),(309,549472143847800858),(311,594258976039088327015111786526),(321,517946396499173414),(328,516155),(329,563003285641355293),(330,50031738740750),(345,133055739748507),(347,32342344752912631104413710),(358,70730425516595133094027278),(360,127005338452137),(361,12027736546106405347334),(363,64987400652645378418655366),(366,8634008583232654786698),(367,69521130771167260737863874),(368,62128917282895),(369,891353100192628361903986769958),(372,8486466158039661658246),(373,8634008580482332352650),(374,1049465171377447046),(377,132504641470601),(378,562982392370028573),(379,16308289622),(381,1085496717980852429),(383,391845605254864921),(385,12175328513094859710474),(388,113263389532298),(389,128656552321162),(390,128656686538890),(392,1085495067505434827),(399,9150675030637351862389),(401,616566985757421333402327842989),(405,1058460275534569670),(410,581900130484441677369288286342),(415,711654513434509447),(416,9187505488733100589209),(422,1040418383730794526),(424,8412728724089973891266),(425,1121528814205788361),(428,8892357587952331268290),(429,1058472918575866025),(430,8892344068353730928655),(432,102816283861146),(433,8929066403773197533330),(434,596758131887771846590951170242),(438,123156980039743),(439,12470404365078758055954),(440,4464580493529500287001),(442,117661972979858),(443,136355079839911),(444,4612235519711716819006),(449,8892272009660182266008),(450,9003105606939358675099),(451,123705258917912),(452,68915929865476964667949194),(453,1058449279075868826),(455,9039481125597648617564),(456,927840490828922958),(464,16710811702),(467,8892357580805304344770),(478,1089974476467503274),(482,837719562094108694),(483,9187505493132019597506),(484,132506722099345),(485,102816686661805),(486,1085463728873611399),(487,124807925784691),(488,1085463728604979342),(489,576514084523597841),(490,132502896558222),(492,4243215057748501389391),(506,8412728729037172129949),(507,851283146058317978),(508,14832705692),(511,1089973925906169995),(512,436879402505281550),(513,517964540790104138),(516,391847254522273806),(524,1035941169227751463),(528,194620672491619),(529,4243233079294842822703),(530,194621209395299),(531,1094492364644991023),(532,4612231017211601076286),(533,1859799),(534,2040035),(536,4243021385370123362333),(537,2535581007851665260734022372622370),(545,1121499673859096746),(551,124806650757288),(552,15637995687),(555,128658296397871),(556,1040440927074992270),(560,16242229475),(561,85765866643483),(564,616566985757479882396976824496),(567,5755807523451173068814),(568,1117020816129196200),(569,1117024664621220008),(572,21270183535851543102898591488895836242),(573,10469777501),(574,3984978655114472972330),(582,581900735574752482063663251626),(583,129206173802669),(587,4501523517975896342554),(588,4501528034770401583191),(589,544999333096251417),(592,131957100691567),(593,130307833036972),(594,1080993118353195178),(606,71032878368518053767520450),(617,563012083009699902),(621,1094478076094881962),(628,134706416484532),(630,1008923974476701785),(639,8892380109248801398926),(642,1089956880120168541),(658,4058499894839288782865),(671,576514084792131672),(673,517946946456313882),(681,4501523521823851372599),(682,50031738740758),(683,14499591230488700059682),(684,14942159955973048975366),(685,15089733908562725388294),(686,4612203964823819771933),(687,544965794837291033),(688,1085463729074946190),(689,3285347),(690,136355750281302),(691,8929251051358054056050),(692,2711851),(694,75264524443924093216317609),(695,711649014735487006),(696,2028448957264014187361744988487686),(697,1035908187906162790),(698,4243174525351855054870),(699,15052993570294320398402),(701,262473514573395310948597170186),(702,1026919683100868776),(704,1089951383434608754),(705,702641815480746012),(706,4243215040154167599151),(709,409875398806396959),(710,1116972981198831736),(711,1053922586415644778),(712,1089984367642452046),(713,11678195775),(717,15705358563),(718,95667175809040),(722,47832447049754),(755,414381198463688735),(772,4243188036150669795353),(773,963853886832238615),(782,117655596744790),(790,1058470171206344843),(791,563003285842771994),(793,80273610948662),(795,837749804301860922),(797,68725987041368),(798,927821796849270862),(799,963857191877132311),(800,8053997654),(801,80273610948698),(802,4243030392569445408790),(803,103915594293390),(805,9150593954294085918775),(806,563016481593065532),(808,222109000089699),(809,1089950282781990928),(810,3948067152569081397327),(812,614091105900292577526392905928),(813,1085496168627699915),(814,98967590600828),(815,927820696397815889),(816,508960090515767313),(818,132506990731433),(819,1094477525197996179),(823,129207784521837),(824,932356186829086859),(825,123709823778905),(826,8929233021562958790748),(827,9150548918297141125175),(872,614091105900292577526392914120),(885,752161617823416390),(922,4464634536725028732953),(929,1008905284121591904),(945,508960089509019718),(946,126457662546031),(947,134702725243050),(948,70729023428980979902242951),(949,131956831797359),(950,4058747620858488348719),(951,9150621011629736509529),(952,3468397747512306556950),(953,9150666047626010296409),(954,8264979067335235330075),(955,563010433071145022),(956,1035930175721955355),(957,8855473062466563088465),(958,8855148803293056737310),(959,4722915984153504366654),(960,119311374639250),(961,1058448728514674830),(962,33249260347934903160397866),(963,1080949679992873053),(964,846779546229530771),(965,711654509138894875),(966,563012083009683516),(967,15704998011),(968,1089999766509469807),(969,96218677321870),(970,14351864145614343323654),(971,47832447049742),(972,252231819058208790),(973,614080524921291509471438946391),(974,8965991420966902775942),(975,3579064714900315496473),(976,1062978716488294539),(977,3468267139272943017998),(978,4612109407376003186762),(979,1085497268139466959),(980,1085491220020134095),(981,963850593868234838),(983,14362591327),(984,130305752514731),(985,12483256378),(986,80273610948732),(987,1008886590141939808),(988,1085496718383251629),(989,1040449725382910154),(990,117659421818943),(991,129207784136843),(992,113260301639771),(993,833200019615301654),(994,7651115062),(995,355818457503318033),(996,1117015867252219958),(997,7896057741189812011054),(998,932341891634380959),(999,3579078218551902052378),(1000,963869287847886934),(1001,14315123807345938333762),(1002,842260551895662682),(1003,1058448728581857446),(1004,842269348257251467),(1005,833236307928842344),(1006,6862891406993494630427),(1007,932341340804694166),(1008,132503769120943),(1010,86870076629022),(1011,36876480672772091640733722),(1012,136354475286653),(1013,117657944973335),(1014,1080992564033478686),(1015,1035941174596984862),(1016,136350046027871),(1017,1035926881885814886),(1018,1035945575864721494),(1019,33249260316405857410867214),(1020,1008892084880662555),(1021,117658012532764),(1022,932347939015483531),(1023,4058499894839288782862),(1024,33249260316405857410867217),(1025,74962293209726508034556072),(1026,15704498299),(1027,8486340030308973068315),(1028,132505715417264),(1029,576519582283063358),(1030,3357586670432639229969),(1031,1053965469784858720),(1032,15033663581),(1033,1085495067438088337),(1034,1080987070167130256),(1035,53332488683583),(1036,1040445877024571527),(1037,136351858401432),(1038,8892384587557446713513),(1039,4722911482202137485337),(1040,36573806464468972835561497),(1041,102265051635847),(1042,576527829895462971),(1043,118761685803158),(1044,126449877377063),(1045,1022377595532795942),(1046,1085495068646301872),(1047,33249260347934903093248014),(1048,132503299317935),(1049,770182610516664346),(1050,932336942758183047),(1051,806178421851078678),(1052,7651246166),(1053,102816753819802),(1054,4243030392569378160662),(1055,544999334170386488),(1056,136354944974934),(1057,8053899350),(1058,936862535503962271),(1059,517963990832963606),(1060,16241369211),(1061,132506722107567),(1062,936862532081139847),(1063,4612235524110098776114),(1064,136347495702621),(1065,4464503913093844484121),(1066,53199193063047703353057306),(1067,8633913992245169733770),(1068,806178421918326806),(1069,752135226389880854),(1070,36876480744837932821069866),(1071,436899747228803097),(1072,87421510336535),(1073,74962293209726508034818248),(1074,8412728726839155589314),(1075,71633577741666679998275676),(1076,4722929499351238377528),(1077,7895918079570966880271),(1078,932356186829086879),(1079,1085491219147604166),(1080,508960090381549647),(1081,73147907869675892494745656),(1082,130307229155533),(1083,131949650640955),(1084,391847254522282009),(1085,648561780674912271),(1086,68915671597550781978534031),(1087,132506990739625),(1088,423370802646433814),(1089,436896997308817433),(1090,1085489020191482032),(1091,72846414752945833545949355),(1092,1058470171071824010),(1093,409875398537764893),(1094,423370802646458390),(1095,117655999504470),(1096,1053956675907190982),(1097,1085496168627699916),(1098,71636012991137276994363562),(1099,3468267139272943026201),(1100,4612167953620597465117),(1101,3468343704314898989073),(1102,3357699268669660700697),(1103,563003286044147741),(1104,932341891634380939),(1105,599227661047023988480561299506),(1106,128651115585590),(1107,75264524655624065786445995),(1108,8892294512816187367510),(1109,8670987641421523443850),(1110,1116961434917298230),(1111,1040440927142142094),(1112,4722929486155689426973),(1113,128656685785142),(1114,1035924132972314758),(1115,4722803383716654219293),(1116,596749969572003696644192960572),(1117,3468402267056396263453),(1118,68725987016758),(1119,932341340804661275),(1120,579425459516329135913662243016),(1121,544997684231815238),(1122,1058448728716075162),(1123,4722911482202070376473),(1124,932341891634348167),(1125,1094478076094660755),(1126,53332287078425),(1127,4722929493302515032126),(1128,1116996073493471384),(1129,563016480385097753),(1130,7158129430352400441490),(1131,4612231017211802476632),(1132,4722884457307113766974),(1133,128108541042831),(1134,113813011087375),(1135,783692863468625966),(1136,562999986703556637),(1137,544999334170386520),(1138,1058470170803527855),(1139,128108541042822),(1140,3468402267055859392541),(1141,62128917250127),(1142,1040428282691272873),(1143,74962293200719305223012520),(1144,4612095880082298912797),(1145,64683139596477515096645646),(1146,576514084456497177),(1147,123615100291544634567647238),(1148,96768767647783),(1149,102816485294234),(1150,117658415185948),(1151,136901815558313),(1152,103366643761299),(1153,72845455409663460209189023),(1154,36876185524866912287842330),(1155,101716369547318),(1156,409861653031788558),(1157,6309335972843526832202),(1158,873796744135131270),(1159,576523981604765755),(1160,15235178663),(1161,4612231017210728341529),(1162,752135226322731030),(1163,7158124910807975280774),(1164,113812541137055),(1165,132503702012077),(1166,1035951066040360999),(1167,1085496166949920910),(1168,1040445877024710791),(1169,837768498281513023),(1170,129207784546474),(1171,927828394320977935),(1172,10603716655),(1173,3468343704315972804630),(1174,1085496717980573866),(1175,1026919682966675598),(1176,68915929865480813361356946),(1177,8412526042313250930856),(1178,1121528814071316649),(1179,8412526040113757700186),(1180,968370137823658119),(1181,1035945569489346646),(1182,7490224873471770607772),(1183,3468253628474060939289),(1184,51682885525526),(1185,711654513434615946),(1186,837768498281513018),(1187,932341341543014539),(1188,846779545692659851),(1189,7158183480145401471146),(1190,7158183480145401471149),(1191,33249260510082084012220463),(1192,4501528034769931788338),(1193,810742502202261534),(1194,34156102417216049057505294),(1195,1121528813870096557),(1196,16241361019),(1197,932341341542989959),(1198,1085496168627437740),(1199,851276548451590279),(1200,463042471359269038271310643263),(1201,842260551761551502),(1202,7158151948349799022735),(1203,4722803383716721319953),(1204,8375366807148838051878),(1205,101716571013289),(1206,131948845293658),(1207,1121521663957368967),(1208,842269349196808334),(1209,72846193189353316532215976),(1210,579423645832352694956544483342),(1211,1080977166776803345),(1212,72846340763301508094984358),(1213,52896666536813259746492494),(1214,8264857502583775559738),(1215,9150287705671201398812),(1216,1116976276981891161),(1217,131955220668523),(1219,96768768532615),(1221,8264979100320718872634),(1222,702614874425614390),(1223,4612235524109763330110),(1225,8486335536606225973407),(1226,102265252479034),(1227,8892141388779454971934),(1228,8265100726655300206736),(1229,10604208158),(1230,70729023428980979902275750),(1231,96768768688143),(1232,86869673861150),(1235,711637467111596062),(1236,102265185591326),(1237,16644833409),(1241,1117024664621293736),(1242,4501419935184466886730),(1243,1117015867252736089),(1244,576514084792131664),(1245,5829855740962542395422),(1246,3579091738697908314141),(1247,7896134288640320413774),(1248,8634085116382599127127),(1249,8929233021562488823895),(1250,96768768655499),(1252,127004197142558),(1253,128104850071694),(1254,532372856252041408883350126726),(1255,579425459516324627911827079302),(1256,9187564044872226013353),(1258,842269899086880907),(1259,58639839069350577686372486),(1260,544988887534731344),(1261,4612231017210392829981),(1262,114912791191690),(1264,15772459214),(1265,16175112368),(1266,4746653364357731243776642494054534),(1267,69521130766643865874161798),(1269,86867861291024),(1271,8265069165717538734161),(1272,7637740263321761865758),(1273,5829689089633716256790),(1274,4624869764775942602002249773301894),(1275,1116991675178483832),(1276,8265105178570498179094),(1277,8929233055646141317142),(1278,1089988765688963158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577934,get4 s2577934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25dc2d383430b69 0x41c14c869a8b4f 0x21244ac4047808e 0x12e425b86ee8f5b) (w 0x212628987268fc7 0x1ca24acc3ad0e39 0xd1437349778a92 0x2616209841707d2)) (q (w 0xd5c23582130995 0x1fac05b85be8427 0x341c449898726 0x34080438982de) (w 0x147c3a849918022 0x12dc07a49a38a36 0x4541eb839881eb 0x1cf42b343998826))) (q (q (w 0x159e405872687af 0x26e24d2c80b0c45 0xfa42d549ad87d2 0x269c31549af8b76) (w 0x26c601f8100934f 0x26e630080e70e31 0x271e2be838904f9 0x15da4e9c5110e11)) (q (w 0x1caa1f7c3f107de 0x14e44a843f18a86 0x15de28b871e8a87 0x254637d80c30d11) (w 0xf9c20a830f07bd 0x1c5c28c871a93bf 0xeb431d49a39346 0xcfe001833e93d3)))) (q (q (q (w 0x19fa4f6c2390af9 0x148c2bb49ff81e6 0x1c7c28f87548aef 0x22943444805900a) (w 0x1d6c28a8718914b 0x131c0e8895c9403 0x1d541f487169407 0x1ba42b3870e940b)) (q (w 0x3c418083e08acf 0xbe431743018a3e 0x71e0e383888c5f 0x281e31185210c1d) (w 0x28262a8854b0eb5 0x1a92505c51d0c4d 0x15dc3d94a0d9212 0x1ece50685ec8aef))) (q (q (w 0x25164a285170cb9 0x283628e85170ebd 0x283435b85110d65 0x283e28a8714941b) (w 0x16a2508c88b0bfd 0x17d430b86fb101a 0x285628a87129427 0xe661d780b50731)) (q (w 0x1bda49bc011126d 0x241250bc5cd0772 0x3cc35a49058a3e 0x1c4c49b4a198e3a) (w 0x286e1dc86b4926f 0xd142dc83b90b29 0x28762098415142e 0x287e2f083b90ec1))))) (q (q (q (q (w 0x181250dca1b0b8d 0xfcc37c4a2187e6 0xfa432f4a238be6 0x287a32fc4170826) (w 0x1c32512ca1d07d2 0x1d82513c5e1075e 0x289432f4a219442 0x28961c184c88cbf)) (q (w 0x181a514c8110c99 0x28ae2f0870d113a 0x105450b83430ee5 0x175a516c40d0826) (w 0x1742d54a2f875e 0xa2c49b405d8dce 0x26044c24a31851a 0x287432f89af0e3e))) (q (q (w 0x26be1088934930b 0x28ce37a83450b6d 0x28d635b81a30ea9 0x1a9243bc8770d61) (w 0x119c4ae498b9316 0x28e60b18211146f 0x17f251dc64d0c05 0x15542fb42f585ea)) (q (w 0x21a42ee4a3d911a 0x28fe288865c90d3 0x1242520c2850545 0xebc3834a43927a) (w 0x27043824a458bb6 0x171c1d786a29383 0x16f41d785f4948f 0x292e1d785d09493)))) (q (q (q (w 0x27c2026c1d30099 0xa4413641d38106 0x23c614888f084db 0xc024dec3fb1379) (w 0xb141b24301880e 0x12f615d84bc86cb 0x253a44bc299112d 0x278c401494f896a)) (q (w 0x11be148846e9007 0x3d2234c2bf08d1 0x153c28140f5852e 0x153e25c81dc8a07) (w 0x24aa191c16b0645 0xfec2ba492b8816 0xff61fe879a87f7 0x2172055c2910155))) (q (q (w 0x14441bc4575895e 0xaee15d836486f3 0x24121b2c2910c89 0xae42344405880a) (w 0x71629c81c48573 0x15d2234c29b1255 0xafc4cc45198a32 0x16ac1f58596857f)) (q (w 0x19160e583888aeb 0x11e224ac4950e4d 0x4e42fc44798a22 0x34e14080d28f37) (w 0x217635283ed0bd9 0x24163158a2b0e3d 0x1cb43958a290e5d 0x1c6c40686029257)))))) (q (q (q (q (q (w 0x203649486270b6e 0x24a6143828513ed 0x2666143828507ad 0xe6c42382cf0e29) (w 0x25064a086bc93e3 0x1c3a514c1d10949 0xeb43534a2b91e2 0x12d437946a38d46)) (q (w 0x252a379c7650e8e 0x211a065c1b30196 0x138c2f04747875a 0x1d4425787488ecb) (w 0x1d54257874c949b 0x24ee49d8704949f 0x1ba2113c2271005 0x1be2401c725096a))) (q (q (w 0xbcc0174a51896a 0x1cbc1d6870c805f 0x17f425785fe85e7 0x1c54257871694a7) (w 0xa340fd82a294ab 0x295e3c5826a851b 0x1d3252cc4b10ddd 0x12a43564a5194a2)) (q (w 0x12a43924a5b8d62 0x6741284a5d8e52 0x26764ce81ec94bf 0x1f444fb83ad0e85) (w 0x282e505860e94c3 0x1d6438383ad0e51 0x1a8e35186b494c7 0x1c9a532c3eb0e39)))) (q (q (q (w 0x1c3a533c6a70a42 0x5c442b4a6981e6 0x1e2c231861890af 0x29b6231826a94d7) (w 0x29be3ac84a90e95 0x245a538c1570949 0x3dc2c14a739232 0x1dc43734a7581fa)) (q (w 0x148c3214a778d42 0x3fc2c64a798c6e 0xc5c4314a7b81fa 0x224419982bd058a) (w 0x1ab425a86a09123 0x1d1652c874494fb 0xcca4e9c9d30e19 0x12d43784a59874e))) (q (q (w 0x188a3a2c745095e 0xc2253fc621095e 0x102c3734309865a 0x1882205c7c10c32) (w 0x18aa3e0c715080e 0x1c4a540c71f080e 0x29ca30fc61f080e 0x101c3124a738106)) (q (w 0x101c2df4a838e32 0x9bc3134a858ba2 0x101c38d426f8c42 0x2a0c3e088d704de) (w 0x235e0b889c484df 0x2a1e38d84070c4d 0x2a2615782b10665 0x196632c84390cb5))))) (q (q (q (q (w 0x196e44984390da1 0x1b4621c843b0989 0x101e30684070d11 0xe941e1881f1509) (w 0x1ebc01685350f52 0x1fc427184070816 0x19cc137481f950e 0x1ebc016881f09f2)) (q (w 0xc14432426f8fe2 0x127443246738562 0x1eec4378863055e 0x19ce3d483bf0ce6) (w 0x1eba137c26f1501 0x51454247bb89f2 0x1404203802d04ae 0x1f0422f8535080f))) (q (q (w 0x2a1c54084e30f76 0x9bc1aa8a830fe2 0x1ebc279840b005a 0x18fe4c4863e84df) (w 0x9be13784f70f5d 0x18b424881e50109 0x4dc4338a80810b 0x9bc1f1853b0a6a)) (q (w 0x102c3d7861f06aa 0x5041fc4137805a 0x2a1c09b802d04de 0x2a042718406826f) (w 0x2a1c541845f0a6a 0x1ebc27c87c1026e 0x13cc3d784f70fe2 0xb601681350f5e)))) (q (q (q (w 0x48a09bc15f14e1 0x237c33c426f81aa 0x4de0ad813687f3 0xb22203c1b11169) (w 0x48a205c7390db2 0x79c0c3445f80fe 0xb42a245358366 0x15342a3875a8a77)) (q (w 0x260c255874e8a8b 0x1ebe12b85d88c3f 0x1d623ddc02d1479 0x16aa3e0c5470a92) (w 0xb43b8811900b6 0x18644d286148ee3 0xb43b88a768fe3 0x207e01688e88ee3))) (q (q (w 0x233a449c02d0825 0x259a46fc02d0522 0x12c437348e9805a 0x127c4a949678e2e) (w 0x254e26584c908d6 0x1c9a442c3191109 0x218a4c4c6e9080a 0x1bc218cc319063a)) (q (w 0x209218ec9830c3e 0x7e407a461f805a 0x15162a2876083f3 0x1ca220ac02d0829) (w 0xd0c38c4495892a 0xb41ee46f18dce 0x1c3c4c0841287bb 0xb45164413805a))))))) (q (q (q (q (q (q (w 0x1ba42588726904b 0x45601681149303 0x452440c02d1101 0x1f042a249838166) (w 0x1a6407388968a8b 0xb42ef86050c52 0x17cc47086148f83 0x88c0d5857c934b)) (q (w 0x28de0b18a36945b 0x9e24c2c02d1309 0x45a516c27b145a 0xb41ed4117805a) (w 0x1ba42a586f887b7 0x29c624a872e947b 0x55a53bc0f71271 0x25dc3974a818362))) (q (q (w 0xb444b49779412 0x1e8e01687a2912f 0x1d4a2c8c5910ded 0x1d52504c6f70962) (w 0x462541c6f90962 0xb41cb4119805a 0x105e0168416872f 0xf7a330c02d0cc1)) (q (w 0xb420843df805a 0xe6e016839a8823 0xf821cec02d0739 0xb419343e1805a) (w 0xc960168324864f 0x1e92194c02d0651 0xb421447a5805a 0x2236016888c8853)))) (q (q (q (w 0x227a4c7c02d131d 0xb4487489f805a 0x76016801c921f 0x134a45dc02d1175) (w 0xb44ec44d3805a 0x236601688d893b3 0x233a237c02d08dd 0xb449f48cf805a)) (q (w 0xde60168378927f 0x277a45bc02d116d 0xb444d49df805a 0x28760168a1c9137) (w 0xe6232fc02d0cbd 0xb43bf4399805a 0x1f9e01687e68eff 0x22c24f8c02d13e1))) (q (q (w 0xb44a048b1805a 0xb601684789283 0x1d7a23cc4af0a75 0xc5c4604a858a96) (w 0x23061aa84c905be 0x19e2543c0e70229 0x81c2db86271002 0xae40fa8215026a)) (q (w 0x1d2434b873d0a66 0x222c313480189e2 0xfd430181350e36 0xc421fac6db0e7a) (w 0xc461aa83c70a12 0xb7c18883f50f51 0x190427886971002 0x1b6c39e84fd09e6))))) (q (q (q (q (w 0x14dc20443c786aa 0x16dc02d81450bba 0x189c1e386f5028e 0x45a03cc079026a) (w 0x18fc30643c781ca 0x81c00e43f58fd6 0xe6a284c9e30813 0x834191463f816e)) (q (w 0x200616783288647 0x46203cc4ef00f1 0x11bc3d94a8b8a6e 0x10643ff861488df) (w 0x7bc01181848833 0x1ffe28584c68f67 0x2a360e481cb0546 0x2a343b4896f12e5))) (q (q (w 0x278c0c2802303de 0x25ca4b7c93509e2 0x2a3449981bf04b6 0x24d44b789c503da) (w 0x295c30c496f93c6 0x222c33f497394da 0x25cc352860f0bda 0x67429884f30236)) (q (w 0x1f8413f81350282 0x24ca4b9c96f0366 0x22aa52bc25f04b6 0x239c018882d00d6) (w 0x7b40f78023030a 0x278c52b89730282 0x133c4b784f108c2 0x236c0f7497380f2)))) (q (q (q (w 0x6b426388db83da 0x13c44b78973093e 0x1b9c1b489a492df 0x22ea4b9c6e50df2) (w 0x18ac307836907da 0x17424d2c6190bc6 0x1e44d285f705fe 0xbfe09a8141028a)) (q (w 0x1f7608a85550fb9 0x50403c89a50a6e 0xbfc3524a6d826a 0x16f447085e085ff) (w 0xbfc1b48a6d016a 0x5140a08135134a 0x2d6279811b00f2 0x1c0a17fc0590231))) (q (q (w 0x1fde30b86870fee 0x14cc3fb811913e5 0x21ac2d447f78a6e 0x26464c889c690d7) (w 0x2a2c306882f0c41 0xd8a4d2c5370a66 0x67444487bf0016 0x24d44168927134a)) (q (w 0xa144f1899108d6 0xfd40a38141053e 0x4d403c84cf016a 0x13c421684f3028a) (w 0xda417e89b486c7 0xf8c54586190c46 0xe9428784c30836 0x124449384190fee)))))) (q (q (q (q (q (w 0x40419f803f05d2 0x240413d893d0472 0x14cc2988277077a 0x133c1fa81470282) (w 0x13cc0a2813500f2 0x8e605a82a303ea 0x77629b853303b9 0x100c2d580590c31)) (q (w 0xbe418887a907c6 0xd7454486d1066e 0x6740ee804f124e 0xd8c15181f50472) (w 0x246c09a8079028e 0x284c278842d016a 0x13cc09a81470282 0x131a0eec537003a))) (q (q (w 0x142c1de89e30c8a 0x97c12d82a1053a 0x1e426780b503ba 0x2d4103896e816b) (w 0x1a544458706816b 0x152438c86010c4a 0x77429b890483bb 0x51409a80b50282)) (q (w 0x8e60d98a4283bb 0x180c38d80e7112d 0xd7607181148623 0x1e921b1c04f0231) (w 0xcf420b441985f2 0xe0404985708f4b 0xe06256853a8127 0x16023fbc4b90a75)))) (q (q (q (w 0xe02062c0c9018a 0x3cc38d40c98aa2 0x11600580449113 0xc22482c9a30a75) (w 0x494301496f862a 0x269627c8708824b 0x26d64ad807b02b1 0xf6a16ec2dd0675)) (q (w 0x25c400649c786d2 0x25824f9c1b10f26 0x146c29d496182fe 0x284e02785608a37) (w 0x125a521c3ed0fcd 0x1c4fa4a6d85fa 0xf40264007801a 0x279a006c3370122))) (q (q (w 0x6ec0df800300f6 0xb240bc84bc807b 0xef2026c353074e 0x1ecc0f640918476) (w 0x6ee216848a82f3 0x1a9211dc059022d 0x1c9a1a9c7bb0fba 0x13bc1f843a7895e)) (q (w 0x17e4353870f01d2 0x122418a80d6877b 0x12f60fe894c87e3 0x6a23d9ca0f0e99) (w 0x13220d4c3030ad2 0x1ee43e8430386ae 0x22a40f688ed0896 0x233c37d45698366))))) (q (q (q (q (w 0x1f76144827a8f77 0x45a3fbc7f70dc9 0x7ec4a548a9809e 0x1f424a6c1ab050e) (w 0x14ea4f3c285050e 0x152429d49f58a26 0x2a263868513141f 0x154420a83eb11f9)) (q (w 0x75e37d81d70696 0x50c2fa83f5150d 0x1ef42a8c617027a 0x1bec33481d710d6) (w 0x51c09a886a91fb 0x23f647e86fd0cd2 0x4c40a188f30c2d 0x23f434381470dfa))) (q (q (w 0x1a1c0bb88fd03be 0x77e33484ad0f7a 0x19a2479c51b0df5 0x1c243de888f0192) (w 0x1bf40ef870309ea 0x242437d40c9826a 0xfd409c81df8bea 0x21ac30b87bd0232)) (q (w 0x1bea47ec6690192 0x3243de88fd0aa2 0x154647987088193 0x1bf2479c17f12b5) (w 0xa6430b813503ae 0x129c54441d78d0e 0x25a20ebc1d70e0a 0x1c0c25286410952)))) (q (q (q (w 0x6cc25d84cf09ea 0x1afc06481d7129a 0xd6c23048fd8236 0x25340d989e7094a) (w 0x187426a49698d7e 0x9dc10b843f083a 0x25340d984bb094a 0x274c25284610d7e)) (q (w 0x6cc38486bf129a 0x3240eb88fd12d2 0x45a30ec11b0976 0x259407186170532) (w 0x1f2c3e8838b1202 0x25340f6804f03fe 0x1a1c35f81b30f06 0x46c06481d504ca))) (q (q (w 0x3260eb861d02e2 0x7c4265832f08b5 0xcbe21f884283af 0x12fc30ec9e71295) (w 0x32438386bf0236 0x61c035830891fb 0x122c49284910982 0x81c38343098366)) (q (w 0xc2426549258192 0x122c49288ed11fa 0x324383811b0366 0x131c44a895c8613) (w 0x252c47689e6912b 0x23f608d86bf124a 0x1f6e4f387db0fc1 0x20c175837703e1)))))))) (q (q (q (q (q (q (q (w 0x257422e87da86ef 0x23f40d58925146e 0xcbc2a389fd0612 0x1c3406487070236) (w 0xc2427e84fa8613 0x1b943fa8326865f 0x124419e832d05f2 0x7bc49a84cb009e)) (q (w 0xa8a193c17911b6 0x6ac49a8a5713ce 0xc9c10387010366 0x46c197870b040e) (w 0xc2618480c90e0e 0x59435f89250c39 0x32438384610ad2 0x46c18481090366))) (q (q (w 0x1c1c22484c48613 0x1c2a193c4610192 0x9dc27882171146 0x118420e87090906) (w 0xcb608d89d30212 0x26dc197c2570a05 0xfcc2fa81390b9e 0x1fda224c4fd0dfa)) (q (w 0x112420a448386aa 0x27f42a384830dfa 0x210c19e89d30e1a 0x1ef4343832d064e) (w 0x32438383090cd2 0x14a2193c461087e 0x124c38589fd0a8e 0x9fc4f3866509e2)))) (q (q (q (w 0x324383811b064e 0xc9e4e9870d08c2 0xc2433487bd0fed 0xcf44d686fa865b) (w 0xcb438683550dfa 0x1c2444780c90e0e 0x11263de8550865b 0xc2433486e50972)) (q (w 0x116c0c083388907 0x3f404283368303 0x8844808279090a 0x2160c082db0f56) (w 0x2120c0c3090891 0x8443e889e70c5a 0x13140e783270792 0x46c06487070996))) (q (q (w 0x12dc25987030e0a 0xcb418486690302 0x12cc29d40858906 0x1c2c22e88728303) (w 0x279c151824f08ca 0x324383808508ce 0x8843c441cf8236 0x1faa224c9210f56)) (q (w 0x14a608c89090ff6 0x21ac37d83090f7a 0x122418384490c2e 0x8343e889e70cd2) (w 0x73c25f821508ce 0xc9c1968483010a 0x46c06487070612 0x2140c08704810b))))) (q (q (q (q (w 0xc2433487bd13a6 0x1c0c25b8550810b 0xc2433487bd010a 0x1c2c05a86fc810b) (w 0x1c340e7c5470a96 0x21604280c90e0e 0x87c21285630ad5 0x91c1258445012a)) (q (w 0x144c0c0409582ee 0x21ac29486fa843f 0x19dc2e786170286 0x1c1c235870b04ae) (w 0x252123c6870192 0x91c25b850109ca 0x21426782650d0e 0x1c2c22e870d039e))) (q (q (w 0x119c381811b08d6 0x279c10f80c90e0e 0x324383870d039e 0x24ec4fa40958236) (w 0x119c46d81b30e0a 0x73c13287cb13ce 0x7406487070e1a 0xf7a04ac11b012a)) (q (w 0xdc210fc52d08ee 0x173c37e870b0cee 0x279c096813508d6 0x46c34380950142) (w 0x25622e80c90e0e 0x91e0d984f5044d 0x12f44a5819914ae 0x1afc3de82070fc2)))) (q (q (q (w 0x21406487070e02 0x1eea184c0950236 0x1c340e78085084e 0xc9e18480c90e0e) (w 0x7425e82471295 0x1c1c04286bf064e 0xc2404a811b0192 0x91c0cc82a2848f)) (q (w 0x13bc0424095812a 0x12dc3c24095812a 0x9dc0ce8839048f 0x1022196c7d10446) (w 0x1c1c1848095064e 0x279c19640958192 0x133c3438211041a 0x46c0648707010a))) (q (q (w 0x249433487bd03ea 0x1c340e787ba8613 0x12dc14b80c90e0e 0x73e04282f70d0e) (w 0x132a17bc8871129 0xbdc0d981ef011a 0x1c1c18486bf012a 0x46c0e786690192)) (q (w 0x235407e8086864f 0x1aa196c1ef008a 0xcb4462879d09ba 0x7b40f78023064e) (w 0x21404a82f70366 0xc2406487070d7e 0xc9e08d81cf0cd2 0x11c13e80f903bd)))))) (q (q (q (q (q (w 0x1f343ce87ab0c2e 0x7bc011804f0ffa 0x25417b81b303da 0x32438386bf010a) (w 0x46c0e786690612 0x1f943144085864e 0x32612c87e0812b 0x18643118a6d0c4d)) (q (w 0x151c34d411b8c2a 0xe7c44841cf8d32 0xdc2b841df89f2 0x22ec2f3809706f6) (w 0x45408b801b13be 0x105444982e501ca 0x218c24082de8037 0x10b421b82b50b36))) (q (q (w 0x13c434c40978856 0x2314013890c84b3 0x152c45842e58f06 0x1a6a193c69b0613) (w 0x233444983718a96 0x4d4345812d0b8a 0x13d4084845a8813 0x130c4e589b2884f)) (q (w 0x40a224c4f108b6 0x40e0028003024e 0x116604184591169 0x1a24093898d0811) (w 0x11de09a84098d16 0x1012240c3eb103d 0x24c40f6440587da 0x1a5c3cb86268907)))) (q (q (q (w 0x49c023853a897b 0x12bc27787e90a26 0x139639384f50e4a 0x1cbc272881107bd) (w 0x1c3c28f82f901c6 0xa44f244e58e4e 0xdb404180390246 0x14ec27b84f5008e)) (q (w 0xc2c18683151356 0x13d439284af09de 0x1394393870f0a3e 0xdb414f89d48617) (w 0x9ec4d5853b008e 0x13bc272830b0092 0x147c27a8725095e 0xa8a185c7270e1e))) (q (q (w 0x80c476430d8a16 0x14061d9863e89cb 0x142e35388f50b8d 0x224a0fcc05903f1) (w 0x14b63848529875a 0x26922a8c4b30c3d 0x1e43ae45638186 0x1e62a485470eae)) (q (w 0x17722b4c299020d 0x11822b5c72b028a 0x1e0a2b8c78308aa 0x173e0d981ef031a) (w 0x26c230ec8ed08c1 0x2cc34440a5814a 0x10e021896e8c5b 0x15f20dbc1b71291))))) (q (q (q (q (w 0x1eb429d457d83fa 0x19963b5853a8c7f 0x1772334c3af0b29 0x1ca233bc5e10a22) (w 0x211c3734687948a 0x27bc39446e593e2 0x6cc24546fb8b4e 0x1c061fd87188dfb)) (q (w 0x26fa386c1430bad 0x18aa3c2c6870686 0x1e2635b8607078e 0x16823ddc54b0c55) (w 0x291c3cf47bd85fe 0x1054353479f8b8e 0xa4409381351316 0x41c422833d0a6e))) (q (q (w 0x6c416b80d48f97 0x204420a42d78052 0x49c422833d0a6e 0x9123edc107026a) (w 0x20443978a71071e 0xa840e38815015e 0x9c4139820703fe 0xac0f981f10f06)) (q (w 0x14dc14880fd12fa 0x211443680830a7a 0x1c8c09681270262 0xa7c45740af826a) (w 0xa8a0e3c02913ae 0x7bc06881ab14ae 0x71e0e389e484e7 0xb5c48b82e5019a)))) (q (q (q (w 0x1f6c05787df0052 0x246443687cb025a 0x275a057c1070106 0xb9416e42d79232) (w 0x246416b80030052 0x25ea16bc11d0106 0x20c0f887fd130e 0xe3c14f82d6871f)) (q (w 0x1744037871e85af 0x71c175438f8bee 0x2464041811d05ca 0xb5c002800b019a) (w 0x14f41ef838e838f 0xb96201872a85af 0x204416b870f0616 0xb6401580850f06))) (q (q (w 0x79a16bc0e305f2 0x81c0d982771222 0x6cc3c187cd053e 0x3f448b82d705ba) (w 0x4b40e381230fb2 0x20c48c8127026a 0x18dc0818834838f 0x105216bc291060e)) (q (w 0x1a9c1a585371316 0x4d414885a10d62 0xc2e1028207024e 0xa4407187cf0d49) (w 0x3345238416871f 0xbaa1c7c38f0fbe 0xa4416b86370056 0xc2c0f7804903e2))))))) (q (q (q (q (q (q (w 0x114426542d78106 0xcf41a583390d62 0x4b42d085ed071e 0x4d43538131024e) (w 0x71c18581f105ae 0xa4404180af05f2 0x1052057c1070a6e 0x169c09385371446)) (q (w 0x71e09a86e90262 0x47c08e89610f05 0x14dc45886f8823b 0x1ba409385f3142e) (w 0x1b9a16bc12d026a 0x26fc37a80b707f6 0x18f400a88cb010a 0x34403e811f0fc2))) (q (q (w 0x1bb416b893504e6 0x4b42e681350dd2 0xa44350820713aa 0x24444554273838e) (w 0x7b40f7811f118a 0x81c4ea82730366 0xa4405786a1038e 0x114c04b40af820e)) (q (w 0xbec182834f14b2 0x17a204bc2bd0586 0x4d433681271162 0x1cd20e3c537052e) (w 0x13cc33d825707f2 0xa5c2c985c309ee 0xa5c0e3867c84e7 0x170c1398085075e)))) (q (q (q (w 0xa5c09a866d0b26 0x41a057c107015e 0x11a057c0af08ee 0xcea057c0af021e) (w 0x1cba0e3c2af0562 0x1e43af42739456 0xb5e2a386f680f3 0x230217dc3550da1)) (q (w 0xbe428c430b88da 0xd3e23584ca8697 0xaea1c7c43b0c89 0x3fc53a42bb8586) (w 0x6be0d7892c87f3 0x11215cc2c10571 0xa5c1234045801e 0xf1e14883c6848f))) (q (q (w 0x218a15bc2b7015d 0x11f405744038da2 0x11f64aa80ae88db 0x20ba28cc3550ce5) (w 0xa6408a453d896e 0xaf615e83188533 0x1a14dc29b05fd 0x13cc0ef400782de)) (q (w 0x25e162809682df 0x27ca0efc1070fe1 0xa4400d431981fe 0x164e288884e8037) (w 0x14f22d3c54d0efd 0xb1415e453d852e 0xb1603b8318857b 0x1cba18cc5a50109))))) (q (q (q (q (w 0x5ec0f546459092 0x148434e41eb80fa 0xad426f466d8da6 0x147c36a41298252) (w 0x169434c44df8d86 0x19ee4d086228ce7 0x1cd62dd85470b71 0x18a42c9c3690b25)) (q (w 0x152430047cb8c32 0xa443b847cf8c0e 0x1a9c46f870e8ee3 0x145c35347db8e5e) (w 0x128c26447e58e5e 0x289c1f485d08fd3 0xe4c20b8415075e 0x1fc646986288fd7))) (q (q (w 0x1ae455806b0b9d 0x18aa3fac1e703dd 0x16fc30c861b0fe2 0x18b631685d08fe3) (w 0x185437380f30d41 0x6b60d681788d43 0x1fde002800b010d 0x159a3ddc7bb0c35)) (q (w 0xfac00d456792ee 0x16fc11486248037 0x186c310860d0c52 0x1b9c1f486f88453) (w 0x15f6101857c8dcf 0x1fee37b84b50e95 0x7ca3fec4f70f59 0x13c29e4815936a)))) (q (q (q (w 0x12241c78490903f 0x100c1df841a8913 0x3f4015897a877f 0x1ec426344038f06) (w 0x106e04181870f9a 0x78e24381e30891 0x78c0f984550915 0x13fc436841b0982)) (q (w 0x1d7a0f1c0830072 0xd0c208441b8a0a 0xd3e101834e8823 0x7ca224c4ef0f59) (w 0x5142df448782fe 0x20be27c80848a0b 0x41c31284a9141d 0x2126310862b1336))) (q (q (w 0xb72399c4a90e65 0x3a41ef484f8006 0xf7607383dc90c7 0x29613d80a504ed) (w 0x1a94073878b0bd9 0x27fc344446388c6 0x24243cb85ea8f17 0x21b609a856890d7)) (q (w 0x17aa15dc2bb10c9 0x1242439c5bd04ae 0x221e0d982b50562 0x16d22ccc8990b31) (w 0x223e2d683f305c2 0x22562d684b10eed 0x3442d480150fc1 0x197c449834f075e)))))) (q (q (q (q (q (w 0x4b42ca8415067a 0x167402385a1040e 0xc842d788950522 0x223c2d683f30a96) (w 0x168409a85988b43 0x21941cf832a8b33 0xe7e2a585268657 0x7cc45a802b109d)) (q (w 0xb9c04945a18106 0xb9e25c84288127 0x111a2d7c79d1189 0x136a427c177096e) (w 0xc1c33844db850a 0x138c10d8542860f 0x19c607983e08a87 0x1bfa447c3ad13b1))) (q (q (w 0x10bc388873b0932 0xe5a21ac7ad086a 0x164c2dd46ff875a 0x18aa2c9c5ab0b72) (w 0x16431247118f96 0x84426473b8b6a 0x21362a587548f97 0x101e001807b080d)) (q (w 0x17f22cbc8e90b2d 0x17da44ac4a909f2 0x17b42f585f50a86 0x79c48888148a87) (w 0x6cc13b80cb1202 0x228e514848a9133 0x17dc27185110931 0x6cc44c88a3083a)))) (q (q (q (w 0x17fc44a85f50a86 0x12ac25385e90be6 0x12ec2f88379095a 0x6c41fb43798c0a) (w 0x9b21fbc9d7058a 0x28bc392441d833a 0x150e17086a68933 0xdb440888e90b39)) (q (w 0x14dc09a81270262 0x205a1b6c0af008e 0x13c4351459d87d2 0xe4c20682910b3a) (w 0x17a614f80d08b3b 0x27842f4811d04f5 0x11c2ce81b306b6 0x4761b680af0642))) (q (q (w 0x474096885f0bad 0x197a08ec3e9008e 0x14dc098812d09e6 0x167602380af0642) (w 0x19fc096849b0b8d 0x1acc02386b509c6 0x1674042449b8522 0x40c091411d823a)) (q (w 0x13dc24d4103819e 0xa443cf449b89e6 0xa4433f8047025a 0x47424d8085059e) (w 0x136c230449b815e 0x61c103892f0fea 0xad42d7459d8366 0x1f44558461023e))))) (q (q (q (q (w 0x126c4f0859d00ee 0xc84023811d087e 0x17a208ec36d015e 0xe2c333887d0c3a) (w 0x1f408f88ab0f6e 0x278409a81b300ee 0x6dc48081608937 0x167414f892f02fe)) (q (w 0x1b1c24d81870f06 0x11c0d9813513c2 0x5e20b0c0af0642 0x5844ca41b789e2) (w 0xdb40238291023a 0x7244ab88da823b 0x126e09a804682c3 0x19542f683450b31))) (q (q (w 0x119435681270262 0x1abc05788710d62 0x291c1f48085023a 0xa4412e849b0d4e) (w 0x25d21a2c047002a 0x131c09881cb1426 0x72e0fd80af0642 0xd140e584110d61)) (q (w 0x126c35383e9148e 0x5412e825b1246 0xdb4023853704be 0x72e0578291023a) (w 0x142c12ec4f30109 0x14dc2068343025a 0x26541488047015e 0x1f821a1c291008e)))) (q (q (q (w 0xd0c35882071406 0x72c08e836d0522 0x13cc022826e8687 0x58409681bf0082) (w 0x11943f0846b02f2 0x4d42a1426f840e 0x9bc358812710ba 0x11c05781cb0686)) (q (w 0x72e148811d06da 0x1a9c2f68a1b0525 0xa4409a8127025a 0xf7a0e5c1cb008e) (w 0x1540d383db0136 0x11f423681c100ae 0x16b436282fd0f1a 0xa4428a8727092a))) (q (q (w 0x204408e836d03aa 0x2bc09884bb024e 0x20441708047026a 0x11c09a80af024e) (w 0x2bc2cc85b280ab 0x23a40238131023a 0x49c40880af0a6e 0x14dc2cb8047026a)) (q (w 0x49c4088131015e 0x4a202bc047026a 0x20c411f80fd06ea 0x24cc3f08a2d04b6) (w 0xb3204dc2070bd2 0x272c392804f059e 0x2bc190809b1472 0xbdc4a683930e46))))))))) (q (q (q (q (q (q (q (q (w 0x81c02381350d8e 0xb0c15f87e88137 0x2bc190894d0136 0x11c09a86c70262) (w 0x49c40882e5040e 0x2bc08e872705fa 0x72c09a80570e52 0x26e1b68055008e)) (q (w 0x1f8413f80530a55 0x1ca404d8085002a 0xdb429b851500ae 0x11c09a81271022) (w 0x6ac0db405380aa 0x4e4052405582c6 0x158402a881b025a 0x25740d583cb050e))) (q (q (w 0x17a4064893280ab 0x98448d805793c6 0x2942b0409b926a 0x4e409681ab050e) (w 0x181427b8a3a823b 0x6f44358909010a 0x272c3f0804f04fe 0x26c08e80570332)) (q (w 0x14c09681391022 0x13e41fa409b80aa 0x1fc40718115023b 0xd840cc881b044e) (w 0x26c131883100a6 0x15414487e10332 0x14ea0d3c09b0292 0x27541bb865f1302)))) (q (q (q (w 0x14c28a89ab034e 0x295a04dc09b00aa 0x17a40bc87e10356 0x278c04d893508ca) (w 0x234c434409b80aa 0x1fe444b41a78f82 0x69c30d868b0ba6 0x295c4d5822709ea)) (q (w 0x4c409e845d13c6 0x664127809b0286 0x119446d419980aa 0x50c0cc81ab1036) (w 0x22e20ccc0550136 0x11ac4e589ab011a 0x6643f0827f0bd2 0x15404d813d1022))) (q (q (w 0x26b202ac9e30a2a 0x1ec2c6409b8a96 0x1c6c40586f480f7 0x228c0f380ca8333) (w 0x3f42c040cb8366 0x1c6c029875e834f 0x19d44e186408383 0xfac3958a851126)) (q (w 0x1c6c09a812d0e56 0x14ea0f3c1270c06 0x2cc14d423f8382 0x9be09c880c84c7) (w 0x1642db813d0621 0x189c05981c10232 0xa4e34b867903ce 0x9ba166c3ad0611))))) (q (q (q (q (w 0xb6c2c0426f8286 0xa4c13785dc85cb 0x1e8a0f3c1e70cf2 0x268c11f426f80b2) (w 0x1eb4542823e8527 0x1d5c1e885b68687 0x79c37a88eb07a6 0x1e943e54345950a)) (q (w 0x9c38489c3068a 0x10340f3807d019e 0xe2067c0c5150a 0x105c1cd833d0596) (w 0x270c54280b103ce 0x33c2c080cd0e12 0x4921a2c40d018a 0xf4c38d85b707d6))) (q (q (w 0x270c1a286f51126 0x33c2c080cd0e12 0x316542840d018a 0xc36d873d07ed) (w 0x31606281e701fe 0xd74066c3ff03cd 0x31431380b10382 0x293427c80d8818b)) (q (w 0x5f410181d6819f 0x81c02a40d988ce 0x3644cc89d680ab 0x1e4452684a70eae) (w 0x1b6c0f387510212 0x14ec0628581013e 0x4964d18a850382 0x1f2c22d84c30ead)))) (q (q (q (w 0x4243c88a4d094e 0x261c01380290ea2 0x49429d81d783ce 0x4964d18a850382) (w 0x8601380210f05 0x1604486809f1189 0x3140928021004f 0x9a062c1e70db6)) (q (w 0x860f380210db6 0x15c43df4027819a 0x79c0108027007e 0x13e409780d48043) (w 0x3143958a4d019e 0x8fa013c00b0042 0x314395802700f2 0x662013c0211346))) (q (q (w 0x1e401087510382 0xa4a01fc0c50e56 0x31439580790042 0x1d5c06c8998819b) (w 0xfc0668a4d094e 0x9c2c0809f13ae 0x1d4408481e70db6 0x840eb40278042)) (q (w 0x1e40108293004e 0x1caa010c0c50e56 0x79a013ca8500f2 0x189c072828110aa) (w 0x1acc3af8a0d0c06 0x24fc1f9856a807f 0xa8414f86970156 0x3940f3873d125e)))))) (q (q (q (q (q (w 0x189c013875f007e 0xf1a01fc6b30c06 0x189c01f8079809e 0x1caa01fc6b30c06) (w 0x27e19e8355113e 0x27c103890303cd 0x1d7c30181e70eae 0x106c431409f807e)) (q (w 0x20c19b82f90e36 0x1c6a055c60303ce 0x12c0d440c581d2 0x9ac1ef81c30066) (w 0x75438d80338216 0x106c0f380c50642 0x129c055808f0b6e 0x180c1408027047e))) (q (q (w 0x314135408f8ebe 0x27c04781ef033a 0xa0450681e70106 0xfc3af86b30c06) (w 0x10540988a32811f 0x27e301872b07e6 0x23c04f8135007d 0x9e013875f007e)) (q (w 0xfe0e085630229 0x49c2ee89830c4d 0x9c34b81c10272 0x64c4ce402784ca) (w 0xe2c506408f82c6 0x2224359409f9346 0xcec02482dc8157 0x1f3402784bc8093)))) (q (q (q (w 0x229a066c1e703de 0x114419c40cf88ca 0x81c3ab410b83e2 0x180a092c751094e) (w 0x81c0f34199824e 0x1f7c47981a68353 0x12ac25486f50e92 0xd0c0d981a90eae)) (q (w 0x70e0f380210fb2 0x1f7c07e82e505b9 0x70c3c88a4d0106 0xd0c0f380210fb2) (w 0x9c06281988387 0x70c0ccc6b3018b 0x1f340d981988387 0x1f7a0ebc1c303ce))) (q (q (w 0x79c01089d5034e 0x69e08584ca8043 0x29340a880210331 0x70c1a181e703ae) (w 0x6cc47680d08043 0x1d2406286b30306 0x8437a8791096a 0xd0c0f386db0e7a)) (q (w 0x222401340218386 0x1d741f4852c804f 0x1d7c067871b09f2 0x1d442538757150a) (w 0x20e2062c343149a 0x1e4425780c5019a 0x2aa062c3430ea2 0x169408c804f030e))))) (q (q (q (q (w 0x70441c86970186 0x314010862703ce 0x9c31340cd887e 0x239c04440278042) (w 0x1f5c0c388e50046 0x22401386b28113 0x12d437a846103ce 0x3343a484a90eae)) (q (w 0x1a5a013c0c50686 0xfe0108627007e 0x1d22062c1a9004d 0x3143ab84a9007e) (w 0xe2c055403f8686 0x8431381e7039a 0x31601f80e3004e 0x9f411b81ff07ad))) (q (q (w 0x9c0f381b30716 0x2ac062803f01c6 0x49401f80210c4e 0x8601381e70686) (w 0x50431383110bb9 0x843958135028a 0x9e25f88da8043 0x238a010c0210d2d)) (q (w 0x172c195403f8eca 0x263a055c5cd0baa 0x12bc05785e10a26 0xf042ef85d70bb2) (w 0x13dc01040c589f2 0xd4405580c4819b 0xeec2ea85cb0b9a 0x177c01f80208157)))) (q (q (q (w 0xf042eb83a509ee 0xaf424e83be807f 0xf0401f85db06b2 0xeec2ea85cb10ca) (w 0x21b42e2403f89f2 0x2ac258853b018b 0x151c01f85d90a26 0xfe1e085df0bc2)) (q (w 0x81c50188d112b9 0x176425789f48157 0x17842ef85470bae 0x19dc29d4125818a) (w 0x177c2f0854709ee 0x1bf20ccc5c510da 0x10ac1f1802110ce 0x742e687a909ee))) (q (q (w 0x66429c84b7096a 0xfc09285c510da 0x17842ef85470bae 0x34c0a085bc807f) (w 0x13dc01085df0ba2 0x13cc01f85c70bc2 0x314482403f89f2 0x175c25484f70a9a)) (q (w 0xfc2ed85df09f2 0x32c0fc85c2818b 0x13e421585d7018a 0xe1c01f85db0b8a) (w 0x31627981470b2a 0x12a427b890f0041 0x3142e384f90bae 0x177c01f85db0a9a))))))) (q (q (q (q (q (q (w 0x23e4128403f89e6 0x82092c21b0506 0xf9c3e9419989ea 0x13bc01041a987ca) (w 0x70e2a585e08383 0x75e2dc805b0ded 0x9120e1c1c30ba5 0x2dc34a41e784b6)) (q (w 0xecc38e41f98bb6 0xe6c1ce83690ba2 0x15d444942378596 0x2dc4fd423f8cc2) (w 0x7e438042458ba6 0x2d43a941f98e52 0x1c9c3a787550a8e 0x15243aa4251909a))) (q (q (w 0x152c51a425184a2 0x9ae12881a30d4e 0x1be2149c85904ed 0xa1c22142a185ae) (w 0x15242da416982d2 0x8640d242bd8b76 0x9240b98175043a 0x1a520b9c5370496)) (q (w 0x19720bac69b0a92 0x1e8a10cc7430a96 0x15242ed86250e76 0x9bc2f042498a6e) (w 0x5d429b82490c56 0x14dc17f4249857a 0x18ac2a4862484df 0xfd405980c48597)))) (q (q (q (w 0x51c0a2824885af 0xb964bb8249826a 0x14dc13581470f79 0x1d3217fc2510346) (w 0x1b12188c7250a96 0xcae05a86e10a96 0xd0e3a0854b0e41 0xb8c2c4822f0aad)) (q (w 0x108c20f824d0316 0x5cc278874d02ee 0x53c29b85330042 0x13f425d82510342) (w 0x5ce17280b50686 0x5142f085470bbd 0x514062418b9356 0x5dc2788310818b))) (q (q (w 0x152c2d641a19356 0xa8c0b9821505c7 0xb94195828509de 0x86410889d082e7) (w 0x9bc4d5891b02e6 0xa4a0b9c2e505fe 0x14dc0b9824f053a 0x16ea0b9c19d05fe)) (q (w 0xa1410c429385c6 0x51c05a873485c7 0x5ce172826f02e6 0x1a2a137c0b5039d) (w 0xd1613782ff86e2 0x2cc06284f31355 0xd140b980c3010a 0x5142e340c585ca))))) (q (q (q (q (w 0x5cc05980c504d6 0x9440d182e5068a 0x4d405a8094818b 0x26ac0b9c0c505ca) (w 0xb8a1acc4ef06a3 0x182438f4287850e 0xd141ac802105c7 0x1eec2a5812d0386)) (q (w 0xd660b980c505ca 0x13c4151891d0f85 0x9ac29b8935050e 0x1eec09681c3016e) (w 0xd140b980c506a2 0x25f21aec35905ca 0x87413a81a5002e 0x92c1268253042e))) (q (q (w 0x86411684ef0042 0xa7c108820d0342 0xcac135853706ba 0x4b40e180b70686) (w 0x5cc06283510f76 0x9440d182e5068a 0xd4412e8359033a 0x1eec09681c2802f)) (q (w 0x31617f80c3016e 0x27b20b9c5370499 0x2cc0e741a1887a 0x62c04a87350536) (w 0xfa0d1c135016a 0x2d4124403f8166 0x9bc1318734834b 0x2520c5c1470316)))) (q (q (q (w 0x694124818b026a 0xc0c0e882188317 0x28f414982150426 0x26ac3dd806700b2) (w 0x1a9c2a586b6834b 0x8764d789aa8427 0x82116c4ef1355 0x5c298822d04ce)) (q (w 0xa1c10982ff04fe 0x14c4133422d843a 0x13c412383108493 0x26ac12d82a303ea) (w 0x5e17f8017045a 0x11ac10c820d0619 0x94600b822d1356 0xe3c2c280910425))) (q (q (w 0x83415184c7049e 0xc44010821d0432 0x5c12884f109de 0x5e4d582ff045a) (w 0x5a048c2d70535 0x5e00b81470346 0x1aea0d1c355066d 0x87615782b110de)) (q (w 0x26dc05b88470e1d 0x11741e4422d810a 0xf1c2a486b084a3 0x50416587cf0f12) (w 0x94e4bb8537026a 0xb2a12ec4d10381 0x1832131c2bd00b2 0x98c1294267826a)))))) (q (q (q (q (q (w 0x5c4bb8147026a 0x4d415e82cb0122 0x25dc0ba8145028e 0x9741ce4017802e) (w 0x8d41514091929e 0xa4c1ab8a3c82eb 0x8d60c5805900ce 0x21451e82cf0121)) (q (w 0x13c427983370622 0x9e43b3811f090a 0x14dc126821b0426 0x840c582ff002e) (w 0x1c3a048c24309ce 0x1eea129c71f0a96 0x62c29985250122 0x1b1c2a586e28123))) (q (q (w 0x98e10687b884bb 0x49c3dd81a50f2d 0x6960c582ff051e 0x62c17f82350f2d) (w 0x14bc171872e846b 0x1eec09681c31022 0x2142708531046a 0xa240c582ff0042)) (q (w 0x21413f8243034a 0x97c12d8218834b 0x7d42608090846b 0x2460c582150526) (w 0x13ac048804d01ad 0x31410882190342 0x21421e825d0546 0xc440bb842d09e6)))) (q (q (q (w 0x141c131823509e2 0x1360c582ff002e 0x132c24984ef0349 0x90c10c821110fe) (w 0x62c2838263009a 0x84a026c4f3002e 0xbfc0bb8537107a 0x25c1f884c48123)) (q (w 0x13c42308507012f 0x5c026849d04ba 0x62c10c818b09ce 0xc5424782a281af) (w 0x83413183230a1a 0x11ac43f41a18586 0x13424e81a101ae 0x1360c5825d002e))) (q (q (w 0x79a04bc49d012d 0x3141c68173042e 0xbbc143816d0592 0x21fc26281b90432) (w 0x13c4188817703aa 0x25c042850f05fe 0x13411a84f3085a 0x35e00b818b04ba)) (q (w 0x70c05b884704a5 0x25c06b843b0682 0x13bc21680850042 0x5c28783a509e6) (w 0xbfc026823504ba 0x62c048404d8316 0x12fc0ed81ba8123 0x3140488a4103ea))))) (q (q (q (q (w 0x13bc2798021010a 0x5dc026846b0432 0x14cc11a84f10622 0x62c17f80170a6e) (w 0xa8c0e4892c809b 0x20ac026820d002e 0x5dc131845d0a66 0x127c10681950622)) (q (w 0x62c17f8017009a 0x25e299882a8123 0x13bc10982830041 0x2441278097035e) (w 0x65422e831102ee 0x134106849f04c6 0xb940c5801705fe 0x182a00bc18b1356))) (q (q (w 0x1e40f7403f807e 0x18341e28688809b 0x25e01f81188123 0x13c04b40c580b6) (w 0x20b409a810b012a 0x26ac0a281cf06aa 0x5c00e8545040e 0x31404a40978a6e)) (q (w 0x73c0a381350e6a 0xa8429b89ab028a 0xc5c4374095812e 0x4d44bb40978946) (w 0x14dc00b801d040e 0x5c00e82070596 0x4d416540c58a6e 0x13c404a40d792ee)))) (q (q (q (w 0xd7c404850e8217 0xafc18d85af09d2 0x131c0b289350062 0x236c0bc89930996) (w 0x47c3e680770216 0x9743dd81270262 0x7b40f78023016a 0x5c00e80c501ae)) (q (w 0xcd2062c0950a6e 0x132c49a808d085a 0x43c04a88db02f2 0x7bc0f68023018a) (w 0x14dc00b801d040e 0x772062c09509e2 0x13bc04a40d789e6 0x25dc06b80948217))) (q (q (w 0xa1a062c0c501af 0x7410380c50ada 0x25405a8537002e 0x5cc124821282e7) (w 0x67413f810b0042 0x35c05a82ff018a 0xe3c3ff40b5812a 0x81c06288ff04b6)) (q (w 0x7406b80b50fc2 0x5e04a8537002e 0x83c43d40958a76 0x6cc02440b58d0a) (w 0x11e2024c2d90102 0xc8405787531346 0x1d62062c01709ee 0x1bf43d684c10efe)))))))) (q (q (q (q (q (q (q (w 0x235421584f7018a 0x2bc3a586df0092 0x20419c80050642 0x412024c01705b2) (w 0x20400280030206 0x35e2578094818b 0x22a2024c0490189 0x22d43148321015e)) (q (w 0x3f4071843f000a 0x40e339870a818b 0x18a4062874b09f2 0x18a2062c0e301fa) (w 0x23cc53d84f90206 0x38c339410381c6 0x101c2c680490e16 0x46431441038206))) (q (q (w 0xc84057804f0106 0x41448a81f2820b 0x85c34c8321015e 0x9da085c92904ea) (w 0x24a419080af106e 0x7ca0b9c1710d32 0x3140b9895b00f6 0x4143c9407b8216)) (q (w 0x1d2c254863e820b 0x1d643338321015e 0x163406281ed0406 0x5c3c989470102) (w 0x1a6406188408217 0x20c31481050216 0x214444941058f26 0x3841d283c30e5a)))) (q (q (q (w 0x30c059870b0bbe 0x24341268017013a 0x2bc36f827d042e 0x20c314896b0642) (w 0x1634062819102e2 0x1a644a387930102 0x30c385409d820a 0x18a40bc84f900f6)) (q (w 0x27dc34c87df039a 0x240413e88fb121a 0x1b7c002800b018a 0x2040af400b813a) (w 0x27dc0e686471142 0x27436f88fb04f6 0x2c08140c58016 0x22dc3964103818a))) (q (q (w 0x1ec05b85df025e 0x1c743858699067a 0x12401586050672 0x29ec07b81f311e6) (w 0x314081862903a6 0x2e00b800b013a 0x9f433386df0905 0x1592015c73f11f6)) (q (w 0x18a437b889b0186 0x1cfc47d82c50ad2 0x63403485b90d32 0x2c0158003030a) (w 0x1b40eb81188057 0x177c059800b1252 0x12634c85690c52 0x1b439686fb113d))))) (q (q (q (q (w 0x5143028761079a 0x2c02482891252 0x1e4c4fb404984f6 0x1e74024807d12be) (w 0x9f447d827b0056 0x14039802b8dbe 0x24042c6404984f6 0x1fec29d40498092)) (q (w 0xac3d680170016 0x1cb45108a1c80d3 0x4c409a8289025a 0x1a6402480690ad2) (w 0xac1ff80170016 0x14c467402b84fa 0x1332024c0170e3a 0x1e8437e89dd0896))) (q (q (w 0x12ac5048759091e 0x7340e881ed0092 0x1d8400586f704f6 0x6cc47d802b13ee) (w 0x1241ad802a8093 0x45c314402b8366 0x12601580e3009e 0x124034c07d14f5)) (q (w 0xac03480470056 0x1262b486988057 0x21b439682b70e39 0x16e43a9804f0d32) (w 0x126015804900e2 0x1243a9880b0e39 0x199c01040498dee 0x1b600b880a80d3)))) (q (q (q (w 0xae00b802b0091 0x233a024c2550865 0x5c10f4071802e 0x2760e586b680f7) (w 0x172062c0170c3d 0x25202ec9370416 0x233c02e4103852e 0xa5c1c8865d0972)) (q (w 0x243a02ec017016a 0x26ec31440b5802e 0x42e1118020820b 0x820afc4cf09d1) (w 0x133c08441738f3a 0x62e26e80208213 0x105a0c6c4cf0455 0x5c4494191802e))) (q (q (w 0x6861b98020832b 0x10520d2c0170a4d 0x133c27d41b9802e 0x70e26784608377) (w 0x14fa0e5c017118d 0x133c1ff41cf802e 0x74e26782b283a3 0x194a0ebc3850041)) (q (w 0x5c46c41db899e 0x79e267831e83bb 0xff2101c017116d 0x5c412420b802e) (w 0x83e00b8398841b 0x2832109c4cf1255 0x5c4c24219899e 0xb600b802c843f)))))) (q (q (q (q (q (w 0x104a111c4cf1415 0x28b4010422b802e 0x1ce2678072846b 0x237a0efc01703bd) (w 0x133c2c84243802e 0x94e00b851a8493 0x23d2094c1290041 0x133c08d4255802e)) (q (w 0x6e00b801a8237 0x1faa12dc0170a51 0x133c3d6425d802e 0x4ae267812a84bf) (w 0x1f6a131c4cf1345 0x5c2a8426b802e 0x9d626d802084df 0x1992143c0170701))) (q (q (w 0x133c21a4293802e 0x862d780208537 0x27a0c0c0170301 0x5c11f409f899e) (w 0x8fe2678244802f 0xc1420587330591 0x91625086f30912 0x262214fc8110329)) (q (w 0x1cba115c22b0372 0x87c150c70f00a6 0x8ae408822a8567 0xbaa15bca650e59) (w 0x23ba15ec00305b2 0x2534279817b02fe 0x38c115417b8012 0x1bec2798a77025a)))) (q (q (q (w 0x24e415e813102f6 0x1bec115417b826a 0xaf40bd83d509e6 0x4d449c80e314ee) (w 0x5ee03e8131025a 0x61c103842b0a69 0x32a0bdc07d02f6 0x3fc46a815b040e)) (q (w 0x8ae44381b301fa 0xb141ad81c30041 0x221c4a68437089e 0xaf60d9822b11f6) (w 0x81c16287cd1155 0xaf437e80cb0876 0x5ec0d9822b11f6 0x33410f82128457))) (q (q (w 0x280c49a89cb0106 0x81c4f1827f01a2 0x4b40988135024e 0x58c40e42138456) (w 0x4b427980aa8587 0x6ac46d42c58456 0x81c4f1846514ae 0x259c02a8a828593)) (q (w 0xb141648377012a 0x541618235013e 0x8ac09a82130fc2 0x5610389d513c6) (w 0x27e34480530d35 0x84e25082630129 0x20c3ef84071399 0x84a11ac17b1232))))) (q (q (q (q (w 0x5411582350566 0x13e4066812d0262 0x1ed200ac4f3026a 0x1f541fc80e3080a) (w 0x29cc31e822b0b1e 0x5407e817b01fe 0x5ee2798752802b 0xc03b81b51169)) (q (w 0x6d612f809480ef 0x28a109c9590e1d 0x87c4fc40a3849e 0x12cc00e421f936e) (w 0x14c335422b8a82 0x1a9211ac67d003a 0x1c5a04ec291013a 0x129c34a42b392da))) (q (q (w 0x51401f42c58d26 0x1a9c4c581948593 0xb5e12986888597 0x276a171c3d90d21) (w 0x9416b42e587e6 0xbe42404025813e 0xbbe25481b485af 0x6e217fc4b50129)) (q (w 0x203c04a43059316 0xc460ca823e861b 0x17b4352888b0c1d 0xadc3024315810a) (w 0x5e215bc1b9111e 0x25218bc1630356 0x94c2e8431b8ad2 0xc8e19e8190863f)))) (q (q (q (w 0xcae34d88bd0d15 0x8fa19ac2a10acd 0xa5c04f423f8416 0xa5e27181ca813f) (w 0x1e140ca43378e5a 0x26dc0ca43418372 0x1c7c214871c8687 0x177a1a2c0b7108e)) (q (w 0xb9e2e685e105ce 0x12e437b82490395 0x926173832b068a 0x1802173c0ff03a1) (w 0x121a195c6b1137a 0x19a42d6434580fa 0x20441a0856686a3 0xd66428872c8683))) (q (q (w 0x125c2c782fd0c79 0x98c07180fd0faa 0x130c0cb89b285fb 0x65e49082db08b6) (w 0x48c058823705d5 0xb9c041896301fa 0x5440bf8196846f 0x13c4084823714e6)) (q (w 0x78c065415185ce 0x1e0c1a2845908aa 0x2140a880830366 0x1f6409680d482a3) (w 0x11dc4db823e81ab 0x48a0cbc08509e2 0x4b40cb412385fa 0x5441028135024e))))))) (q (q (q (q (q (w 0x1bec12e8334832f 0x4c40c38085026a 0x87a0f1c151025a 0x33c02b81350262) (w 0x5fc09180b103c6 0x7c40c381ef02fa 0x21406a8151032e 0x28dc41d893280af)) (q (w 0x278c3f0811f0716 0xd6c51c40d5840e 0x81c4f180d501a2 0x48e15e810881ab) (w 0xcd40fc88eb015d 0x4d409684ed0682 0x32c278802b024e 0x15c03e80d50246))) (q (q (w 0x60a015c151010a 0xac11a4057910e 0x9143d386ec81ab 0xb1c1608437096a) (w 0x1fcc366843b0872 0x48e0b6816702d6 0x2520a8c2530e25 0x21b43474197947e)) (q (w 0x48c0a881c083c7 0x153a0f1c1e309e2 0x5b44f181f500ba 0x740ce816b02ce) (w 0x12e400e405d8dda 0x87e17d82070dda 0x72c2fd813b0ba9 0x1bf438986ab01a6)))) (q (q (q (w 0x1cdc0f3868f010a 0x129c0cc84f9003a 0x10ec21b8123095a 0x59c32e81e30e7e) (w 0x760a8816d02d6 0x28540f185a70e7d 0x197400e81990fe6 0x760b6816b02ce)) (q (w 0x1cdc24586fd00b9 0x10ec21b89450a26 0x5b40b581670cba 0x17600e873905f6) (w 0x1ce44f1821f0129 0x1c4a00ec05d003a 0x197400e805380a6 0x760b5816702da))) (q (q (w 0x10dc12284b70a11 0x1fcc36682c70582 0x1760b6816702d6 0x48e0e084f102a2) (w 0x19341cf82310091 0x238c20783b5107e 0x1b243248a3f03ce 0x5b40b581670cba)) (q (w 0x1b4439c83490e7e 0x12600e8723067a 0x334530863b0e25 0x59c32e87f30092) (w 0x1c8c091816d02d6 0x65c0cc4049803a 0x5b40b581670092 0x223c3e840498d1e))))) (q (q (q (q (w 0x1c8c0248151019a 0x5b40b58167003a 0x1c4a024c1230e7e 0x13e453081c507d2) (w 0x10dc39c82450332 0x1c8c36682c70582 0x5ac0b3865d003a 0x27620a8c73f02da)) (q (w 0x59c0b5816d14c2 0x10e40a884c5067a 0x74391873f0876 0x17602e8048803b) (w 0x12402e84f90039 0x14c32e401d8246 0x740b5816702da 0x1262548094803b))) (q (q (w 0x1d82029c3a70e49 0x12a438a405d85e6 0x27c12441238e32 0x54600e848c813f) (w 0x24ca008c01d0021 0x740684167803a 0x5ae00e838881a3 0x1a0b6c01d0a31)) (q (w 0x744c84007803a 0x71600e8a56832f 0x15f20f1c01d0575 0x742f441e7803a) (w 0x7600e859c843f 0xa4453382070619 0xa4418642318d4e 0x1c9406787cc846f)))) (q (q (q (w 0x206c06284af1302 0x216a11fc2370e4e 0x1144e2804110c2 0x6840424245837e) (w 0x47c14188530152 0x7bc0b889650242 0x8f4396824503da 0x8fc0b381c51062)) (q (w 0x93c0c7812d0ba6 0x8dc34582910d8e 0x2a61188a670d4e 0x2dc08fc0cd0109) (w 0x9fc14881250496 0x257423281788243 0x5c4090864b126a 0x174c151868b03da))) (w 0x8c411b80a9025a 0x90ca670d4e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,810744151738220686),(5,9150517408498885935224),(6,586846450401634976841080094856),(8,98967590600851),(10,118210050777247),(11,702640714291093592),(13,2474701588973169598122730388185117),(14,1058472368820052110),(16,581890458266250536891381235826),(18,14563565622),(19,8892398124748231794858),(21,69823362131477731657113715),(22,37783212025555049519997010),(23,8892123369431062618246),(24,1085469777127088284),(25,166075409194569132504813759595213142310929),(28,936862535235526815),(30,70730646913613845308473515),(31,1013393482733314071),(33,14027415695),(34,96768768565387),(35,1294399),(36,67077793439806),(38,6494042137343000043549),(41,1053968771675185248),(42,72846414716917036459466843),(43,1058449279075877039),(46,1117015867252506713),(52,842266599142613106),(53,8670987641421523443881),(54,58829979639870),(55,4612122915424226746393),(56,68726859456574),(57,103915862507635),(59,1058472368014614667),(60,78619041062941),(61,309521886154502435021900972058),(66,1753174),(68,596758131813975853199575613615),(71,8634125667475641458857),(72,102265185026070),(73,136128400686889749762659555718424179056646),(74,8188182590),(75,72846525442438367859490988),(76,282270278373146871828672757766),(77,68725987041360),(78,1523775),(79,614085966932190204323269632047),(80,16174530623),(81,132502895697977),(82,6936818038314202529935),(84,72846414716916487375020128),(85,9150670556728565031064),(86,7600770212331275804806),(87,639039),(90,7718420539),(98,8188182587),(99,1053929179525505054),(100,1085470876437438617),(101,1080993118353318063),(102,1761394),(103,9187564044875917033643),(104,851283145722814632),(105,4612231017210325721117),(106,69823362131476081516896302),(107,67077390786622),(108,8892371099300633370793),(122,463901001410535438),(129,67077591719983),(130,9150296712870456139806),(131,10603716638),(132,15705333875),(133,102816485367922),(137,436866208030179342),(138,34086941048854),(139,34086941048846),(140,34086941016078),(141,579418203894988751729802330138),(142,127004197453847),(143,933974),(144,596757829360979857430078021728),(145,131956831281242),(148,74962403881174953736159346),(149,842266599142604915),(155,8855495607955443761286),(165,80273610948643),(168,71032730808078462130602154),(170,4464630029828476837910),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,14905419600110310195234),(175,134704402956403),(176,75264524651096822968082605),(180,136901748433066),(181,98967590625448),(182,74962293205220159091564751),(183,8892384605152250298575),(185,7158178972145177116786),(186,103366241181872),(188,1035924683063902376),(189,128657289838698),(192,67077390450735),(193,8670843516337842946223),(194,126455112851590),(195,1058448728581857422),(197,15235178610),(198,98968060182643),(200,6510280784),(202,6510313560),(203,6899893026069574566044),(204,1892466),(209,1085491219147604110),(210,563017031416119388),(211,8892267506061763010702),(212,117269494288334069109948482),(214,8671005639326553186472),(215,1085496717980688557),(218,7718420542),(219,1121493075983941800),(220,6510313552),(221,136354878636147),(222,1008910232930467870),(223,1053944578930204810),(224,2039922),(225,15436898419),(226,1121498023853416620),(227,13893132430),(229,544999332425162777),(231,53332488708184),(232,842269347921617011),(233,121510196109427),(235,9003029042994028437618),(237,648584874647511056),(238,63229301448766),(239,128656686170142),(241,72846451646454874437771458),(243,1085466478256726191),(245,6494042137350383067271),(251,1116979576859156510),(252,72543814002833145157320791),(257,53332421509149),(261,9150512887854747361367),(262,9150666037730405523548),(263,3579078225698660540441),(265,1117015858930720855),(268,12483256435),(270,132506252238926),(271,103916399616168),(273,837756400364838942),(274,1085463728873414798),(275,74962293200719305290121384),(276,74962256289213459618529310),(277,11677851755),(278,614085967227338109503159066649),(280,8892384608998594584672),(282,1425454),(283,8634085128478300831803),(284,71032730677460326759514268),(285,279249017500811281),(289,68726859456571),(291,463901001410535466),(296,132505043869801),(297,63229301317694),(298,53332153073689),(300,15503130678),(301,66526963794007),(302,83569393983568),(303,1007731),(305,15704481907),(307,15099936798),(308,549472143847866394),(309,123157785460832),(310,549471593488007194),(311,67077390426159),(313,1008859097048956957),(314,102816485294194),(321,517946396499173414),(323,67077793103919),(326,101166815223965),(328,516155),(329,1080990366084055102),(330,50031738740750),(331,4612231017210057252889),(332,30238650351638),(333,14362239077),(335,123155772088408),(336,15033172031),(345,131957099716698),(347,9150593952644885831760),(348,1121528813467541680),(350,8670992134574984913030),(351,1008923428546789520),(353,1085496165473321129),(354,131957099716662),(356,123698749366295),(357,1008908581582078010),(358,563016480385064989),(360,127005338452137),(361,12027736546106405347334),(363,914284056777547805),(366,1053956125546889354),(367,69521130771167260737863874),(368,62128917282895),(369,69517477788854081183932470),(370,4612231017210728374301),(372,8486466158039661658246),(373,8634008580482332352650),(374,1049465171377447046),(375,63229502742590),(378,69518990574998207399870495),(379,72846414752949682574852271),(383,67077122154558),(384,481935193410887691),(385,1085497266461343889),(386,8264979100320987217978),(387,1058459725174530187),(388,68725987016733),(389,40047740033817425005720157930313351337),(392,554661820739527908763946901559),(394,7896044219950267056183),(395,1035930730445004973),(396,117651435413530),(397,86869606776887),(398,131957100494959),(399,684610372661395480),(401,14026547288),(402,495439944778072134),(403,53332219969565),(404,495439394686681102),(405,72542412068296291466829906),(406,4178656755611262944001057986052230),(407,4464634536726706446361),(410,1080992568463442016),(411,614085963943651020750681727001),(415,86871888846983),(417,9150593984534414106716),(421,914293953456300074),(422,1040418383730794526),(423,1121528812326477993),(424,8264825971336050040848),(425,837755296758882326),(428,136354475212893),(433,78619242389526),(434,517946396499173398),(438,1425471),(439,12470404365078758055954),(444,74959156763271189135605788),(449,8892272009660182266008),(459,48384350765126),(462,47834259308566),(464,16710811702),(478,75263897250110987045404727),(484,132506722099345),(485,102816686661805),(487,124807925784691),(488,1085463728604979342),(490,132502896558222),(493,549489738181656650),(494,4501419935184130924573),(496,549489187821797402),(503,123314123386407213708361757),(506,117658348617751),(509,4243188036150737166358),(512,436879402505281550),(513,4766859013517517274544288597885006),(515,1035941726299480203),(516,15033688118),(524,914299450007707730),(526,770182610449481754),(528,194620672491619),(530,194621209395299),(531,1053969871657287846),(532,563016481593212990),(534,2040035),(536,4243021385370123362333),(548,2039931),(551,124806650757288),(555,128658296397871),(559,932332544376094855),(561,837756402578743323),(564,43433863667734),(567,837755296758882318),(568,1117020816129196200),(569,1117024664621220008),(571,1302582),(573,10469777501),(588,8486511163792654278743),(592,131957100691567),(593,130307833036972),(594,1080993118353195178),(617,68727060914238),(623,15705071739),(626,1085494515534741673),(639,8892380109248801398926),(640,544983388365709337),(641,544999333096521784),(642,123705661571096),(670,463901001343385614),(681,4501523521823851372599),(682,50031738740758),(684,14942159955973048975366),(685,15089733908562725388294),(686,4612203964823819771933),(687,544965794837291033),(688,1085463729074946190),(692,10603716663),(695,711649014735487006),(697,1035908187906162790),(699,1523835),(701,262473514573395310948597170186),(705,702641815480746012),(709,409875398806396959),(711,1053922586415644778),(713,9150233642134036430864),(717,15705358563),(720,8634112168221564289183),(722,47832447049754),(723,549505682576826430),(743,1058448728514699406),(755,414381198463688735),(790,83568923762711),(791,914299450343251994),(793,80273610948662),(795,837749804301860922),(797,68725987041368),(801,80273610948698),(802,128657893843040),(803,103915594293390),(805,9150593954294085918775),(806,563016481593065532),(808,222109000089699),(812,74962293200719307437859016),(813,74962293200719307437867208),(816,62128917250065),(822,128655343706179),(823,129207784521837),(824,4501415426636164587551),(829,128653464657950),(835,8855446079355061403737),(848,927843788423544859),(849,9150593984536695742522),(882,8486430078657456955414),(883,113256207982670),(885,752161617823416390),(888,1080977166776877137),(889,131956832059503),(893,1080987069696835665),(894,1062978719843836079),(895,544988887064920134),(896,72539792432471194164977686),(902,126453568815128),(904,9150296692528819617822),(925,8855148803294063091727),(929,1008905284121591904),(930,128658297176175),(931,4464630033127280664598),(945,508960089509019718),(947,134702725243050),(948,70729023428980979902242951),(949,131956831797359),(950,4058747620858488348719),(951,9150621011629736509529),(952,7600896307067823054870),(953,9150666047626010296409),(954,8264979067335235330075),(955,563010433071145022),(956,1035930175721955355),(957,8855473062466563088465),(958,8855148803293056737310),(960,119311374639250),(961,1058448728514674830),(963,1080949679992873053),(965,102258205515803),(967,15704998011),(969,96218677321870),(970,14351864145614343323654),(971,47832447049742),(972,252231819058208790),(973,123155570753564),(980,1085491220020134095),(981,963850593868234838),(983,8633760840166997958711),(984,130305752514731),(985,15436046438),(986,80273610948732),(987,1008886590141939808),(991,129207784136843),(994,7651115062),(995,355818457503318033),(996,1117015867252219958),(997,114363102060679),(998,932341891634380959),(1001,14315123807345938333762),(1006,102815746990234),(1007,932341340804694166),(1008,132503769120943),(1009,126457662529583),(1010,123157785567328),(1011,4501523518525920698394),(1014,1080992564033478686),(1015,1035941174596984862),(1017,1035926881885814886),(1019,927828394523099279),(1021,1117019165250486383),(1022,1761403),(1024,4058747614811778531342),(1025,1035951073422860384),(1026,1917051),(1027,8486340030308973068315),(1032,15033663581),(1033,1085495067438088337),(1034,62569069307998211073687698),(1036,1040445877024571527),(1037,136351858401432),(1039,644071375254183978),(1040,36573806464468972835561497),(1041,102265051635847),(1043,118761685803158),(1044,126449877377063),(1046,1085495068646301872),(1047,1892438),(1048,132503299317935),(1049,770182610516664346),(1050,932336942758183047),(1057,8053899350),(1058,936862535503962271),(1059,517963990832963606),(1060,131956831666206),(1061,132506722107567),(1063,463924642386993199),(1065,4464503913093844484121),(1067,8633913992243559088167),(1072,87421510336535),(1078,15100010551),(1081,702645112874147868),(1082,130307229155533),(1083,131953878589552),(1084,391847254522282009),(1088,32437673607190),(1089,436896997308817433),(1090,132505983885488),(1091,129205704024239),(1093,409875398537764893),(1094,32437673631766),(1096,74962293200719307437891782),(1102,3357699268669660700697),(1105,1080993118353334442),(1106,15704481846),(1109,8670987641421523443850),(1110,1116961434917298230),(1113,128656685785142),(1114,1035924132972314758),(1119,932341340804661275),(1121,544997684231815238),(1122,1058448728716075162),(1124,932341891634348167),(1126,53332287078425),(1129,563016480385097753),(1130,7158129430352400441490),(1131,96768768434215),(1133,1049465168827113642),(1134,113813011087375),(1136,562999986703556637),(1141,62128917250127),(1142,1040428282691272873),(1144,562999985160208413),(1145,1040445325121503367),(1147,123615100291544634567647238),(1149,102816485294234),(1152,103366643761299),(1155,101716369547318),(1156,409861653031788558),(1157,6309335972843526832202),(1161,4612231017210728341529),(1164,113812541137055),(1166,1035951066040360999),(1167,1085496166949920910),(1171,927828394320977935),(1178,1121528814071316649),(1182,7490224873471770607772),(1184,14361845782),(1185,711654513434615946),(1189,7158183480145401471146),(1190,106665178685613),(1191,3800470679781707800623),(1192,117653784223767),(1193,616566986015657720641381187614),(1197,932341341542989959),(1198,1085496168627437740),(1208,842269349196808334),(1209,7896134291942814933070),(1212,72846340763301508094984358),(1215,9150287705671201398812),(1216,1053965471932342368),(1217,279253415547322393),(1227,8892141388779454971934),(1229,10604208158),(1230,8633913992795529773222),(1231,96768768688143),(1235,86867928915998),(1236,102265185591326),(1241,1117024664621293736),(1243,1117015867252736089),(1244,1080949679992332315),(1246,436899197137412125),(1248,8634085150470546735193),(1250,96768768655499),(1251,4501523518525920698442),(1252,127004197142558),(1253,128104850071694),(1255,579425459516324627911827079302),(1258,842269899086880907),(1268,563016480385097815),(1269,86867861291024),(1280,16107135088),(1281,1085496168627544240),(1282,128649974784093),(1283,1053944577990287390),(1288,70727916309038398219673631),(1292,1116994970222583835),(1293,9150422813660022513722),(1295,1116976278793887833),(1298,72846488427326089177825432),(1299,963853891463290969),(1304,103915124400218),(1308,132506856513705),(1313,37783433386475137605541914),(1315,7896044216647773003834),(1316,7895909108658951888924),(1317,684600475714789463),(1319,128658296504431),(1320,126457662636143),(1321,1053968767111782428),(1322,128658296397914),(1325,1080990366889271354),(1326,1080990369439408224),(1327,770182610516664370),(1329,9150666047630171045977),(1331,1053965470590263392),(1332,1008859097048801307),(1333,86871888060443),(1335,1117024664419237999),(1340,837749804301860987),(1342,1035941176476033082),(1343,1053968767246000158),(1344,7158178969948368552070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49649a80cf0309 0x5c4092864b0495 0x1144e2804110c2 0xa4409081bf0006) (w 0x299c35382370d16 0x260406240038462 0xa8c00181c90f9a 0x299c11882370152)) (q (w 0x191404a40038d4e 0x1ca42538321015e 0x15438740418e4e 0x104001c003008b) (w 0xc19a40418e5e 0xc6c001c0410e5e 0x1ca425386450d16 0x204403d80948083))) (q (q (w 0x1c9203dc0e50e1e 0xd8c2b040a981ae 0x174c05980a9019e 0x15a439381c504c2) (w 0x81c001861b0d16 0x10c42fc40a98c8a 0x1a9c3a1828b0382 0x9fc501821f02c2)) (q (w 0x1a2c49a80a90fc2 0x2a610380030c36 0x280c1138045011d 0x23e05482070e5e) (w 0x280c04781c911b5 0x17e2047c7e1040e 0xa3432386a700f2 0x1f84001861b0796)))) (q (q (q (w 0x394419804c80f3 0x1d0c353828b0bf2 0x186c3228a39043e 0x1f8413f82070006) (w 0xa62026c079011e 0x3242e980b314d2 0x11439740798e86 0x186c03c868a808b)) (q (w 0x81c161829d0006 0x1e602286a7009a 0x4e42fc828100f5 0x11435380791036) (w 0x15a4393872f0c8a 0x2a4001861b0d16 0xb0c1134045809a 0x1c9c0228040809b))) (q (q (w 0x37404980de8083 0x41c04a40458626 0x16fc12a861680f3 0x2502047c77d00f7) (w 0x2a635e80938186 0x11fc0ce899f0651 0xab415482a70cda 0x1b12067c4b108ea)) (q (w 0x13c409786dd075a 0x30c05b86110b92 0x13e435e8941072e 0x184206bc2ab054e) (w 0x97c2a940dd8152 0x19c2083c2ab055a 0x1bfa090c2ab0552 0x17220b0c2ab054e))))) (q (q (q (q (w 0x584362812f0a02 0x58615381c10dba 0x1842090c5230241 0x33435e81610126) (w 0xf8445f86108127 0x41c04941218242 0x1bf4013884a82c3 0x6cc06b80930386)) (q (w 0x1a720b0c1610d3a 0x12d41924107820e 0x1bf426080890d72 0x70c36782a9054e) (w 0xaa40904089867a 0x22408341218556 0x22606b809302c2 0xa9c044884f0cc5))) (q (q (w 0x22606b86cf055a 0x17ba049c76d0cc5 0x1af437085c900de 0x5409681270d8a) (w 0x1b82037c56910da 0x1b3c03782ff0a26 0x33c04486d301ae 0x1be04486d3040e)) (q (w 0x12bc04a80891009 0x35c36780890da6 0x12bc049806f015e 0x35c36780890da6) (w 0x1b72037c2ad054e 0x12b408140899186 0x198c12f806f0dae 0x230a067c1c10127)))) (q (q (q (w 0x1bc36b82ad054e 0x40c0cc86ce8207 0x24e04980cf0dba 0x5c4071895b0041) (w 0xaa4153844707c2 0x6cc15582ad054a 0xe740588120819f 0x40e15582a70a46)) (q (w 0x33c369890b0b41 0x1a7420382ad0552 0x33435e86c10206 0x1bc36b86cf0952) (w 0x1bac3c140cf8126 0x1a74067851f0da6 0xab415386c10206 0x1bc36b86cf0952))) (q (q (w 0x24c04180cd0d7a 0x2262248088819f 0x33e06680cf01b9 0x2bc03782ef0dad) (w 0x33e36780cf0642 0x2a605481330c21 0x1b5c36784a90189 0xa9c34e808900de)) (q (w 0x1bc36b86cf055a 0x1b5c02486ce8113 0x542b487fd00de 0x168a024c0890126) (w 0xc9436283470152 0x12a415482a70ec6 0x1ae403786d70d9e 0x1a0406b8049019e)))))) (q (q (q (q (q (w 0x174c4c1861a8093 0x25c447d800680df 0x6b2044c1b30b9e 0x1e5c341409382c6) (w 0x75414940a98c26 0x35e061882e819f 0x7ac196817304f9 0x221c0d98131043e)) (q (w 0x2bc19089d500ae 0x5440af850e81bb 0x221c0d982bf085a 0x24d4235834f01ba) (w 0x4c410380af0642 0x594050809d026a 0x75406a81ba8207 0xa083c163002a))) (q (q (w 0x40c08380dd0416 0x4c410380af0642 0x540428127026a 0xb0a001c0a1013a) (w 0x81c001829d00ae 0xac0cc4003813a 0x15c00a881b009a 0x7140d581688057)) (q (w 0xc10f87e10056 0x284103812d013a 0x138c197400386da 0x11c00a836c8057) (w 0x974150404d813a 0x4c409681350df6 0xc840268047010a 0xaf2001c003015e)))) (q (q (q (w 0x11e065801d00fa 0xbfa026c00300d9 0xc04a40578006 0x1c204ec74500db) (w 0x126438140718006 0x1d3417a86208143 0x13c0718088815f 0x242206ec7970b4a)) (q (w 0x12dc03641038006 0x486250806c820f 0x1bca099c25706c9 0x1dcc0ca415189f2) (w 0x1ca43c387290382 0x57e0968135024e 0x7e20b0c7870329 0x4d409687070d0e))) (q (q (w 0x5460a8816382be 0x22d20b3c4f90ed5 0x14e404184f9083a 0x59c38c860101d2) (w 0x57c002821b024e 0x3a60a8869502c6 0x5460b1801502cd 0x3a60a880e90d61)) (q (w 0x2520a8c0031041 0x25600180e91402 0x18940a089b90229 0x18941648003012a) (w 0x45204ac695012a 0xc0f040e98006 0x4660018118822b 0x92a08bc003022d))))) (q (q (q (q (w 0xc126415f8006 0x59e001887882c7 0x10a20b4c0030eed 0xc3e341738006) (w 0x63e0248558830b 0x1f4a0d0c0490ab5 0x1243ca41ad8092 0x60248000837f)) (q (w 0x23da0e4c0031139 0xc26941d58092 0x77600181dc83c3 0xfba0f5c00310a5) (w 0x12404c41f98092 0x82e001820e8133 0xd4a107c0030b4d 0xc12942318006))) (q (q (w 0x8ee001823a846f 0x11ba00dc0490035 0xc143423d8006 0x9160018378847f) (w 0x6a20c0c0030301 0xc0da41a98092 0x926001831e836b 0x1ba022c0490089)) (q (w 0xc06740498006 0x1be3b981608007 0x118a00dc5230035 0x12bc03640cf821e) (w 0x936254806c8497 0x222129c7691339 0x9943b8425d8806 0xa1e1c9831084ff)))) (q (q (q (w 0xb12146c45700d9 0x1b2148c7ed0186 0x1e3c036429384c6 0xa7616180308533) (w 0x1d6a150c44900d9 0x6fc0d642a391d6 0xa9625c806c835b 0x1b2153c04f022d)) (q (w 0x3c402242a98fde 0x10040ca81910032 0xee405980df01d2 0x12c410e86d88033) (w 0x30c3a34045894e 0x13c40cc87ab0dbe 0x18cc0ab87b709f2 0x4ec2c140df8c86))) (q (q (w 0xda414b85cb11c2 0x13e427887ab0dbe 0x37c32187b502ae 0x1b5206fc1990c66) (w 0xac401681a50cde 0x4bc2e5402d8a2a 0x1eac27886df052e 0x3c631987b509f2)) (q (w 0x3c43db83e90059 0x1eac36f836909c6 0x190c0ad84f909e2 0x66406f86130f6a) (w 0x137c036402d82ae 0x3c6288806c81bf 0x15cc11a84b70369 0x12dc06f412f805a))))))) (q (q (q (q (q (q (w 0xb42b98157046a 0x2f41b5839c81bf 0x184032818f0c86 0xb3c4a786510296) (w 0x37c23a80cd0f56 0x15cc11a812f0c66 0x8d4319853d005a 0x1860ce802d0ae6)) (q (w 0x18cc0ce881f038d 0x1aec11a802d0ae6 0x1eaa030c15700c2 0x71c02780a9019a) (w 0x1840ab86bb1232 0x221c125858e80cb 0x144432182950d3e 0x19448c856f0f6a))) (q (q (w 0x55c35d802d0ae6 0xabc35d88dd00c2 0x163a032c1570562 0x18da054c887009a) (w 0x221c26f40bd818a 0x12d405e40df94f2 0x37c016857300ca 0x194054806102ae)) (q (w 0xb603081570c86 0x157a030c4b51001 0xedc0d640658436 0x6e4187803706ce) (w 0x45c2f389bd032a 0xcbc2e3403787d6 0x1b2054c6b51436 0x5cc35b40bd9352)))) (q (q (q (w 0x13e439240df8d6a 0x914300412f8952 0x90c30c414b8c0e 0x5ce0b8816282af) (w 0x8d206fc0c501bd 0x15411a41a58412 0x1d5402a8716835b 0x1542ae86ae80ab)) (q (w 0x188c349840d0eaa 0x8d409c85ff025a 0xa4c27c84570942 0x4e45084055819a) (w 0x188c34980550e0a 0x58a02ac717025a 0x71e08c804f10ae 0x652104c80500d9))) (q (q (w 0xee40bd421d940a 0x87402a89c10bb2 0x2cc08c4055881a 0x8764a6823482f7) (w 0x8d20d5c1ab0469 0x173c11a424392e2 0xa561fa8364848b 0x8d202dc05b12e5)) (q (w 0xb8c34440dd81ba 0xd9435242ab8d0a 0x183a156c3fb0d12 0x19fc31a86a90032) (w 0xaf612b80908577 0x140415fc44103d5 0xaec2aa89c90c42 0x2460428091057a))))) (q (q (q (q (w 0x59a044c0890469 0x504306867f14d6 0xaee1fd86a482cf 0xaf638780710e5d) (w 0x1b92160c3090bd5 0x24a155c2ab016e 0x18ec38a409383f6 0xc040df41fb8e4a)) (q (w 0x1dd438741a98352 0xeb42538752837f 0x200c03642c394c6 0x88e111806c858f) (w 0x4c158802d0921 0xb652d806c8027 0x4520fec1fd062d 0x17aa08ac14f029a))) (q (q (w 0x12a4348414d8282 0x934312414f8d2a 0x6c2f542cf8c42 0x1a34318868b0cfe) (w 0x21407480c312a2 0xc5433f42e3819e 0xbbe0a7806c85cf 0xbce3ad84a70ea9)) (q (w 0x78634981e10d29 0xb86170825b0ded 0x161a02bc51700ad 0x1a2217ac4250342) (w 0x18c433f85eb0036 0xbee345801b8d1a 0x176217ec1b50331 0x30c08f42ff8276)))) (q (q (q (w 0x1a8a186c0e90603 0xeb4417431189f2 0x9be13782348627 0x1d620fcc3b703f1) (w 0xe72170c25b05c2 0x1d62169c3ab05a6 0x77218ac753094e 0x1a9a0eec693058a)) (q (w 0x12841494317816a 0xc7e091806c8637 0x68a192c0cd12a1 0x68e1aa891f0cb2) (w 0x1ada194c4b50be5 0x18ec378409b8136 0x10411a43358322 0x179409c85c08083))) (q (q (w 0xd1602a8a668683 0x1d4a00dc1390035 0x5cc0f843478f5e 0x4e42f54173809e) (w 0xda442389bd07ea 0x43c33f87c90d12 0xab21a4c085081a 0xeb409c85d104ae)) (q (w 0x220450c80cf01e6 0xab604283490186 0x30c15683110575 0xab620680850692) (w 0x1c742e889130e3d 0xab627c82ac8577 0x66200cc2570031 0x4e406742ad855a)))))) (q (q (q (q (q (w 0x59c0a285c48623 0x59e34584f9010a 0x17dc09d81330ba1 0x1c7438780c3111a) (w 0xab40b3882f0b16 0x4ec1184133821e 0x171c14b86b68277 0x13e404280c30276)) (q (w 0x59c09986b50d4e 0x4ce0cc810f055a 0x4ca09dc141019d 0x14841a2413389e2) (w 0x15602a872682cf 0x482125c24b0d21 0xdba0b3c1670266 0xa5e26c84d506fe))) (q (q (w 0xab609980f3063d 0x2fc09c80370bf9 0x193c3988a5d0172 0x29bc03284a90bae) (w 0xde074814f09e6 0x4e424882d70c01 0x48c10d826d033a 0x29bc03285db0386)) (q (w 0x297401b814f09e6 0xab40a783190246 0xc34099806d02ce 0x4cc156806d029e) (w 0x16ac1098660806f 0x33c066813d010a 0x148c224851d10ee 0x1a22032c1bf006e)))) (q (q (q (w 0x14742918065061a 0x54c17a4037806e 0x201c09c85d680cb 0x7542bf8297083e) (w 0x30c05f80b30682 0x39410d8133021e 0x58a0a7c0eb01e6 0x81c0a781c711ae)) (q (w 0xdc02a814f8436 0x6440fc81b882a7 0xcf40d0874b14a6 0x69c02884f30272) (w 0x1cc432785b10bae 0x13c06284af0e8a 0x2fc0598085022e 0x54c44080c30172))) (q (q (w 0x4cc01b820700aa 0x14602a81330496 0x2e6028830104fd 0xf20a9c3110c59) (w 0x93c3f08647019a 0x7bc0f8817102be 0x81c05c8119009e 0x14407981530266)) (q (w 0xf6028830d006e 0x3341fa813905c5 0xf43c580e9021e 0xd5c0d3403d80a2) (w 0x45c02780c50e8a 0x92c0998207029e 0x49430240518266 0x50c323887304a6))))) (q (q (q (q (w 0x57c12787e1027a 0x13c1e8822502e2 0x69a05cc2070232 0x2e203ac35700ea) (w 0xc3407280f302a6 0x2e409e82fa8173 0x15401b803d00a2 0x46201ec05504de)) (q (w 0xc8c1a7405182e6 0x1f840428a31075e 0x174415d81c509e6 0x24c10380cf0272) (w 0xf401b80f30266 0x174415f88828173 0x33c3bc871d0272 0x2e40e080cd010a))) (q (q (w 0x2e609980f300da 0x45c027841d03dd 0x2e401b82070436 0x1e2c05cc0b9061a) (w 0x54e1c983a0829f 0x28e32680a30a05 0xc4140883302f1 0x171409c89070bd6)) (q (w 0xfa445680a3119a 0x1a6409982070d36 0x24c01b868902a6 0x4cc0a780b9007a) (w 0xbc00f88c88147 0x9040c280e10d0a 0x4e41038031051e 0x241c0a1859f0fc2)))) (q (q (q (w 0x3a408780b107ea 0x24c01b80250146 0x53c09980b9007a 0x4e419385ea803f) (w 0x1f24074810f07ea 0x53c00f81c1019a 0x12dc3bc401f8172 0x652051c235005f)) (q (w 0x135c1b7837b06fa 0x67c0c4815d0466 0x5dc29e80f50506 0x15fc14b842f0842) (w 0x4540ea818f0b0e 0x3cc10d80bf0222 0x58a05cc0eb01de 0x2e205fc2351052))) (q (q (w 0x3cc05180bf0186 0x2e610d823508ea 0x12dc2eb8139015d 0x2cc10d810f018a) (w 0x3a4099801f046a 0x4cc00f803d0172 0x16ac1288444815f 0x1943bc86a11052)) (q (w 0x43c08c806300b2 0xbc23484750266 0x8d407980ef01d6 0x7c05783010266) (w 0xc040748037007a 0x12dc05a402f815e 0x1e2a01ec2350d22 0xf40664065805e)))))))) (q (q (q (q (q (q (q (w 0x7e099801f005e 0x7c074801b07e9 0x6e087802f00ca 0x4e42e980b300a1) (w 0x1b200fc68b040e 0x3942fc801f0146 0x6c345821b0266 0xa043cd401f806e)) (q (w 0x7c39782690092 0x6c345810f0436 0xbe00d81be803f 0xbc00d830d0d15) (w 0x26200dc577003e 0x18c0b1815f045e 0xb200fc03502ee 0x8f2016c01b0266))) (q (q (w 0x19fc05985c70272 0xcf4182402f8036 0x4e4017804f034e 0x1a9c33f80b30b8e) (w 0x12dc11a8a7d040e 0xb409986ad00da 0x26c352402f8036 0x46402781a7067a)) (q (w 0x29f411a8207005e 0x4cc356806d096e 0xb6016801b0d4e 0xb9c10581390b8d) (w 0x97c35280cd010a 0x6c01686a7021e 0x3a400f81188037 0xb6164801a803f)))) (q (q (q (w 0x504118402f8cfe 0xbe00d802f006b 0xb6099802d05dd 0x3a401bc13b0035) (w 0x4fc067402d805a 0xd201ec0e904fe 0xb428e8523064a 0x236a016c01b005e)) (q (w 0x81c140882d1066 0x1b425b82350d36 0xdc0a086910bd6 0x5140178133007e) (w 0x8d2016c01b005a 0xb407440358fc2 0xb2401e402d806e 0x6e017802d0036))) (q (q (w 0x1a4434280570d35 0xb4099802f0036 0x2400780128037 0x15dc00d4009856a) (w 0x4e2788628801f 0x88a00dc25b0c51 0xcd4151402d801e 0xb843738359075a)) (q (w 0xde50d82ca805f 0x178c09c813d011d 0x13e40428369137a 0x12a4310800f0c1e) (w 0x186c3128619005a 0x5c0b0402d801e 0xde05a8036807b 0x13cc04283af0491))))) (q (q (q (q (w 0x4c4096803d006e 0x1dbc00b4037824e 0x26dc00b404989f2 0x4c409684a90092) (w 0x4b40378037024e 0x1dec12a4017824e 0x12a419540498bae 0x48c04283690092)) (q (w 0xdc00b84f109e6 0x5e0938131025a 0xa1a01bc4f90edd 0x1742024c085136e) (w 0x29241d78a2711e2 0x5e00b802c80a3 0x297409784f10459 0x4b42e98729062e))) (q (q (w 0x8d200bc02d002e 0x80c30c402d908a 0x4b409c877d0bc6 0x8a202bc00f0286) (w 0x26dc01e40659392 0x1940988127019a 0x70400b800f00ae 0x1f94107403d802e)) (q (w 0x66439487250e5a 0x5e00b803d0382 0xcba01ec00f0179 0x16fc31481f7020a) (w 0xcf4279807a80af 0x7143f0828b12a6 0x5c103813900ae 0x188425b82350126)))) (q (q (q (w 0x186202bc00f007a 0x19631585e301a6 0x9840188a5f02f1 0x52414080650c52) (w 0x183c10d80570bc6 0x81c03a862b0a72 0x12dc00b87ef046a 0xc6007803d0c42)) (q (w 0x16fc1fa80910c31 0x178a02bc00f0272 0x2143148057059a 0xf401880cd0382) (w 0x73a018c00f0c56 0x18644d38085075e 0xc409c85bf09f2 0x23c430c403d801e))) (q (q (w 0x272410d803d0bc6 0x3c307862b0062 0xf610c80de8063 0xf406689b7053d) (w 0xf60188127025a 0x8d41038a5f0f99 0x25fc10d84b70502 0x5c50d876f143e)) (q (w 0x15e29c8127025a 0x1adc35a84e30151 0x1be23d819480cb 0xc4093803d00ae) (w 0xb9419485fc80af 0x19402b8a510ff6 0xf40188127025a 0x3340968342807b)))))) (q (q (q (q (q (w 0x49c4088031007a 0x20c1ea403d8062 0x4b42798a4680af 0x13cc028808480cb) (w 0x49c09680650436 0x49c037803d0062 0xf601e81c10062 0x49c096803700dd)) (q (w 0x6640968049087e 0xc4093803d08f6 0x1b2018c03d09e2 0xf60078a0714fe) (w 0x81c3e640498062 0xa7448f847080a3 0x19610380830156 0x20d2037c0310531))) (q (q (w 0x14403281251046 0x1bc115820700ae 0x5c024812d024e 0xa62024c03100aa) (w 0xc601880490e8a 0x26da024c1eb0109 0xc242f14037806e 0x16fc469861880a3)) (q (w 0x18a418980510272 0x13c400780310c56 0xdc14f40518062 0x49c0968031087e) (w 0xc601884f100a2 0x17e435380d30e1d 0x33402440518e5e 0x8d402b817100a2)))) (q (q (q (w 0x174c396826b096e 0xa0409683bd0e4a 0x49c2fc86a70e5e 0x1f94163800f0c36) (w 0x66410d82728093 0x1a9c09385f90092 0x3c00b80310c36 0xc61028234802f)) (q (w 0xa0403c84b70065 0x27ac2f18a6b07da 0x103419086190282 0x18843078475002e) (w 0xaa400789a90c56 0x5c09a800f1352 0xcc09a803c8067 0x1ec416f4033802e))) (q (q (w 0x13cc51282b9036e 0x12dc11a8207069e 0x1884307835502ae 0x3c0a081450c56) (w 0xf43f78156807b 0x4d4007860f0c56 0x95c14a860e807b 0x13e400786290b7e)) (q (w 0xcc00b89c9028a 0x6cc11a4049801e 0x15e040823480a3 0x8d2032c17f0469) (w 0x7b411a406f80fa 0x1ee0f8823480f3 0x8d203ec2070469 0x6c411a408183e6))))) (q (q (q (q (w 0x2460ff8234811f 0x8d204cc1e90469 0x79411a40838106 0x28e0be82348137) (w 0x8d2054c2010469 0x13fc11a40ab8f26 0x2d645a8234815f 0x8d205cc2eb0469)) (q (w 0x246411a40bd83a2 0x3164768234817f 0x8d2067c94b0469 0x265c11a40d392f2) (w 0x38646a823481bf 0x8d2072c8ab0469 0x1f7c11a40eb8f06 0xe601c823481df))) (q (q (w 0x8d2079c9cb0469 0x20c411a40d181a2 0x41646d823481eb 0x8d2003c0070469) (w 0x231411a410f8472 0x4560e282348223 0x8d2064c0c90469 0x1bf411a4123865a)) (q (w 0x4be0c18234824b 0x8d2099c1790469 0x139411a413b85ee 0x54e4798234829f) (w 0x8d20abc1870469 0x205411a406b80d6 0x5860f3823482bb 0x8d20b1c25d0469)))) (q (q (q (w 0x87c11a40d981b2 0x5c62d0823482cf 0x8d2010c0210469 0x32c11a4173880e) (w 0x7600e82348197 0x8d2013c0270469 0x2a0411a400b8016 0x5e60fe823482ef)) (q (w 0x8d20bec3070469 0x5411a407780ee 0x11e0238234802b 0x8d20bfc2d10469) (w 0x1d411a40938126 0x3c204860c80eb 0xbf40194017802e 0x60e03e80788067))) (q (q (w 0x12201ec4f10079 0x1894254862109e2 0x5c09a8033001e 0x5c09a8048830b) (w 0xf600b8185007a 0x114024c0090da9 0x99c00b8033007a 0x212007c017001e)) (q (w 0x124200bc0cd04b6 0x69403a40338832 0x11602286d4807b 0xb7203ac1e10d35) (w 0x41c3484185939e 0x6260838620830f 0x3a0c7c7e30369 0x884007419f84ca))))))) (q (q (q (q (q (q (w 0x42e085800e8343 0x3a0d2c285001d 0x3fc007405180a2 0x3ee07d800e81ff) (w 0x3a07bc0f7001d 0xa2400740fd81fa 0x3e607c800e834f 0x3a0d8c277001d)) (q (w 0x9e400741b384f6 0x6fe13e800e836f 0x3a0d5c1ab001d 0x9c4007408f811e) (w 0x71e3b3800e838b 0x3a034c069001d 0x2f400741d19202 0x33e067800e817b))) (q (q (w 0x3a069c0d3001d 0x3ac00740e581ca 0x756121800e81d7 0x3a0f0c93d001d) (w 0x6f400740d181a2 0x65e0cb800e837b 0x3a087c10f001d 0x1f7400741118222)) (q (w 0x48e091800e83cb 0x3a092c125001d 0x4ec007412f825e 0x79e122800e8277) (w 0x3a0f4c21d001d 0x4ac007415782ae 0x6be0d7800e8257 0x3a035c06b001d)))) (q (q (q (w 0x58c00740a5814a 0x7b613a800e82c7 0x3a0b3c167001d 0x8400741ad835a) (w 0x5ce0b9800e8043 0x3a065c0cb001d 0x23ec007401d803a 0x2e005800e83df)) (q (w 0x3a0bbc177001d 0x54007417982f2 0x35606a800e802b 0x3a044c089001d) (w 0x3740074047808e 0x7e0cf801e801f 0x754003c0ab000d 0x1c15380de8157))) (q (q (w 0x70c065812081bb 0x4820cfc25f01bf 0x7c602881d5900a 0x6fc0ac80570155) (w 0x7c4034c06903de 0x1bea055c19f02e6 0x11ec10681b90286 0xaf40f880ab03ca)) (q (w 0xc6a055c0ab0de6 0x70c065415980a2 0x4bc08b81bc83cb 0x1294227804f0122) (w 0x38c0f68093000e 0x48406f81f10156 0x74153899a800f 0x2ac00380e3100a))))) (q (q (q (q (w 0x2ae3df80e4800f 0x7206fc00f023d 0x1ff418c411f854e 0x7ce03688a50cf6) (w 0x3920fcc2370c31 0x70205ec0ab017a 0x702003c007033e 0x10c26540e583ca)) (q (w 0x1244013807d003a 0x1440e180438916 0x13c4a88112833f 0x1a4071801d019a) (w 0x37a089c05102e6 0x5a06fc007033e 0x44c06f869b07d2 0x1440058007033e))) (q (q (w 0x1f40de812e8017 0xca005c0070016 0x1a2434d836907d2 0x10b427980850382) (w 0xda4019401780a2 0x3c30c89a70c56 0x10b42798085002e 0x2e028800b0382)) (q (w 0x1a4007c0e3023d 0x186c0288173033e 0x2f2005c0070016 0x48c08840178386) (w 0x8c035808d0316 0x7408281330996 0x5c028807d0306 0x2572005c0070016)))) (q (q (q (w 0x293a011c179020a 0x1c0368a55035a 0xd2003c00b100a 0x1f449a811501a2) (w 0x1c00a81ba8017 0x8403780888067 0x20c00e402180ee 0x1bc00e4035800e)) (q (w 0x3f401a80ab02b6 0xcc00380770042 0x174317802c8067 0xadc0ca833d0426) (w 0x38c0428811002a 0x61401480ef01ee 0x5cc05c80150106 0xcc02080070066))) (q (q (w 0xcc4028033013a 0x2e401481848067 0x20c0b980ef0112 0x5c0104035802a) (w 0xebc1554021806a 0x843a282a080df 0x860038033006a 0x70c24584c1008d)) (q (w 0x70401ac15700a2 0x20c19081630072 0x1c5c1a5802c808f 0x6e411b833d0e2a) (w 0x294a016c171033a 0xb452a8a4f1486 0x20440e08015010a 0x3dc0718033008e)))))) (q (q (q (q (q (w 0x1124003802101fe 0x5c0e040218066 0x8404e80210066 0xe2010c0330892) (w 0x8dc0298163006a 0x20c19080210e1e 0xcc0e0800702e6 0x5c0268726800f)) (q (w 0x1c0e086e90e1e 0x20b2003c0330042 0x32c0b08021820a 0x14400b811103de) (w 0x1c18d802d8386 0x97c12687148067 0x128c0b78874806b 0x26c06984c905da))) (q (q (w 0x68c44880570132 0x1c016803306aa 0x64c03d40398356 0x1c62023c95d044e) (w 0x5d40c64035806a 0xe404e405380e6 0xe6003802d04be 0xcc011c07d0045)) (q (w 0xb6003802d0072 0x532019c30b1059 0x45c3cb895101ce 0x18201cc0850232) (w 0xe43108615018e 0x89c0238033009e 0x272019c085000e 0x2014019809b0346)))) (q (q (q (w 0x1440d581f1019a 0x32a023c02d000e 0xb402381bf0316 0x1a60b9806880c3) (w 0x4ea030c06103a9 0x4cc0c5810500d6 0x6fc034806102c2 0xb6016804703de)) (q (w 0xce2023c26305dd 0x196a030c05705b2 0xb543d4809b110a 0x6ec448816f0346) (w 0x144003815906aa 0x1ae13182ce80d3 0x14413180690139 0xcc44a183a280d3))) (q (q (w 0x5b405a81d3021a 0x9c0dd806103c6 0x124409281e506aa 0x9e0b981c3000e) (w 0xb401380230635 0x5c04e402780d2 0xb200bc25f004e 0x82007c849001e)) (q (w 0x1c028800f00fa 0xca013c1d5001f 0x9c06681a30136 0x3c00b80070356) (w 0x29c3c087a88067 0x42c0e3812903ae 0x5e401080cd01ba 0x3c2cd8033004e))))) (q (q (q (q (w 0x5c01680e3000e 0x2443fb80e0801f 0x24c0f6844f028e 0x2ac0288007003a) (w 0x5e0078017005a 0x3c00b874503e5 0x392007c02d01c6 0x70c00780510086)) (q (w 0x39c12685fc802f 0x11c16480e91372 0x504005803500d6 0x98c00780070356) (w 0x2c01181208017 0x3c0e0801704c6 0x2c09a80068017 0x2e027807a800f))) (q (q (w 0x2a007c5930b51 0x5ac3cb80a30122 0x6ac0d281bd00ea 0x5e08882088017) (w 0x13e4042800b036d 0x52a005c0070222 0xbcc470815505fe 0xa4415984a706d2)) (q (w 0x21400b83150fda 0x254088800709f2 0x3cc239400b8016 0x15c19c845b05e2) (w 0x2c0bb806505b6 0x66408880070212 0xc74104400b800e 0x2e0df81110016)))) (q (q (q (w 0x20640b289b3084d 0x63403282db00ae 0x5e028800702ee 0x1c0200ec0510525) (w 0x10402a82c3094e 0x129c1a387988043 0x5c0108095028a 0x7416287ed0522)) (q (w 0x2c10b84f9010a 0x10200bc051000e 0x50402d401d805e 0xc4007801d0072) (w 0x13e4042805303be 0x5c003800b042e 0x50c08e400f80a2 0x1ec02780870232))) (q (q (w 0x5ac0ef80a30122 0x5c00780050342 0x2c04781ab00a2 0x160038199000e) (w 0x7bc09581e90021 0x14005c00702fe 0x6da002c0070332 0x28e40b5816701ea)) (q (w 0x1440d58005000e 0x116c0578338800b 0x3e03282db00ae 0x2a00bc44d0671) (w 0x160038199000a 0x772005c7ed03f1 0x13e4042800b0b4a 0x2e00280e3000e))))))))) (q (q (q (q (q (q (w 0x8dc4a8401d80a2 0x113404b402181d2 0xe0c09d84c90292 0x3e4003807d0192) (w 0x364007816b02ee 0x7140d58007007a 0x740288109000a 0x842d288b2801f)) (q (w 0x3c27c80e3010a 0x46c0028051000e 0x38c00384f9010a 0x3c0288005100a) (w 0x4da007c0070332 0xcea00ec0f901f6 0x2940f0815d079e 0x8608781b103a2))) (q (q (w 0x4040bf81a50021 0x114c03c817d039a 0x7401088a308aa 0x3c002800702a6) (w 0x2a405681e68023 0x11540754021818a 0x6942274023814a 0x4401080ab03d2)) (q (w 0x8c0038005001e 0x2ac0078007003a 0x1c42008c0050022 0x69c0d88217022e) (w 0x20402784f9010a 0x1c0088065067e 0x2c007800501c6 0x53c0b380ce800b)))) (q (q (q (w 0x1f4003800f000a 0x160038199000a 0x12005c36907b9 0x352002c00709e2) (w 0x1400a800703d2 0xa002c0070332 0x12003c00504be 0x66c00640038006)) (q (w 0x204c1ab8303032e 0x16437785b1027a 0x844002804f00ce 0x40c2fe400d8fe6) (w 0x175a007c7150272 0x12dc006800f02f6 0x70c0d7800500da 0x6240038005030e))) (q (q (w 0x97c002828d000a 0x16c411d8004800f 0x1c9400c85d6801b 0x39c2fe81410272) (w 0x193c3a58715001a 0x1e5c421400d8e62 0x16c402c800d09fa 0x7d410a82470c42)) (q (w 0x6dc0ce81a100a6 0x1c00281a50366 0x97c00281870006 0x2cc38685b08007) (w 0x188400280e90476 0x41c001869101c6 0x462001c25f000a 0x13c4001400781ae))))) (q (q (q (q (w 0x3e27c8002801b 0x1b2008c23f0d29 0x1c0014015869a 0xc00a862a8033) (w 0x1400c86150972 0x19c07886f8802b 0x173200ec015000a 0x13e404281eb0286)) (q (w 0x3437b801d03b2 0x54493800300ce 0xd34152400d800a 0x14006862b0c2a) (w 0x8fc3ad400d8006 0x73a00ac25f000a 0x1ca42bc83e905a6 0x26e4076813f0002))) (q (q (w 0x195c002806300be 0x3a438c83690186 0x1cec27c80850186 0x10fc00281b5095a) (w 0x3400380150642 0x17442340018006 0x5c1e440078e3e 0x27a42d6401586ae)) (q (w 0x1e2dc85ab000e 0x1c0e581450b29 0x16400a85b903b6 0x2140618019009e) (w 0xc00284f109f2 0x4a000c001001a 0xc315861b13d2 0x430c800f0c2e)))) (q (q (q (w 0x18a40e58504800f 0x185c00384f103ee 0x60008003001e 0x1a1425c80f10d35) (w 0x42003c001000a 0x4002869b0a22 0x1a244f48258801b 0x13e4042869b0d16)) (q (w 0x1a241f1800a801f 0x3c0a087a90bd6 0x13e4042869b0a22 0x1834003800d004a) (w 0x12000c0030002 0x26dc04f4003831e 0x13e40014007810a 0x1c3c03785d08007))) (q (q (w 0x1c27887e3046e 0x140018085025a 0xac2eb40038002 0x1c943a6874b0ede) (w 0x13e40da84b708ee 0x4096800509e6 0x98c0c08054800f 0xa1c345400b800a)) (q (w 0xdc006c811053e 0x49c042843f09e2 0x3e000812d000e 0x289c1d781690ba1) (w 0xc3c027808a8023 0x15ec06d82e90096 0xf6c01d815f05f2 0x1f9c05b83b10752)))))) (q (q (q (q (q (w 0x247438785d306d2 0xa6c008868b0bf2 0x214190800d06a2 0x46408825f08ea) (w 0x1c543928499039d 0x4b40078011096e 0x1c04280051022 0x409380030262)) (q (w 0x6e44e3870e801f 0xcec19e82f904be 0x117c01487cb1022 0x4093800f00fe) (w 0x2c00380850006 0x34525870e8007 0x73c38a400b846e 0x361a184f10142))) (q (q (w 0x1c942e984f1066d 0x12dc006872f0d16 0x4b440880850016 0x14003800301ee) (w 0x4d400040038002 0xe0e080018006 0x662003c0010199 0x234c344400b8002)) (q (w 0x1cb40a88724801b 0x7c3d9400f8ba6 0x1a6a008c001000a 0x42009c68900e2) (w 0x266c00383f50016 0x1d3401b81fa8023 0xc0008005003e 0x5600383f50016)))) (q (q (q (w 0x1b408c81d903d5 0xc00285d70e96 0x21401f80110016 0x460008015019a) (w 0x5e000801f0009 0x4600a803f0022 0x18a40a880cd0c2d 0x1400885bf0c42)) (q (w 0x4600580030002 0x17ac3e281c90d11 0x1a6c006868b0282 0x4430685c50d32) (w 0x3a006c0010006 0x2144db800b053e 0x49c0028003000e 0xe0068135001a))) (q (q (w 0xc34884b70025 0x5a001c00b000a 0x1634587250186 0x186a003c1390005) (w 0x1f241604005800a 0x406681c10d36 0x1c5444585fc8017 0x1400580c3002e)) (q (w 0x40cc80cd010a 0x7040cc80050036 0x204400080cd010a 0x514001812d000e) (w 0xe15780018006 0x2002c2b10001 0x1b2c00040078c72 0x3602686d48017))))) (q (q (q (w 0x34004c0090001 0x137a006c6c30d76 0x2007c0010012 0x12cc024400d801a) (w 0x46007806d0002 0x4400080bf0019 0xc19d800c8023 0xc1994013800a)) (q (w 0x2001c005001a 0x2002c0110c26 0x4a006c0090daa 0xcf40014011809e) (w 0xe9405888268007 0x436381910232 0x4e0018011000a 0x30405d83950351))) (q (w 0x6e408c83ab0d86 0x4c35f86c70322 0x2c0068005000e 0xe00180110002) (w 0xc00480450001 0xf00da 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h80 h91 h95 h96 h109 h123 h126 h128 h184
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577934 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1214,(R u63 Z2392 63),Z3957⟩,⟨Z345,Z1510,Z2732,(R Z4036 u91 91)⟩,⟨(R Z666 u109 109),Z1872,(R (R Z3093 u59 59) u188 188),Z4117⟩,⟨(R Z964 u91 91),(R u34 Z2135 34),Z3756,(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z125 65),Z1267,Z2511,Z3975⟩,⟨(R u65 Z446 65),(R u96 (R u80 Z1649 80) 96),Z2795,Z4053⟩,⟨(R u80 Z755 80),Z1958,(R u63 Z3139 63),Z4133⟩,⟨Z1027,(R u123 Z2216 123),Z3902,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),Z2613,Z3996⟩,⟨Z530,(R u98 Z1737 98),Z2901,(R Z4083 u109 109)⟩,⟨(R u96 (R u80 Z819 80) 96),Z2016,(R u63 Z3245 63),(R Z4151 u126 126)⟩,⟨(R u18 Z1081 18),Z2255,Z3920,(R u18 Z1081 18)⟩⟩,⟨⟨Z316,(R u96 Z1439 96),Z2655,Z4018⟩,⟨Z615,Z1799,Z2965,(R Z4101 u126 126)⟩,⟨(R u82 Z903 82),Z2063,Z3489,(R Z4167 u126 126)⟩,⟨(R Z1155 u151 151),(R Z2302 u173 173),(R Z3939 u126 126),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1218,(R u63 Z2401 63),Z3962⟩,⟨Z353,(R u96 Z1529 96),(R (R Z2747 u119 119) u125 125),(R (R Z4040 u91 91) u109 109)⟩,⟨(R (R Z694 u16 16) u142 142),(R Z1900 u109 109),(R u123 Z3105 123),Z4121⟩,⟨(R u18 Z981 18),(R u98 Z2152 98),Z3794,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u91 91),Z2537,Z3979⟩,⟨Z455,(R u34 (R u1 Z1666 1) 34),(R u63 Z2811 63),Z4057⟩,⟨(R u80 Z807 80),(R Z1984 u167 167),(R Z3199 u190 190),Z4137⟩,⟨Z1046,Z2227,Z3907,Z1046⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u59 59) u155 155),(R u123 Z2622 123),Z4002⟩,⟨Z543,(R u98 (R Z1745 u66 66) 98),(R (R Z2909 u119 119) u128 128),Z4088⟩,⟨(R u80 Z825 80),Z2028,(R u63 Z3266 63),Z4155⟩,⟨(R u82 Z1107 82),Z2262,Z3926,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,(R Z1470 u157 157),Z2690,Z4023⟩,⟨Z628,(R u98 Z1826 98),Z3001,Z4105⟩,⟨(R u82 Z910 82),Z2076,Z3525,(R u82 Z910 82)⟩,⟨Z1167,Z2332,Z3943,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1226 96),(R Z2456 u176 176),Z3967⟩,⟨Z402,(R u63 Z1566 63),(R (R Z2752 u119 119) u125 125),(R Z4044 u91 91)⟩,⟨Z735,(R u34 Z1911 34),(R u63 Z3125 63),(R Z4125 u109 109)⟩,⟨(R u82 Z999 82),Z2166,Z3866,(R u82 Z999 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),(R Z3983 u91 91)⟩,⟨Z512,(R u98 (R u65 Z1692 65) 98),(R u63 Z2820 63),Z4061⟩,⟨(R u96 (R u80 Z811 80) 96),Z1997,(R u63 Z3232 63),Z4141⟩,⟨Z1063,Z2232,Z3912,Z1063⟩⟩,⟨⟨Z302,Z1398,Z2630,Z4006⟩,⟨(R Z559 u91 91),Z1764,Z2932,Z4092⟩,⟨(R u18 (R u1 Z838 1) 18),Z2042,(R u63 Z3272 63),Z4159⟩,⟨(R u82 Z1120 82),Z2269,(R Z3930 u109 109),(R u82 Z1120 82)⟩⟩,⟨⟨Z334,Z1481,Z2697,Z4027⟩,⟨Z633,(R u98 Z1837 98),(R u127 (R u123 Z3049 123) 127),Z4109⟩,⟨Z917,Z2100,Z3632,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),Z2344,Z3948,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1239,(R u80 Z2479 80),(R Z3971 u109 109)⟩,⟨(R u1 Z423 1),(R u63 Z1572 63),Z2768,(R Z4048 u91 91)⟩,⟨(R (R Z749 u16 16) u143 143),(R u98 Z1942 98),(R u63 Z3135 63),(R Z4129 u109 109)⟩,⟨(R u82 Z1011 82),(R (R Z2193 u59 59) u171 171),Z3897,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3990⟩,⟨Z524,(R u98 Z1730 98),(R u63 Z2826 63),Z4079⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R Z2009 u111 111) u119 119),(R u63 Z3238 63),Z4146⟩,⟨Z1070,Z2242,Z3916,Z1070⟩⟩,⟨⟨Z308,(R u96 Z1432 96),(R u123 Z2640 123),Z4012⟩,⟨(R Z564 u91 91),Z1790,(R (R Z2938 u59 59) u185 185),Z4096⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,Z3325,Z4163⟩,⟨Z1148,Z2295,Z3935,Z1148⟩⟩,⟨⟨Z341,(R (R Z1496 u95 95) u125 125),Z2706,Z4031⟩,⟨Z650,Z1852,(R u127 (R u123 Z3061 123) 127),(R Z4113 u126 126)⟩,⟨Z937,Z2117,Z3644,Z937⟩,⟨Z1192,(R (R Z2380 u109 109) u126 126),Z3952,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,(R u63 Z2394 63),Z3958⟩,⟨Z346,Z1519,Z2733,(R Z4037 u91 91)⟩,⟨(R Z669 u109 109),Z1875,(R (R Z3094 u59 59) u188 188),Z4118⟩,⟨(R Z965 u91 91),(R u98 Z2145 98),Z3771,(R Z965 u91 91)⟩⟩,⟨⟨(R u65 Z126 65),Z1268,Z2512,Z3976⟩,⟨(R u65 Z447 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2804 u126 126),Z4054⟩,⟨(R (R Z776 u95 95) u111 111),Z1959,(R u63 Z3140 63),Z4134⟩,⟨Z1038,(R Z2218 u111 111),Z3904,Z1038⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R (R Z2615 u59 59) u179 179),(R Z3998 u109 109)⟩,⟨Z531,(R u98 Z1739 98),Z2904,(R Z4084 u109 109)⟩,⟨(R u96 (R u80 Z820 80) 96),Z2019,(R u63 Z3246 63),(R Z4152 u126 126)⟩,⟨(R u18 Z1082 18),Z2256,Z3922,(R u18 Z1082 18)⟩⟩,⟨⟨Z317,(R Z1444 u91 91),Z2673,Z4020⟩,⟨Z618,(R u34 Z1802 34),Z2966,(R Z4102 u126 126)⟩,⟨(R u82 Z906 82),Z2064,Z3495,(R u82 Z906 82)⟩,⟨Z1156,Z2329,Z3940,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1222 96),(R u63 Z2402 63),Z3963⟩,⟨(R (R Z375 u16 16) u136 136),(R u96 Z1538 96),(R (R Z2748 u119 119) u125 125),(R Z4041 u91 91)⟩,⟨(R (R Z695 u16 16) u142 142),(R Z1903 u109 109),(R u123 Z3106 123),Z4122⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3813,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1285 u91 91),Z2538,(R Z3980 u126 126)⟩,⟨Z459,(R u34 (R u1 Z1668 1) 34),(R u63 Z2814 63),Z4058⟩,⟨(R u80 Z808 80),Z1985,(R Z3200 u190 190),Z4138⟩,⟨Z1051,Z2228,(R Z3908 u109 109),Z1051⟩⟩,⟨⟨Z262,(R (R Z1366 u59 59) u155 155),Z2624,Z4003⟩,⟨Z547,Z1746,(R (R Z2910 u119 119) u128 128),Z4089⟩,⟨Z830,Z2031,(R u63 Z3267 63),Z4156⟩,⟨(R u82 Z1109 82),Z2265,Z3927,(R u82 Z1109 82)⟩⟩,⟨⟨Z331,(R Z1471 u157 157),Z2691,(R Z4024 u109 109)⟩,⟨Z630,(R u98 Z1827 98),Z3007,Z4106⟩,⟨(R u82 Z912 82),Z2077,Z3559,(R u82 Z912 82)⟩,⟨(R Z1176 u95 95),Z2333,(R Z3944 u91 91),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1227,(R (R Z2458 u16 16) u176 176),Z3968⟩,⟨(R u1 Z411 1),(R u63 Z1568 63),Z2753,(R Z4045 u91 91)⟩,⟨(R (R Z746 u16 16) u143 143),(R u34 Z1916 34),(R u63 Z3126 63),(R Z4126 u109 109)⟩,⟨(R u82 Z1000 82),Z2170,Z3868,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),(R Z3984 u91 91)⟩,⟨Z518,(R u98 (R u65 Z1694 65) 98),(R u63 Z2821 63),Z4062⟩,⟨(R u80 Z812 80),(R (R Z2005 u111 111) u119 119),(R u63 Z3234 63),Z4142⟩,⟨Z1064,Z2233,Z3913,Z1064⟩⟩,⟨⟨Z303,Z1402,(R u123 Z2634 123),Z4007⟩,⟨(R Z561 u91 91),Z1769,(R (R Z2933 u59 59) u185 185),Z4093⟩,⟨(R u18 (R u1 Z840 1) 18),Z2043,Z3317,Z4160⟩,⟨(R u82 Z1121 82),Z2270,Z3931,(R u82 Z1121 82)⟩⟩,⟨⟨Z335,Z1490,Z2699,Z4028⟩,⟨Z634,(R u98 Z1838 98),(R u127 (R u123 Z3050 123) 127),Z4110⟩,⟨Z922,Z2106,Z3635,Z922⟩,⟨(R (R Z1181 u95 95) u119 119),Z2345,Z3949,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1248,(R (R Z2482 u111 111) u128 128),Z3972⟩,⟨(R u1 Z424 1),(R u63 Z1573 63),Z2776,(R (R Z4049 u91 91) u126 126)⟩,⟨(R Z750 u143 143),(R u98 Z1943 98),(R u63 Z3136 63),(R Z4130 u109 109)⟩,⟨(R u82 Z1012 82),(R (R Z2195 u59 59) u171 171),Z3899,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z3992⟩,⟨Z525,(R u98 Z1731 98),Z2859,Z4080⟩,⟨(R u80 Z816 80),(R (R Z2010 u111 111) u119 119),(R u63 Z3239 63),Z4147⟩,⟨Z1071,Z2250,(R Z3917 u126 126),Z1071⟩⟩,⟨⟨Z309,(R u96 Z1433 96),(R Z2643 u119 119),Z4014⟩,⟨Z585,Z1791,(R u123 Z2940 123),Z4098⟩,⟨(R u82 (R u65 Z866 65) 82),Z2054,Z3327,(R Z4164 u126 126)⟩,⟨(R Z1151 u151 151),(R Z2297 u173 173),Z3936,(R Z1151 u151 151)⟩⟩,⟨⟨Z342,(R (R Z1497 u95 95) u125 125),(R Z2722 u181 181),Z4032⟩,⟨Z652,Z1854,(R u123 (R Z3068 u91 91) 123),(R Z4114 u109 109)⟩,⟨Z949,(R u34 Z2119 34),Z3661,Z949⟩,⟨(R u96 Z1210 96),(R u63 Z2385 63),Z3954,(R u96 Z1210 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1216 96),(R u63 Z2396 63),Z3959⟩,⟨Z347,(R u96 Z1527 96),Z2736,(R Z4038 u91 91)⟩,⟨(R Z670 u109 109),Z1881,(R (R Z3096 u59 59) u188 188),Z4119⟩,⟨(R Z967 u91 91),(R u98 Z2148 98),Z3773,(R Z967 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1271,Z2513,Z3977⟩,⟨(R u65 Z449 65),Z1659,(R Z2805 u126 126),(R Z4055 u109 109)⟩,⟨(R u80 Z805 80),(R Z1979 u167 167),Z3194,Z4135⟩,⟨Z1039,Z2223,Z3905,Z1039⟩⟩,⟨⟨(R u65 Z237 65),Z1337,(R (R Z2616 u59 59) u179 179),Z3999⟩,⟨Z539,(R u98 Z1740 98),(R (R Z2906 u119 119) u128 128),Z4085⟩,⟨(R u96 (R u80 Z822 80) 96),Z2020,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z4153⟩,⟨(R u18 Z1094 18),Z2257,(R Z3923 u91 91),(R u18 Z1094 18)⟩⟩,⟨⟨Z319,Z1447,Z2678,Z4021⟩,⟨Z621,(R u34 Z1810 34),Z2978,Z4103⟩,⟨(R u82 Z907 82),Z2065,Z3496,(R u82 Z907 82)⟩,⟨Z1158,Z2330,Z3941,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1223 96),Z2435,(R Z3964 u91 91)⟩,⟨(R u80 Z388 80),(R u96 Z1540 96),(R Z2749 u119 119),(R Z4042 u91 91)⟩,⟨(R u80 Z701 80),(R Z1904 u109 109),Z3112,(R Z4123 u126 126)⟩,⟨(R u82 Z997 82),(R u98 Z2158 98),Z3823,(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1288,Z2539,Z3981⟩,⟨Z489,(R u34 (R u1 Z1669 1) 34),(R u63 Z2815 63),Z4059⟩,⟨(R u96 (R u80 Z809 80) 96),Z1988,(R Z3201 u190 190),Z4139⟩,⟨Z1053,Z2229,Z3909,Z1053⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1367 u59 59) u155 155),(R u123 Z2628 123),Z4004⟩,⟨Z551,Z1752,(R Z2911 u128 128),Z4090⟩,⟨(R u18 (R u1 Z833 1) 18),Z2039,(R u63 Z3269 63),(R Z4157 u126 126)⟩,⟨(R u82 Z1113 82),Z2266,Z3928,(R u82 Z1113 82)⟩⟩,⟨⟨Z332,(R Z1473 u157 157),Z2692,Z4025⟩,⟨Z631,(R u98 Z1828 98),(R Z3016 u126 126),Z4107⟩,⟨(R u82 Z914 82),Z2083,Z3560,(R u82 Z914 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2339,Z3945,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1228 96),(R (R Z2459 u16 16) u176 176),Z3969⟩,⟨(R u1 Z420 1),(R u63 Z1569 63),Z2755,(R Z4046 u91 91)⟩,⟨(R (R Z747 u16 16) u143 143),(R u98 Z1932 98),(R u63 Z3127 63),(R Z4127 u109 109)⟩,⟨(R u82 Z1007 82),Z2174,Z3895,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨Z519,(R u98 (R u65 Z1695 65) 98),(R u63 Z2823 63),Z4063⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z2006 u111 111),(R u63 Z3235 63),Z4143⟩,⟨Z1065,Z2235,Z3914,Z1065⟩⟩,⟨⟨Z304,Z1403,(R u123 Z2635 123),Z4008⟩,⟨(R Z562 u91 91),Z1777,(R (R Z2934 u59 59) u185 185),Z4094⟩,⟨(R u82 (R u65 Z859 65) 82),Z2045,Z3318,(R Z4161 u126 126)⟩,⟨Z1129,Z2273,Z3933,Z1129⟩⟩,⟨⟨Z336,(R Z1494 u95 95),Z2700,Z4029⟩,⟨Z645,(R u98 Z1839 98),(R u127 (R u123 Z3055 123) 127),Z4111⟩,⟨Z934,(R Z2112 u109 109),Z3639,Z934⟩,⟨Z1182,Z2368,Z3950,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1251,Z2488,Z3973⟩,⟨(R u65 Z440 65),(R u96 (R u80 Z1644 80) 96),Z2782,Z4051⟩,⟨(R u80 Z751 80),(R u98 Z1948 98),(R u63 Z3137 63),(R Z4131 u109 109)⟩,⟨Z1023,(R (R Z2196 u59 59) u171 171),Z3900,Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),Z3994⟩,⟨Z528,(R u98 Z1735 98),Z2862,Z4081⟩,⟨(R u96 (R u80 Z817 80) 96),Z2011,(R u63 Z3240 63),Z4148⟩,⟨Z1072,Z2252,Z3918,Z1072⟩⟩,⟨⟨Z310,(R u96 Z1437 96),Z2647,(R Z4016 u126 126)⟩,⟨(R (R Z588 u16 16) u140 140),Z1794,(R u123 Z2953 123),Z4099⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,Z3328,Z4165⟩,⟨(R Z1153 u151 151),(R Z2299 u173 173),Z3937,(R Z1153 u151 151)⟩⟩,⟨⟨Z343,(R (R Z1499 u95 95) u125 125),(R Z2724 u181 181),(R Z4033 u126 126)⟩,⟨Z656,Z1866,Z3071,Z4115⟩,⟨Z950,(R u34 Z2122 34),Z3670,Z950⟩,⟨Z1212,(R u63 Z2388 63),Z3955,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1217 96),(R u63 Z2398 63),(R Z3960 u126 126)⟩,⟨Z348,(R u96 Z1528 96),Z2745,(R Z4039 u91 91)⟩,⟨Z671,Z1894,(R u123 Z3099 123),Z4120⟩,⟨Z970,(R u98 Z2151 98),Z3774,Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1280,Z2525,Z3978⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z2808 63),Z4056⟩,⟨(R u96 (R u80 Z806 80) 96),(R Z1982 u167 167),(R Z3198 u190 190),Z4136⟩,⟨Z1044,Z2224,Z3906,Z1044⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u59 59) u155 155),(R (R Z2620 u59 59) u179 179),Z4000⟩,⟨Z542,(R u98 Z1742 98),(R (R Z2907 u119 119) u128 128),Z4086⟩,⟨(R u96 (R u80 Z823 80) 96),Z2021,(R u63 Z3265 63),Z4154⟩,⟨(R u82 Z1103 82),Z2261,Z3924,(R u82 Z1103 82)⟩⟩,⟨⟨Z320,(R Z1469 u157 157),Z2680,Z4022⟩,⟨Z622,(R u34 Z1812 34),Z2995,(R Z4104 u109 109)⟩,⟨(R u82 Z909 82),Z2070,Z3524,(R u82 Z909 82)⟩,⟨Z1161,Z2331,Z3942,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1225 96),Z2446,Z3965⟩,⟨(R u80 Z399 80),(R Z1551 u126 126),(R (R Z2750 u119 119) u125 125),(R Z4043 u91 91)⟩,⟨Z724,(R u34 Z1906 34),(R Z3123 u128 128),(R Z4124 u109 109)⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3854,(R u82 Z998 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1290 18),(R u34 (R u18 Z2551 18) 34),Z3982⟩,⟨(R Z507 u66 66),(R u98 (R u65 Z1689 65) 98),(R u63 Z2817 63),Z4060⟩,⟨(R u80 Z810 80),Z1991,(R Z3202 u190 190),(R Z4140 u126 126)⟩,⟨Z1058,Z2230,Z3911,Z1058⟩⟩,⟨⟨Z300,Z1394,(R u123 Z2629 123),Z4005⟩,⟨Z556,Z1763,Z2912,Z4091⟩,⟨(R u18 (R u1 Z836 1) 18),Z2040,(R u63 Z3270 63),Z4158⟩,⟨(R u82 Z1115 82),Z2267,Z3929,(R u82 Z1115 82)⟩⟩,⟨⟨Z333,Z1478,Z2696,Z4026⟩,⟨Z632,(R u98 Z1836 98),(R u127 (R u123 Z3045 123) 127),Z4108⟩,⟨(R u82 (R Z916 u66 66) 82),Z2086,Z3613,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2342,Z3947,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R (R Z2460 u16 16) u176 176),Z3970⟩,⟨(R u1 Z421 1),(R u63 Z1571 63),Z2767,(R Z4047 u91 91)⟩,⟨(R (R Z748 u16 16) u143 143),(R u98 Z1937 98),(R u63 Z3128 63),(R Z4128 u109 109)⟩,⟨(R u82 Z1009 82),(R (R Z2191 u59 59) u171 171),Z3896,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),(R u98 (R u82 Z2577 82) 98),Z3986⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),(R u63 Z2824 63),(R Z4064 u126 126)⟩,⟨(R u80 Z814 80),(R (R Z2008 u111 111) u119 119),(R u63 Z3236 63),Z4144⟩,⟨Z1069,Z2240,Z3915,Z1069⟩⟩,⟨⟨Z307,Z1404,Z2636,Z4009⟩,⟨(R Z563 u91 91),Z1789,(R (R Z2935 u59 59) u185 185),Z4095⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3319,Z4162⟩,⟨Z1142,Z2283,Z3934,Z1142⟩⟩,⟨⟨Z340,(R (R Z1495 u95 95) u125 125),Z2703,Z4030⟩,⟨Z647,(R u98 Z1841 98),(R u127 (R u123 Z3056 123) 127),Z4112⟩,⟨Z935,(R Z2115 u109 109),Z3641,Z935⟩,⟨Z1188,Z2370,(R Z3951 u109 109),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1260,Z2499,Z3974⟩,⟨(R u65 Z443 65),(R u96 (R u80 Z1646 80) 96),Z2783,Z4052⟩,⟨(R u80 Z752 80),(R u98 Z1950 98),(R u63 Z3138 63),(R (R Z4132 u109 109) u126 126)⟩,⟨Z1025,(R u123 Z2204 123),(R Z3901 u91 91),Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2594,Z3995⟩,⟨Z529,(R u98 Z1736 98),Z2898,Z4082⟩,⟨(R u80 Z818 80),Z2013,(R u63 Z3244 63),Z4150⟩,⟨Z1074,Z2254,Z3919,Z1074⟩⟩,⟨⟨Z314,(R u96 Z1438 96),Z2652,(R Z4017 u91 91)⟩,⟨(R (R Z590 u16 16) u140 140),Z1796,(R Z2963 u125 125),Z4100⟩,⟨(R u82 Z902 82),Z2059,Z3488,(R Z4166 u126 126)⟩,⟨(R Z1154 u151 151),(R Z2300 u173 173),Z3938,(R Z1154 u151 151)⟩⟩,⟨⟨Z344,Z1500,(R Z2726 u181 181),(R Z4034 u91 91)⟩,⟨Z658,Z1867,(R (R Z3092 u59 59) u188 188),Z4116⟩,⟨Z962,(R u34 Z2125 34),Z3706,Z962⟩,⟨(R u96 Z1213 96),(R u63 Z2390 63),Z3956,(R u96 Z1213 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
