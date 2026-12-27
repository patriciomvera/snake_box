import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548871) (lf 4501284809600976371738) (lf 53332555800609) (lf 102264782405656)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 4501501009324950700074) (lf 14362001475)) (node (lf 1876149) (lf 132506252353743) (lf 68727597867123) (lf 136355548954736)) (node (lf 3288719401) (lf 66526963769429) (lf 16644964576) (lf 3288719401))) (node (node (lf 1400987) (lf 8389107741) (lf 106994141370980030466244642) (lf 10469531676)) (node (lf 3394471143134332141588) (lf 129207314800843) (lf 68726792478765) (lf 131955220676686)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 13798705064518622167126) (lf 12416524455)) (node (lf 1080961228892078224) (lf 123709622395033) (lf 3195205) (lf 1080961228892078224))) (node (node (lf 11745239183) (lf 581699) (lf 4353927054535982596166) (lf 14362001443)) (node (lf 10335993998) (lf 8707854109071898132620) (lf 7449927759) (lf 126458467762266)) (node (lf 12550774955) (lf 5973385237) (lf 136904835801273) (lf 12550774955)) (node (lf 12685090997) (lf 990912328639266970) (lf 3309923) (lf 12685090997))) (node (node (lf 5570224147) (lf 56630687948871) (lf 66528037642281) (lf 136351119769646)) (node (lf 15100813457) (lf 113813011087502) (lf 65428794531891) (lf 16108003440)) (node (lf 15906349229) (lf 4353854988144777674774) (lf 563017031415988284) (lf 15906349229)) (node (lf 8120639529) (lf 121510733389981) (lf 95667175669776) (lf 8120639529)))) (node (node (node (lf 2617368583) (lf 102816351084699) (lf 436900846807679008) (lf 119856968712216)) (node (lf 50031738707987) (lf 15638143177) (lf 130307900334251) (lf 15435874371)) (node (lf 10847144904496058220550) (lf 123709085556881) (lf 112434528969722038816768052) (lf 16644014200)) (node (lf 3288702993) (lf 66526963769369) (lf 3326211) (lf 3288702993))) (node (node (lf 10537279629) (lf 103915929829532) (lf 133056612303075) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 1679437) (lf 132507057873069) (lf 119861129461846)) (node (lf 11879653513) (lf 133605092925651) (lf 66528440164409) (lf 11879653513)) (node (lf 12550840499) (lf 51133398278219) (lf 3342661) (lf 12550840499))) (node (node (lf 113811198713999) (lf 598083) (lf 128108608643239) (lf 102266258800686)) (node (lf 53328528777241) (lf 52232104534031) (lf 1974385) (lf 136354072559706)) (node (lf 15772016811) (lf 14295916693) (lf 8389615707) (lf 15772016811)) (node (lf 12416606375) (lf 68725987057755) (lf 3309933) (lf 12416606375))) (node (node (lf 15944596496403) (lf 118211393167559) (lf 132506789404841) (lf 117660227125306)) (node (lf 123705863905425) (lf 62128917192783) (lf 4501537042520552914994) (lf 16644874360)) (node (lf 4058562945784431853606) (lf 118761685926086) (lf 1007711) (lf 4058562945784431853606)) (node (lf 12416524441) (lf 1008927827197264028) (lf 117657408552976) (lf 12416524441)))) (node (node (node (lf 109962438312073) (lf 103366643761306) (lf 15101272273) (lf 128653061865496)) (node (lf 12550643867) (lf 12175328513094859710530) (lf 129758144512170) (lf 16643981379)) (node (lf 15503581351) (lf 8855378520966094717072) (lf 1103514964915290292) (lf 15503581351)) (node (lf 97318524526737) (lf 119311441764505) (lf 3309861) (lf 97318524526737))) (node (node (lf 13758603405) (lf 4228358201) (lf 958565) (lf 128653330300956)) (node (lf 10805797015) (lf 5436448781) (lf 1080994217999302828) (lf 126458199326806)) (node (lf 1400875) (lf 133055269994707) (lf 545000433883349080) (lf 1400875)) (node (lf 133053390684339) (lf 4501428942933745811482) (lf 3162451) (lf 133053390684339))) (node (node (lf 13892968591) (lf 1745097) (lf 127558852821158) (lf 119858445107246)) (node (lf 53328528744465) (lf 4058707078566841466894) (lf 132507057660081) (lf 128657893703776)) (node (lf 3288702989) (lf 16443416725) (lf 8255332411) (lf 3288702989)) (node (lf 12349489318) (lf 68725987057749) (lf 3342709) (lf 12349489318))) (node (node (lf 1253527) (lf 117661570236615) (lf 9150634525732254580904) (lf 15369453626)) (node (lf 417827) (lf 62128917192777) (lf 134706483585203) (lf 133056342933606)) (node (lf 97318524477583) (lf 1777753) (lf 974911) (lf 97318524477583)) (node (lf 136901614182553) (lf 6510338135) (lf 126453501706256) (lf 136901614182553)))) (node (node (node (lf 1663117) (lf 8389107771) (lf 1859683) (lf 10201563160)) (node (lf 1794203) (lf 13893214411) (lf 129207784521898) (lf 123159127523406)) (node (lf 2751782921) (lf 63227757764691) (lf 8121147479) (lf 2751782921)) (node (lf 132503030849681) (lf 136903762043081) (lf 3326251) (lf 132503030849681))) (node (node (lf 43433863553039) (lf 34088887451680) (lf 2007269) (lf 10469998620)) (node (lf 87971266216078) (lf 14832771277) (lf 7584210991) (lf 136353804124246)) (node (lf 10994736881380184383522) (lf 5973385299) (lf 16712114409) (lf 10994736881380184383522)) (node (lf 7852204085) (lf 120960977617098) (lf 3162463) (lf 7852204085))) (node (node (lf 7674566190327676371080) (lf 125358554317000) (lf 66528037642343) (lf 126455514972206)) (node (lf 10805813393) (lf 114363102478534) (lf 16174948529) (lf 15033401440)) (node (lf 12684992683) (lf 65426915254343) (lf 68727732084797) (lf 12684992683)) (node (lf 1515577) (lf 123709890978005) (lf 3187075) (lf 1515577))) (node (node (lf 1253401) (lf 5973352521) (lf 59930565173291) (lf 133053390143546)) (node (lf 1482921) (lf 114912858316945) (lf 134156727763122) (lf 133056611369066)) (node (lf 96768768655502) (lf 66526963769431) (lf 549504033107984446) (lf 96768768655502)) (node (lf 32439015923739) (lf 6376054863) (lf 136349106503696) (lf 32439015923739))))) (node (node (node (node (lf 1161964990027153414) (lf 103916399648939) (lf 436900847076180048) (lf 10201096216)) (node (lf 1269787) (lf 13490512009) (lf 4501501009324950503466) (lf 14630469699)) (node (lf 125356406571176) (lf 123709085573265) (lf 68727329415253) (lf 16107143280)) (node (lf 3288719377) (lf 53332287332377) (lf 3162371) (lf 3288719377))) (node (node (lf 1663131) (lf 103916399665309) (lf 133606435250403) (lf 113260167282716)) (node (lf 3394471143134332141580) (lf 14698537163) (lf 68727060930605) (lf 133054732320846)) (node (lf 11342766217) (lf 102158438002440724053245970) (lf 2039929) (lf 11342766217)) (node (lf 1466419) (lf 136903761928345) (lf 3227973) (lf 1466419))) (node (node (lf 13892722831) (lf 614467) (lf 4353927054535982596134) (lf 15435874339)) (node (lf 1318945) (lf 1695823) (lf 7449927727) (lf 128657491050586)) (node (lf 129205167038635) (lf 14564368595) (lf 1121530463204868280) (lf 129205167038635)) (node (lf 16443187381) (lf 120410617757850) (lf 3342691) (lf 16443187381))) (node (node (lf 3422773267) (lf 47834057990151) (lf 108807456308923179341512744) (lf 11677958190)) (node (lf 88521223381137) (lf 1712209) (lf 65428660183091) (lf 16241279077)) (node (lf 15906218125) (lf 4353854987594686316566) (lf 563017030879117372) (lf 15906218125)) (node (lf 8120639513) (lf 123709890928797) (lf 102264245534736) (lf 8120639513)))) (node (node (node (lf 2617434119) (lf 846779546229620890) (lf 15101305049) (lf 123155503644696)) (node (lf 1286299) (lf 15638012041) (lf 130307900137643) (lf 15704342595)) (node (lf 11745435815) (lf 132505178579089) (lf 136905641320661) (lf 11745435815)) (node (lf 7583703085) (lf 103972048106303450790821912) (lf 3350935) (lf 7583703085))) (node (node (lf 11611021453) (lf 516155) (lf 827491) (lf 10469810204)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 130307900154029) (lf 123159664394326)) (node (lf 15637815465) (lf 133605361361107) (lf 66528306077785) (lf 15637815465)) (node (lf 16308936883) (lf 52232909905995) (lf 3162443) (lf 16308936883))) (node (node (lf 1433743) (lf 630851) (lf 128108608413863) (lf 11677491246)) (node (lf 2214830097) (lf 4058707078566841499718) (lf 16175177961) (lf 14630748250)) (node (lf 15772115115) (lf 14832836821) (lf 8389615675) (lf 15772115115)) (node (lf 12416606359) (lf 53332555816989) (lf 3211631) (lf 12416606359))) (node (node (lf 117108525703317) (lf 127007486189767) (lf 136904835915977) (lf 119859250413626)) (node (lf 1008894837687255184) (lf 53331750412305) (lf 4501537041969656250418) (lf 1876092)) (node (lf 4058562945784431853582) (lf 118761685926038) (lf 1007679) (lf 4058562945784431853582)) (node (lf 16711622825) (lf 995415378645057692) (lf 119856431841296) (lf 16711622825)))) (node (node (node (lf 1171597) (lf 102816283967642) (lf 15101272225) (lf 131951596797976)) (node (lf 14698127515) (lf 12175328519691929477186) (lf 1062978719843958954) (lf 1015875)) (node (lf 126455515512999) (lf 8855446076609772716176) (lf 1117027413064843444) (lf 126455515512999)) (node (lf 132503030849709) (lf 123709622509769) (lf 3326245) (lf 132503030849709))) (node (node (lf 95118293082253) (lf 4094107681) (lf 1876195) (lf 131951865233436)) (node (lf 10805797007) (lf 14027432139) (lf 7584211051) (lf 128657222615126)) (node (lf 32438747504683) (lf 133055538430163) (lf 545000433883349048) (lf 32438747504683)) (node (lf 1482805) (lf 4501428942383386017818) (lf 3277139) (lf 1482805))) (node (node (lf 1187857) (lf 1876169) (lf 127558852591782) (lf 123156980039726)) (node (lf 6509830169) (lf 4058707078016750108686) (lf 16175145169) (lf 131956428636256)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 8255266907) (lf 7315267629)) (node (lf 12349489302) (lf 68725987057741) (lf 3252619) (lf 12349489302))) (node (node (lf 14429659287) (lf 126457663258823) (lf 9150666052578913616040) (lf 126456320278586)) (node (lf 811043) (lf 62128917192721) (lf 133605898215603) (lf 136354877866086)) (node (lf 792729753094504590) (lf 53332287348821) (lf 909407) (lf 792729753094504590)) (node (lf 1116994424494424216) (lf 6510338127) (lf 128652524994576) (lf 1116994424494424216)))) (node (node (node (lf 1269903) (lf 68723570860061) (lf 63229100089443) (lf 10469269532)) (node (lf 14698373275) (lf 129207314784459) (lf 1941613) (lf 15369617486)) (node (lf 3825606697) (lf 63228026216531) (lf 7986896999) (lf 3825606697)) (node (lf 1080961229026328744) (lf 119311441666201) (lf 3162419) (lf 1080961229026328744))) (node (node (lf 43433863536647) (lf 34088887386144) (lf 1892455) (lf 11677319203)) (node (lf 10738679958) (lf 15906513101) (lf 7449960551) (lf 14362312790)) (node (lf 102816082665643) (lf 6241820755) (lf 16712114361) (lf 102816082665643)) (node (lf 12416622771) (lf 990912328639266970) (lf 3318163) (lf 12416622771))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 66527500755017) (lf 128654538260526)) (node (lf 15100813469) (lf 936862535504150670) (lf 1085497268139327664) (lf 15436914790)) (node (lf 15906218155) (lf 4353854988144777773126) (lf 68727731888189) (lf 15906218155)) (node (lf 3825639449) (lf 123709890977997) (lf 3219847) (lf 3825639449))) (node (node (lf 101715094462613) (lf 3837319128084159971336) (lf 61030076801099) (lf 136351925076026)) (node (lf 1876137) (lf 123709085573321) (lf 1099011914909499570) (lf 136355146301546)) (node (lf 96218677297294) (lf 53332287348761) (lf 2040049) (lf 96218677297294)) (node (lf 4501284810151336230954) (lf 12913153249393756520526) (lf 9664692240) (lf 4501284810151336230954))))) (node (node (node (node (lf 1006706695) (lf 103916399648923) (lf 436900847076180000) (lf 113259898847256)) (node (lf 50029725442067) (lf 14564335817) (lf 4501501008774590709802) (lf 15033172035)) (node (lf 1368103) (lf 132505178595473) (lf 68727597867093) (lf 136355683172466)) (node (lf 7583703087) (lf 66526963769417) (lf 3187075) (lf 7583703087))) (node (node (lf 1663147) (lf 103916399599773) (lf 128658297356515) (lf 117658213859356)) (node (lf 121508719763613) (lf 15772278987) (lf 110016382146554406048989228) (lf 136353267253326)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 66528440393817) (lf 15637749927)) (node (lf 63225878454323) (lf 9150593986187843141784) (lf 3260741) (lf 63225878454323))) (node (node (lf 11745239183) (lf 680003) (lf 4353927054535982366758) (lf 16241279011)) (node (lf 18143888220177) (lf 44535523139655) (lf 7449731119) (lf 131956025983066)) (node (lf 12550791339) (lf 14832804051) (lf 8389615731) (lf 12550791339)) (node (lf 12685058197) (lf 1810525) (lf 3211625) (lf 12685058197))) (node (node (lf 5570256915) (lf 56630151012359) (lf 136905372803303) (lf 12482797626)) (node (lf 123705863938201) (lf 53331750412365) (lf 4501537042520553046098) (lf 16242221170)) (node (lf 1433647) (lf 119311441748167) (lf 1007735) (lf 1433647)) (node (lf 12416622745) (lf 123709890863261) (lf 9664225296) (lf 12416622745)))) (node (node (node (lf 4765048839) (lf 103366643826858) (lf 15101305041) (lf 15369175064)) (node (lf 12550643867) (lf 1663051) (lf 129207851638955) (lf 16107044931)) (node (lf 127005338443943) (lf 132505178546321) (lf 136905641320629) (lf 127005338443943)) (node (lf 7583703081) (lf 123709622509781) (lf 3293455) (lf 7583703081))) (node (node (lf 13758505101) (lf 516143) (lf 860261) (lf 15369207836)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 1080994218402152652) (lf 14362124374)) (node (lf 15637881001) (lf 133605361377491) (lf 66528305946681) (lf 15637881001)) (node (lf 133603213615283) (lf 4501428942933745877066) (lf 3195211) (lf 133603213615283))) (node (node (lf 1695887) (lf 11953940565911115726914) (lf 127008828350631) (lf 113261375242286)) (node (lf 6509830173) (lf 3468348217263261270030) (lf 16175177937) (lf 15369764960)) (node (lf 1053944579064430763) (lf 16443449557) (lf 8255332459) (lf 1053944579064430763)) (node (lf 12416508055) (lf 68725718605901) (lf 3285391) (lf 12416508055))) (node (node (lf 116560313385109) (lf 127008023060679) (lf 136904835915945) (lf 123157785346106)) (node (lf 319523) (lf 62127843434513) (lf 134706483716307) (lf 128658296356966)) (node (lf 4058562945784431820814) (lf 118761685827734) (lf 974959) (lf 4058562945784431820814)) (node (lf 16711622809) (lf 1008927826794610844) (lf 123154966773776) (lf 16711622809)))) (node (node (node (lf 1269901) (lf 1548349) (lf 15101206689) (lf 133051108442136)) (node (lf 120409073885339) (lf 120410416455883) (lf 129758144315562) (lf 117661569302606)) (node (lf 1384489) (lf 1728595) (lf 8121147507) (lf 1384489)) (node (lf 97318524493969) (lf 136904298930391) (lf 3162407) (lf 97318524493969))) (node (node (lf 1171471) (lf 3825606689) (lf 1908965) (lf 133051376877596)) (node (lf 10805764239) (lf 14832738507) (lf 7584211047) (lf 131955757547606)) (node (lf 58827831894059) (lf 133055538446547) (lf 545000433883217976) (lf 58827831894059)) (node (lf 3825639475) (lf 121510733439179) (lf 3342675) (lf 3825639475))) (node (node (lf 114910844690577) (lf 1745101) (lf 127008761233574) (lf 11677769774)) (node (lf 6509830161) (lf 114912858300615) (lf 16175145137) (lf 133055940280416)) (node (lf 7315365933) (lf 1761367) (lf 8255266875) (lf 7315365933)) (node (lf 12349390998) (lf 53332555702301) (lf 3277175) (lf 12349390998))) (node (node (lf 14429659287) (lf 126458200129735) (lf 1925227) (lf 128655343566906)) (node (lf 10773348927599370633250) (lf 123709085573325) (lf 134156727894226) (lf 15436054630)) (node (lf 96768768688294) (lf 66526426882133) (lf 909375) (lf 96768768688294)) (node (lf 1531963) (lf 6376087639) (lf 131951059927056) (lf 1531963)))) (node (node (node (lf 1400975) (lf 8389107765) (lf 106993846205060452603936802) (lf 95667980976156)) (node (lf 14698373275) (lf 14698520779) (lf 68727060930667) (lf 126457662455886)) (node (lf 7046897705) (lf 50033618214931) (lf 7986896983) (lf 7046897705)) (node (lf 1080961229026328720) (lf 136903762043033) (lf 3350935) (lf 1080961229026328720))) (node (node (lf 1215997189231337478) (lf 34088618950688) (lf 61029942616163) (lf 12482723875)) (node (lf 10738679950) (lf 15906611405) (lf 7449960527) (lf 123159932829786)) (node (lf 11745468587) (lf 6241853525) (lf 16712016089) (lf 11745468587)) (node (lf 12685058227) (lf 120960977617050) (lf 3162467) (lf 12685058227))) (node (node (lf 7674638256168252850316) (lf 47834058006599) (lf 66527500754985) (lf 131953073193006)) (node (lf 10805780625) (lf 114363102478478) (lf 1990771) (lf 15705350250)) (node (lf 12685025453) (lf 3468384250458863616022) (lf 563017031416119388) (lf 12685025453)) (node (lf 8120639541) (lf 123709890977949) (lf 83572547584016) (lf 8120639541))) (node (node (lf 119307280507017) (lf 14027399367) (lf 58830516477995) (lf 12483264570)) (node (lf 1482925) (lf 132505178595529) (lf 133605831098546) (lf 15704490090)) (node (lf 1450033) (lf 66526426882121) (lf 2040033) (lf 1450033)) (node (lf 4501284810151336230938) (lf 1843297) (lf 85772107743256) (lf 4501284810151336230938))))) (node (node (node (node (lf 1543626759) (lf 103916399583387) (lf 436900847076114464) (lf 117657945423896)) (node (lf 50031738724379) (lf 15638077641) (lf 130307900334283) (lf 827459)) (node (lf 10846892702916925472774) (lf 132506252353741) (lf 68727597867061) (lf 16241361010)) (node (lf 62125695688721) (lf 53332287234073) (lf 3293443) (lf 62125695688721))) (node (node (lf 909820593553129612) (lf 103916332548268) (lf 133056343867619) (lf 119857237147676)) (node (lf 6936696433977169445004) (lf 15772377291) (lf 132507057873101) (lf 13825441870)) (node (lf 12416589993) (lf 120410953392339) (lf 66528440393785) (lf 12416589993)) (node (lf 11289920812058490978322) (lf 1794139) (lf 3293509) (lf 11289920812058490978322))) (node (node (lf 13892722831) (lf 811075) (lf 4353927053985891008550) (lf 16643981347)) (node (lf 2214830105) (lf 61028331806791) (lf 110620845065368920025317422) (lf 133055537627226)) (node (lf 129205167055019) (lf 16443416787) (lf 8389615723) (lf 129205167055019)) (node (lf 16443220149) (lf 53332555817037) (lf 3244397) (lf 16443220149))) (node (node (lf 5570453523) (lf 56630687883271) (lf 132506789404873) (lf 113262180548666)) (node (lf 123705863938193) (lf 53331750412361) (lf 4501537042520553046066) (lf 16643981413)) (node (lf 61026184060971) (lf 118211661586583) (lf 1007727) (lf 61026184060971)) (node (lf 16711622837) (lf 1008927827197329612) (lf 113259361976336) (lf 16711622837)))) (node (node (node (lf 110511187435657) (lf 103366643826842) (lf 15101304993) (lf 126454038577176)) (node (lf 14698127515) (lf 58829979639883) (lf 129758144512202) (lf 16241279043)) (node (lf 15503532199) (lf 132506252353681) (lf 134706483601589) (lf 15503532199)) (node (lf 7583703057) (lf 136903762043093) (lf 3178789) (lf 7583703057))) (node (node (lf 11611119757) (lf 4228341807) (lf 893029) (lf 126454307012636)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 1067481769849749676) (lf 15369683030)) (node (lf 15637749897) (lf 119861130461395) (lf 66527500640313) (lf 15637749897)) (node (lf 16308986035) (lf 4501428942933745877018) (lf 3244363) (lf 16308986035))) (node (node (lf 13892968591) (lf 1679561) (lf 127558852821190) (lf 117659421818926)) (node (lf 2214797329) (lf 4058707078566841499662) (lf 16175177905) (lf 126458870415456)) (node (lf 1417261) (lf 16443482325) (lf 8255332443) (lf 1417261)) (node (lf 12013854871) (lf 68725718605853) (lf 3309941) (lf 12013854871))) (node (node (lf 1237015) (lf 127008023109831) (lf 8855486620552901755048) (lf 12483076154)) (node (lf 352291) (lf 62128917192781) (lf 134706483716275) (lf 131956831289446)) (node (lf 97318524510375) (lf 118211594469526) (lf 974943) (lf 97318524510375)) (node (lf 136901614280857) (lf 6510338139) (lf 15369109520) (lf 136901614280857)))) (node (node (node (lf 1400973) (lf 4094124061) (lf 1013430876934635680) (lf 136349643374616)) (node (lf 1532059) (lf 129206509478091) (lf 1062978719843958954) (lf 119860592590926)) (node (lf 3825541159) (lf 50033618231379) (lf 8121147495) (lf 3825541159)) (node (lf 132503030849705) (lf 123709622509721) (lf 3260711) (lf 132503030849705))) (node (node (lf 43431850270727) (lf 34088887451696) (lf 1941733) (lf 136349911810076)) (node (lf 10403111055) (lf 15906480331) (lf 7584211023) (lf 133055269191766)) (node (lf 10994736874783114616866) (lf 1744981) (lf 545000433077911608) (lf 10994736874783114616866)) (node (lf 3825639445) (lf 121510733439131) (lf 3211609) (lf 3825639445))) (node (node (lf 6493974569610265067656) (lf 1876181) (lf 1908841) (lf 15369355310)) (node (lf 10805813401) (lf 114912858300559) (lf 132506789224625) (lf 136354475212896)) (node (lf 11879686315) (lf 65426915254355) (lf 8255135803) (lf 11879686315)) (node (lf 11946737814) (lf 68725987057693) (lf 3342711) (lf 11946737814))) (node (node (lf 1761431) (lf 1646665) (lf 61030211084387) (lf 131953878499386)) (node (lf 1417385) (lf 132505178595533) (lf 134156727894194) (lf 131957099724906)) (node (lf 96768768688270) (lf 53332287348809) (lf 778303) (lf 96768768688270)) (node (lf 67624059232299) (lf 6376087631) (lf 133050571571216) (lf 67624059232299)))) (node (node (node (lf 1663119) (lf 8389107757) (lf 106994141352965631956762658) (lf 102265050841116)) (node (lf 1286173) (lf 15772262603) (lf 68726792478797) (lf 128656685744206)) (node (lf 11879653543) (lf 63227757748243) (lf 7986798679) (lf 11879653543)) (node (lf 1080961229026295952) (lf 123709622493337) (lf 3178821) (lf 1080961229026295952))) (node (node (lf 1187983) (lf 32989107322912) (lf 65427854876711) (lf 548899)) (node (lf 10738647182) (lf 15906480269) (lf 7449960495) (lf 15369715802)) (node (lf 129204361732267) (lf 7852466261) (lf 16712016057) (lf 129204361732267)) (node (lf 16443154611) (lf 120960977551514) (lf 3228003) (lf 16443154611))) (node (node (lf 5570207763) (lf 56630687899719) (lf 66528037642313) (lf 133052584837166)) (node (lf 15100813465) (lf 114363102445710) (lf 65428794531939) (lf 16107044965)) (node (lf 15906250925) (lf 4353854988144777773078) (lf 563017031416119356) (lf 15906250925)) (node (lf 3825541145) (lf 121510733455517) (lf 85771570872336) (lf 3825541145))) (node (node (lf 119309428072601) (lf 14564270279) (lf 4501501009324950700106) (lf 13825065027)) (node (lf 1876141) (lf 114912858284177) (lf 2007157) (lf 133057014022256)) (node (lf 3288719405) (lf 66526426882073) (lf 1974497) (lf 3288719405)) (node (lf 4501284810151336165402) (lf 53332555800657) (lf 95667712540696) (lf 4501284810151336165402))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1782385c32d06d1 0xb2a386c18f030a 0xfcc165470f896e 0x1a72388c2e9096e) (w 0x962389c4b5096e 0x9f416e4715850a 0x145c220471785c2 0x1bbc25c86588e33)) (q (w 0x12d4261865c8e37 0x60c11e471b8e36 0x1c7e1c4860e8e3b 0x1b3a390c01d05b9) (w 0x8f238fc6f30e3e 0x108c2274723831e 0xe6e1cd82588e4b 0x1c9e22c85170a61))) (q (q (w 0x74a394c1e30479 0x12d42bc472b8242 0x1cbe15083b88e5b 0xee2398c12508e5) (w 0xacc38a4733865a 0x9a414c82588e6b 0xbe417f82588e6f 0x1cee12d835a8e73)) (q (w 0x1cf6170871704e9 0x74a39fc14702f5 0x6bc1064741835e 0x1d160c2823c8e87) (w 0x1d1e36283cb0c65 0xb7a3a4c2170c65 0xde429a474b84b6 0x154c2aa866a8e9b)))) (q (q (q (w 0x145c28c86b08e9f 0x12cc25d86ee8ea3 0xfbc1f886a88ea7 0x1bcc28f86b88eab) (w 0xfd435e47578ea2 0x193a3aac7550d56 0x7423acc6610a32 0x1d6e0878453025a)) (q (w 0x19223aec13502d5 0x10223afc22d0456 0x9bc360476186f2 0x38405f47638d52) (w 0x163c2ec859a8ecb 0x3020d3c0f5034e 0xd3427a459b80ee 0x11c23b3c32906d6))) (q (q (w 0x8da3b4c2810896 0x70c289476b8432 0x9f4142836c8edb 0x1dc622c84448edf) (w 0x12523b9c4590a6d 0x18c23bac177003e 0x1dde31386230542 0x2fa3bcc11108a1)) (q (w 0x1cc05d477b80e6 0x1c405d477d8c9e 0x1e0602880bc8eff 0x19f23c1c22b0475) (w 0x16a23c2c66b0a92 0x1e1e2c9824d0b16 0xe6a3c4c26f05b1 0x14434b439b8722))))) (q (q (q (q (w 0xfe4354478b8ca2 0x13434b478d87ee 0x1e4602686988f1f 0x1e4e1f983f90d55) (w 0x1e5632783f10ca5 0x1afa3cbc2f504b1 0x1b2a3ccc6cd07de 0x1c223cdc6d907de)) (q (w 0x5da3cec6bb0a32 0x4440eb479f827a 0x1aac28c86d68f43 0x1e9602680bc8f47) (w 0x1440bb47a7812e 0x1eae2a285608f53 0x9323d6c6af0205 0x1bac08147af8b3e))) (q (q (w 0x19a428c867a8f63 0x3d42c585928f67 0x9340db85a90b17 0x164e027817a836f) (w 0x8340e4801b02f5 0xefa3dac13b0422 0x12c05e47b78546 0x1eee21c84f68f73)) (q (w 0x8410647bd8866 0x7410947bf841e 0x1f0e04d80c08f83 0x1f1633683f10cd1) (w 0x19323e3c1450ca5 0x5d23e4c04d0096 0x12c06047cb828e 0x3023e7c0970f9b)))) (q (q (q (w 0x108c24847d180a2 0x1f561f884068fa7 0xeba3ebc26f05bd 0x119435847d98636) (w 0x119432e47db8d6a 0x7c16c47dd8cb2 0x155c36147df85be 0xee23a7c74f0cea)) (q (w 0x4440bd47e18546 0x9d43f2c0250fc7 0x1f9e02782df05ba 0x1fa6378831b0d81) (w 0x1fae10c82170c71 0x18ba3f6c5450af1 0x5ea3f7c673042e 0x88433147f1828a))) (q (q (w 0x130435847f38c3a 0x106c36847f58d2a 0x10cc21c84f48fef 0x1fee0a281768ff3) (w 0x12d437b47fd809e 0x146c35b47ff8976 0x12fc32e48018a3e 0x12cc32d48038dee)) (q (w 0x10a2401c8030972 0x1982402c023092a 0x1b42403c64f06f2 0xf3c35e4809897e) (w 0x1252405c6290db2 0x12c2406c15902c2 0xc4a407c4370576 0x14d2408c25104aa)))))) (q (q (q (q (q (w 0x88411c48138a02 0x86c09a81fe902b 0x30c2bb871c902f 0x206e06b80ba9033) (w 0x294114481d80e6 0x208618a84e4903f 0x83a411c49d0ab9 0x1af2412c1bb0382)) (q (w 0x160a413c69907ee 0x86c3d548298bb2 0x16142c180029057 0x161610a85628b07) (w 0x1582416c49d0ac5 0x1404274482f8a02 0x20ce1a283ec9063 0x1b6241ac17d0479))) (q (q (w 0xef241bc6a707e6 0xfcc34b48398136 0x84a413c82707de 0xbf412c483b804a) (w 0x20fe1e2855c907b 0x1262213c433084d 0x1262420c0210046 0x1a52421c01d003e)) (q (w 0x5ea422c69907e2 0x85c11c48478262 0x212e00e80bc9093 0x2112426c0990785) (w 0x5740bb48458f26 0x47c0bb484f82b2 0x214e010817a90a3 0x19b242ac8210779)))) (q (q (q (w 0x1e3a42bc66707e6 0x209c161879107de 0x16c62ec85b08f1f 0x17642d548598b3e) (w 0x216e15083c28b57 0x17d2391c5770e45 0x61442ec65d0306 0x1c3442e485f82ca)) (q (w 0x218604c83be90bb 0xdac134838d04b1 0x9a41b6486386de 0x219e19683c290cb) (w 0xb82395c72b0225 0x6c16e486984de 0x21b61ed825890d7 0x14ca437c3db0771))) (q (q (w 0x8405e487188b2 0xd2c12c487382ee 0xae43b7836b10eb 0x21e602882dc90ef) (w 0x2fa43dc02102ed 0x264060487d882a 0x220607e81a090ff 0x220e1c6839304b1)) (q (w 0x7ca442c50109c9 0xad41de488781ee 0x21b61ec886c9113 0x672445c5010a65) (w 0x2f20cec19f01ee 0x8c1de419f881e 0x223e196888d8772 0x2f2448c0230771))))) (q (q (q (q (w 0x8c16e4893882a 0x5240bd4895833e 0x226615383c2912f 0x1e5a44dc41908fd) (w 0x11c16d479785f6 0x14417042db8606 0x227e0908112913b 0x167a450c72b03ad)) (q (w 0x20a612680031052 0x1b22451c1c70a25 0x2f2452c6a507ee 0xfdc30448a7807e) (w 0x6bc0eb48a98c0a 0x1a5c1fa86949157 0x61c0b648ad8f1a 0x22be0d78212830f))) (q (q (w 0x179a3c3c78701e9 0x193a458c5e907f2 0x1a82459c64d07f2 0x19aa45ac6b507f2) (w 0x194245bc66907ea 0x182245cc64f07ea 0x158a45dc60707ea 0xfd436248bd879e)) (q (w 0x38405e48bf8d6a 0x71c11448c1807e 0x109621984249187 0x231632683f30ca5) (w 0x1022463c27f04e1 0x8c17048c985e6 0x2336196836a9197 0xef4467c34f09e9)))) (q (q (q (w 0x85c3c148d18656 0x235615082d891a7 0x1964130864d0f2e 0x235e12d86570846) (w 0x23660be817710b9 0x13f2444c8890785 0x113421348db835e 0x237e28a857891bb)) (q (w 0x1f62470c3ef0af1 0xaf425747d98aae 0x238e04d820e895f 0x7e624281f909d5) (w 0x26c1e1848d0425 0x12cc24e847e891b 0xa0c00848e58a8e 0xc7418b88288507))) (q (q (w 0xe841cf825891cf 0x1014119853491d3 0x23b6147848491d7 0x23be0df81c70419) (w 0x23c622c83890a6d 0xec2479c26f06dd 0x5ea47ac5490792 0x8c435485190a2)) (q (w 0x23de0f1853690d7 0x196447cc5170af1 0x11c06e80be91f7 0x2f4011873c91fb) (w 0x13da47fc04701ba 0x23c05e4901835e 0xfc06e80b89207 0x241e0378360920b))))))) (q (q (q (q (q (q (w 0x1102484c2150421 0x242e2dd85c10842 0x324486c08b0c39 0x24462a48662921f) (w 0x1142489c14b115d 0x102248ac10f08d2 0xe24202491785ce 0x246e1e484049233)) (q (w 0x101248ec2eb0811 0xbac2f0491f878a 0x854057861c9243 0x248e2ae855f079e) (w 0x1572492c26106c1 0xf5c20249278792 0x24ae1e486629253 0x244427f89270cc5))) (q (q (w 0x16a62d4824c925b 0x11ba497c54b0af1 0x150c2bd84b101ee 0xe3c27c836b0396) (w 0x1972498c2550a16 0x1dc1b547278e4e 0x23c249ac34d1267 0xe4432e85ff03c6)) (q (w 0x1dc16e836b099a 0x23c632c8517009a 0x1c6c49bc4590e31 0x96c2bf89398cba) (w 0x196432b888306d2 0x24f603a85fe9277 0x106449d88f10ca5 0x24c4330893509ea)))) (q (q (q (w 0x249a478c2550cae 0x198c2a484ff0936 0x24d649c86589263 0x25c49cc04d0181) (w 0x86406982389277 0x25061718406927f 0x100a4a1c57f1269 0x251e33189458792)) (q (w 0xb844a4c2c30f91 0xdba478c8f104ea 0x15242bc494b80ee 0x253e3af8578929b) (w 0x155c1fb86590982 0x6bc32c851f0c92 0x254e2be865292a3 0x2546285895109f1))) (q (q (w 0x253a4aac4590881 0x25662a48957835e 0x130449684f90cc6 0x193c24d83f70a3e) (w 0x13d420c8942925b 0x257620c844092b7 0x12c422c815b0932 0x15fc12a86570cba)) (q (w 0x98428f864d0982 0x254449686530cc2 0x1934139894b0c9e 0x23c632c865111e2) (w 0x23c2496c4191269 0xa9413948f1909a 0x1524491495186d2 0x1944491c0190046))))) (q (q (q (q (w 0xd3c1a884ff0936 0xa9c24384f50cc6 0x1c9c32c448791e2 0x23c606180bc8e4f) (w 0x7f24afc01f0179 0x10124b0c21b010e 0x7b42a1496381a6 0x259e171840292cb)) (q (w 0x19824b4c57d0cc1 0x13fc493496b926e 0x1c6c4ab49278a92 0x334202496d8afe) (w 0x25c6497864892df 0x40a4b9c20d0c91 0x108c0ad84b1122a 0x25d4491849892eb))) (q (q (w 0x13fc32b82550936 0x198c1a783510a1e 0xd46243842309ea 0x126422782a504e1) (w 0xd461a886508a1f 0xd3c1a8889111a1 0xd46243842309ea 0x1572243c27306d1)) (q (w 0x11c2f0489189fe 0x25d613a82d89247 0x100a4bbc04d05b9 0x9cc4a5497986e2) (w 0x193c28f894e92f7 0x19640d7897712f6 0x25ee1f785490e36 0x126c4bd889109f1)))) (q (q (q (w 0x152425382bb056e 0xd4412c86630792 0x15f44b548918cae 0x197400e84990832) (w 0xb7412d871b0cb2 0x145c4ab496b85b2 0x1c6c32c857d0cc2 0x19341fb86630a92)) (q (w 0xaec448865312d6 0x195c12c82b7094e 0x44c0e8496b86a2 0x144c4bec0f912f7) (w 0x13e42be897f8eda 0x194c32b835112d6 0xee432848919122 0x96415e82b71122))) (q (q (w 0x100a448c65706a2 0x2606403896b85d2 0x11b44c1c10f08a1 0x6fc0818513130b) (w 0x224421184f509fa 0x195c1a882590956 0x8ac10c81fa86a3 0x6bc24c86490262)) (q (w 0x12ae1a881a309e6 0x224610a821912e5 0x249c27b84890ac6 0x198c2a483c90956) (w 0x9cc1b644ab8936 0x12ae2558652924f 0x259a4b9c26106b5 0x19324c3c3c907de)))))) (q (q (q (q (q (w 0x1d7a4c4c97512e6 0xfbc1d6498b835e 0x15241e483ac931b 0xfbc255828d0cc6) (w 0x12ae3298351062a 0x12624c7c3f106b5 0xaf41df84ed0042 0x195c1958259056e)) (q (w 0x25941a884ab0ca2 0x115c1bd85ff06e2 0x16ec2e084210882 0xddc1b9824d0b4e) (w 0x11d43258315131e 0x98432a863b09ba 0xaec15489750c9a 0x129c38d8653056e))) (q (q (w 0x147c32b832b04b2 0x12ac328832d0c9e 0x19224b2c65906a2 0x26224c7c54b0136) (w 0xadc15d8965100e 0x193c12c851f07e2 0x12ac328832d0656 0xd4418a86570ca6)) (q (w 0x25962be84ab8cb2 0xdc41cb88f70bfd 0x264607485fe9313 0x25dc4c48077124d) (w 0x196432e84590a2e 0x16f42ec859e9313 0x145c1ad459f849a 0x242c2d3499384c2)))) (q (q (q (w 0x264c1be8375049a 0x25d432688b304c2 0xadc15d89890c9e 0x195431d864b0552) (w 0xd4418a847509ba 0x116438d85170956 0x19644b286610cba 0xdf614683ac86eb)) (q (w 0x56c0b087430ebd 0x195c2a484b10af2 0x194445c85170cc6 0xdd412c832b0652) (w 0x19841a886570e36 0x12ac2bf865912ca 0x12ae09381d486eb 0x1e241e4896b0c99))) (q (q (w 0x194415b82bb0cc6 0x195c194832d04b2 0x242e2b7837506a2 0x12624b2c347065d) (w 0x26261d6815b051a 0xcbc4c9c2550962 0xc5432b83a70792 0xefa4cac56f0aca)) (q (w 0xaf44cbc4990042 0x26661958259056e 0x2654331499b8846 0x195c485899b0ca2) (w 0x19741ba842306a2 0x26562b784069217 0x17fc039801d017d 0xba44ca80c301a6))))) (q (q (q (q (w 0xaec24c87890c9a 0x193c1948259056e 0xdd421183510cae 0x262408149958792) (w 0x13dc2a181ab08da 0xdec2ff81ed12ca 0xe9c1e4899506aa 0x108c1a883150cae)) (q (w 0xdc42b7856506ea 0xd4432b899a92cb 0x2594331498986ea 0x2624328865d1216) (w 0x6ac27b490b92a6 0x168c12649658a1a 0x193425b89568b47 0xcbc15b82bb0f12))) (q (q (w 0x15241d3837504b2 0xd4432b866307de 0xf2449884f71326 0xdd4211831507de) (w 0x198c2a4890b0cba 0x242e4a9865706a2 0x242c498c9990ca1 0xdd421183510cae)) (q (w 0x2626292855c9217 0x3dc0ad84730a1d 0x264e138844e8a1f 0x1cc6227873108a9) (w 0x26561d3832f06a1 0x126400e80210181 0xca41b38259056e 0x266621183510cae)))) (q (q (q (w 0x195c2118731132a 0x12c24cac90b06ea 0x26644ca82550a1e 0xdd432b84230e62) (w 0xd4432b89311216 0x1262287c3750846 0x108c485c2a50e42 0x11a40d581029263)) (q (w 0x261a4cac4231326 0x15fc4988653100e 0x13dc2bd89950cc6 0xcac19483470ca2) (w 0x143c25484a704b2 0xdd421183510cae 0xdd61e4898c86a3 0x20c1d7450f8a92))) (q (q (w 0xba44bc84869263 0x25161f7894492f3 0x25124c3c0d30811 0xb8c4a3494585d2) (w 0x12541f7801d05ba 0xfbc4a64947852e 0x251c1b88932931b 0x2514326494786a2)) (q (w 0x198c24383710cba 0x251632b8259128e 0x21ac32688c512f1 0xa6c1dc83c50572) (w 0xff44a286511112 0x254c32e865704b2 0xba41f88402928b 0x25e64c78578928f)))))))) (q (q (q (q (q (q (q (w 0x9643cb829712e9 0x265638d8578931f 0x1f52437c29b10dd 0xb8c17c85e101aa) (w 0x2666327829712ea 0x74a4cdc12508dd 0x17fc0f680711316 0x19342bc894706f6)) (q (w 0x147c32e871b1332 0xf2432783f10cb2 0x26c3af49478a92 0x195c12c88891333) (w 0x196428f871b12f2 0x964444864f07e2 0x9644a386510cae 0x13e24a2c9450cae))) (q (q (w 0x254a4a3c50d0356 0x22224a2c663128a 0x169c12649798042 0x13f40df85128b4f) (w 0x24d4330499d89ea 0x195c4ce8419133f 0x268412d894a9343 0x259c4ba494b928a)) (q (w 0xf244b5864d052e 0x268632783f5100e 0x263c32682610e31 0x1c6c12c89a10ca6) (w 0x196432e866108b2 0x195c4a2899d0832 0x26024c7c94b0c9e 0x25d4329864d1166)))) (q (q (q (w 0xee41e282b907b6 0x252c4c786510536 0x251432e865704b2 0x78c0638238928b) (w 0x25164a286629297 0x25fe0d7897f09f1 0x248a4c0c57b1289 0x1c8424a492381aa)) (q (w 0xa5c4d0c2f7131f 0x251432b825906a2 0x334486877c9347 0x2382486c3550186) (w 0x25fc3af48e18982 0x194c4d1864d11c2 0x196433085170a92 0x25142bf86571302))) (q (q (w 0xf2420349458cc6 0xd444bc849492ff 0x194432b82590536 0x21641264945928a) (w 0x25e61c7893290b3 0x25624c0c0d5080d 0x22e42bd86630e36 0x1964327851f074e)) (q (w 0x251428584f912f2 0x25e604e83c292b3 0x254424a80210785 0x8244b849a3871e) (w 0x1c424b8c4950786 0xa8432689a584c2 0x198c4b889a7851a 0x147c28584f91316))))) (q (q (q (q (w 0x1c6c4d1864f07e2 0x15f42bd86530cba 0x19641a889590ca2 0x21c1d84959928a) (w 0x254424749a38aae 0x26ae1bf85309353 0x2314459838d090d 0x194c4c588e0935b)) (q (w 0x198428b82611286 0x23862a4864f0cb2 0x152432c851712d9 0x2343e480bc9287) (w 0x125409881fa92db 0x192410c82a5135f 0x2940a582109363 0xfa44d8808d12da))) (q (q (w 0x262c32681a306a2 0x1874066891a87d3 0x17fc069891a92db 0xd4c4b6806b1363) (w 0x250c329880707d2 0x251412a854911c2 0x13e41d389590cc2 0xd4e33184f50832)) (q (w 0x12441f4c025091d 0x26ce04b80ba92db 0x26d63af80df00e2 0x15e44da89ab0bfd) (w 0x15fc32e871b08b2 0x19644ac86610a2e 0x26ae331854909fe 0x17fa4dbc4ef12d9)))) (q (q (q (w 0x7640f181d300e2 0x194c40389b70a6a 0xd441a984ff1356 0x19644ac86610a2e) (w 0x35448d43538c9e 0x194c1d288ff0bc2 0x1984470864d1286 0x13e420c866306e2)) (q (w 0x25141a9834d09ea 0x13bc4d4435392b2 0xe9449684fc874b 0xe341b4825b12b6) (w 0x19844a283510afe 0xe2420143a592b2 0xb7417180730bfe 0xdac4a88495003a))) (q (q (w 0x25643308351090e 0x26c2470c3a50ca6 0x195c47083710736 0x194c1e4894504aa) (w 0x24f21a9c353074a 0xd4c33143a583c6 0x1304153897086a7 0x1922470c6510a2e)) (q (w 0x1fcc2b38209135e 0xf7c24a89710786 0x2384326872f0542 0x13e40d186631316) (w 0x198428b894506a2 0xd4c328865912b2 0x152c24686488413 0xd44470857909fa)))))) (q (q (q (q (q (w 0x198c4ac86610a2e 0x19444cc86590982 0xef4397864d06a6 0x19444a28209069e) (w 0xa9c1dc420986a6 0x1cbc1ec865286a7 0x238632788b907e2 0x8400e889305b9)) (q (w 0x23841c68951092a 0xa844264893935a 0x224c32983ef0ca2 0x25141a88209135a) (w 0x224e1e284068413 0xf0a470c1a303f5 0x9bc1b448ff934e 0x1f4c21183e8927b))) (q (q (w 0x8261a8820907d3 0x2ec4a1c01b017d 0x25460f18238928b 0x23da4acc25b05a1) (w 0x26d42ff88f786fe 0x15fc330865d08b2 0x19644adc51f0afa 0x147c2bf899492e3)) (q (w 0x152445c86590c9e 0x193c4b886630ca2 0x48e091801092e3 0x1da2288c4390a21) (w 0x10e43b64769886a 0x144e21c85128edb 0x11ca237c43508dd 0x10dc2584473886a)))) (q (q (q (w 0x12b621b84ac8963 0x228a238c43508e1 0x3bc09b48a3869e 0x118e2168462826f) (w 0xa42149c2430525 0x3bc09c42918486 0x4e6218850881df 0x1292083c0ed020d)) (q (w 0x914192442f885e 0xc861228320864b 0x422191c2450645 0x3cc20f40ed81da) (w 0x1076079841c8213 0x225a079c0f30841 0xfbc47a441f8096 0x1296115876a8843))) (q (q (w 0x205a078c0f1034d 0x13444a41a78a96 0x1dae1f883608a13 0x102240bc5490759) (w 0xfbc48d489587e6 0x239e12288e6912f 0xeba220c4b50881 0x8ac49f48f587de)) (q (w 0x161e2c380029237 0x3d2001c5890005 0x164407a45898b1e 0x163e2d0824c81eb) (w 0xfea126c5a50499 0x172c26343fb8b72 0x16462ea8520898f 0x16f2290c5d70a41))))) (q (q (q (q (w 0x17642ca45a18bb2 0xfee2ec83fa8b2b 0x163a2d2c5db0b59 0x174c2df458f8bb6) (w 0x168e2e985a28b5b 0x9322cbc5cd0b2d 0x16ec2c6424d8b9a 0x161e2dd85868b1b)) (q (w 0x16622d3c5bb0b4d 0x167400145998b3a 0x42612381088007 0x3ca20ec2470839) (w 0x10ac08440f3848e 0x1076215841c8213 0x10a2079c42b01e5 0x4943b444298866))) (q (q (w 0x167621c88a28857 0x20120d3c22f034d 0xfd43ec45b98042 0xca419589708b77) (w 0x16f632b820904b2 0x22822dfc95b0c9d 0x19644c585bf00ee 0x193414b898e8b7f)) (q (w 0x196438d84c1060e 0xbd414b8976860f 0xb622e5c3f70c9a 0x152447d45cd84b6) (w 0x19842e585bf060e 0x16f41a8857d0cc6 0x15f44cf43078ca2 0xa6c24784190afe)))) (q (q (q (w 0xa6c327848f11ae 0x8241a88307065a 0xfa2183c5bd04aa 0x15e2183c30706a2) (w 0xe9429945bd8976 0x145c2bc88b90ece 0x198427f898b08b2 0x15f427e84f50cba)) (q (w 0x196425d84250afe 0x19442a9865704b2 0x13da2e5c3070cb6 0x193c45c851f12ae) (w 0x154c2e58329068e 0x196425d84250ca2 0x195c12c83070cb6 0xcac1ec888c8b97))) (q (q (w 0x172e32b82590b96 0xeb22e9c5530af1 0x11743c345d5851e 0x16743df45d788b6) (w 0x176610c87828b3b 0xbd4026829905b9 0x16fc47c83f70c9a 0x19442a9857d0cc2)) (q (w 0xc1c32d86590976 0xa741df45bf8b96 0x22cc4cc85788bb7 0xf6c15982f5077e) (w 0x26642ed47678a2e 0x1da614a89748bb7 0x176c3b488b30af1 0x151c19685170ece))))))) (q (q (q (q (q (q (w 0x15f4331899d0cc2 0x172c12a85bf07b6 0x196425d84250cae 0x15e22dfc3070cb6) (w 0xd1446745cb8a8e 0x13dc1a384fc8ecf 0x1e1e40185788ed3 0x19323ecc4bd0af1)) (q (w 0x1d642bc4805927a 0x196c472865c9147 0x200c2e9865a919f 0xca444686508ba7) (w 0x23ee32688b307ee 0x24fe19583291171 0xf8c4adc7f30ac5 0x198c24e8547078a))) (q (q (w 0x196c472866292e3 0x255c3b4499f8cba 0x1d644cf8419134f 0x196c33185471006) (w 0x19441478933133f 0x19344b8857d111a 0x195c12c857f0cba 0x23924d4c3070cb6)) (q (w 0x26ae32d865d0832 0x19443ac828f134e 0x200c2be832b0652 0x15fc32686630a8e) (w 0x267a4d3c3070cb6 0x26a4328838d051e 0x19344b889a7111a 0x195c12c83070cb6)))) (q (q (q (w 0x267e2bf865d0afa 0x12042af81311121 0x13e420c84ff0a8e 0x1274401898b09fa) (w 0x224632e865b0cc6 0x151c49e87590af2 0x15fc401865b0cc6 0x255c27c49a78afa)) (q (w 0x269c1c6834d0eb2 0x198c2a3857d1006 0x2f24abc57f0cb6 0xa3416e8415012e) (w 0x1d7c3b4804d1356 0x269e331857f1316 0x26a638687f30475 0xca43ac89a70af1))) (q (q (w 0x9642df899f12ae 0x151c2be88030cae 0x15fc183865b0cc6 0x196c4b888fa92af) (w 0xf6449e88b891f7 0x1f8445c49718696 0x267c1c6893c933f 0x255c49f88fb12e2)) (q (w 0x16fc183857f0cba 0x2a247dc65704b2 0x24fe04580bd0026 0x167427c8315102d) (w 0x1064398459d878a 0xb8c165847f04b6 0x1fcc0f1823e88ff 0x38406d85ff0e1a))))) (q (q (q (q (w 0x105c4abc0c301be 0x195c147859d08fe 0x19844c585750aa6 0x197424e875f0afa) (w 0xc1c32d85bf0afe 0x1f5e02687d68b3b 0x193417a8891065e 0x16fc183857f0b3a)) (q (w 0x16761d388fb04aa 0x154c1e283e512b5 0x17fc38687289123 0x30c073c0e501ce) (w 0x18743f988bc92b7 0x224420b895b117b 0x1974330849d08fe 0x12f4147857f0afa))) (q (q (w 0x154c47d85bf0cae 0x11fe2ce83070cb6 0xbd415a87891145 0x198407388bc856b) (w 0x127415a84170186 0x15fc2be865d1006 0x167423f864d05ea 0x196c2a988fb0b7e)) (q (w 0x71403640e7860e 0x1efa054c0a9015a 0x8842b140ad838e 0x21ac10841c5879e) (w 0x86424086490262 0x26742b18419042a 0x96c1ad83150752 0xa34147864d05b2)))) (q (q (q (w 0x1cea15ac5530cae 0x10644ce8731062a 0x193c3ac82b511ca 0xad632e849d0cae) (w 0x2a21d4c1af0f7d 0x102c20982550062 0x187415a808b072e 0x16fc2be8411038a)) (q (w 0xdc42a988fb04aa 0x197424e880301ce 0xc62bf83070cb6 0x198a073c1e30a69) (w 0x11240e840318062 0xad614682ce838b 0x194445183db0bb5 0x15fc40188fb0062))) (q (q (w 0xc1c32d86630a8e 0x86404a86488817 0x104640a82390c3a 0x31c23fc08f0c39) (w 0x226a208c1e30822 0xcb41dc899d051a 0x200c2a3849d0816 0x195c2bf86630cba)) (q (w 0xf6c12a83070cb6 0x15f447d80310ca2 0x193417a87d68063 0xc1e32888b907ee) (w 0xbd41dc832d1165 0x25da205c3db0566 0xee214ac8b3052a 0x102c14a832d053a)))))) (q (q (q (q (q (w 0x23ec018830707b6 0x106c27240318b7e 0xc1e3f98560852b 0x130401b826505a1) (w 0x2060388080806f 0xf8c33183c5060d 0x14041ec86510a9e 0x195c12c86630cbe)) (q (w 0x1392132c6610062 0xfdc40243078832 0x205a1f1c6511172 0x15f4132440b851e) (w 0x1676415864884cb 0x15822dfc087075d 0x153c1e785db8442 0x205e33088058a02))) (q (q (w 0x15e43af808d1181 0xc4425b88170c3a 0x19742a785150c9a 0x1984018865f0cc6) (w 0x224604687a48623 0x1ac055489b8ebe 0x8ec0f182150bfe 0x23432440ab847a)) (q (w 0x2ae11d80ab0432 0x192425281d90101 0x33c2ff806b1122 0xc0c2f086630156) (w 0x205c30e889b082e 0x105c18883030e1a 0x1974132865704b2 0x1984018865f0cc6)))) (q (q (q (w 0x1ae32e866112ae 0x1264040c15b0961 0x15e2188c48f0157 0x1454326870d896e) (w 0x78c28a8812902f 0x198c0f188129123 0x17fc1b886610a2a 0x195c12c806b073e)) (q (w 0x1dca035c0310cbe 0x25cc32c481383c6 0x1ae2bf806a9137 0x55421785a70b91) (w 0x22f618d89728b93 0x266447dc95f077d 0x25c615083be92bf 0x1974132895712bd))) (q (q (w 0x255e03586510cc2 0x255a4afc31506b5 0x15342bc49578afe 0x151440b865c92e7) (w 0x196240bc6610cc6 0x10a446787310836 0x237a467c2d50cb6 0x6c40e849998a8a)) (q (w 0xa3415088ce933f 0x15e2467c65f0cae 0x233c43049a78966 0x197c4ab8663102e) (w 0x194413284170062 0xc9c446481780d6 0x198428a870c919f 0x197c2a2865d1357))))) (q (q (q (q (w 0xa843c349ad8062 0x26b4326886b077e 0x198c2a28817082a 0x197c330851504ca) (w 0x255c03586510062 0x15442bc48178afe 0xef42088662935b 0x205c1a1839f0bfe)) (q (w 0x964035865112ae 0x1ae33082650cae 0xdac33183a51115 0x14541f1865908b2) (w 0xe7e2bf865d1172 0x232a1d2c0df0ef5 0x13405e80bf06ce 0x36c402861c87c7))) (q (q (w 0x19341cf866307c6 0xe7e32888b907ee 0x2f21f1c1e30e45 0x201602684118132) (w 0x105440bc2a305b9 0x22cc402c04d100a 0xe7e32f839f119e 0xd0c45c87e11165)) (q (w 0xc4035839f071a 0x1984132865704b2 0x9961e7882a80d7 0x19721c6c8df0cc1) (w 0x14742bc439f8e1a 0x146c2bc47e18c9e 0x222e04183be9057 0xa8418848b9851a)))) (q (q (q (w 0x232e18a836a8623 0x8ea467c7d90cb5 0x15f40354957842e 0x26be2a783ac80d7) (w 0xc8a4d8c6570205 0xdf424749b590b2 0x196c18a85d4936f 0xeb416284028bab)) (q (w 0x153c1c649b986b6 0x47608e84629377 0x26da231c3150759 0x26de1048423062a) (w 0x17fa4dec549073d 0xccc1b449bf921a 0x1eac0aa842e9383 0xb942e441558aba))) (q (q (w 0x1404203855d0f56 0x192c32a8663121a 0x17fc1c08385100e 0x113a217c6610712) (w 0x10ba2e4c26d08ce 0x19844d585150fb2 0x140447587aa885f 0x198421785150cc6)) (q (w 0x23ae20c84e6885f 0x5562d185c702a9 0x10142e3c0d3137d 0x10be495842e921b) (w 0x126c24e83e90cb5 0x26f428b89890cb2 0x10bc32f865d0cc6 0x108c2e449898cc2))))))))) (q (q (q (q (q (q (q (q (w 0x19603283229357 0xd42039c07306d9 0x157433143239356 0x1941d649bd8936) (w 0xb1438c40658842 0x16cc2e0806501e6 0x14ac172824d0b4e 0x1964260855d080e)) (q (w 0x192c32a849b0646 0xe043ec865b0cbe 0x136a191c38506f2 0x1c6422b852f106a) (w 0xa7c24742c5858a 0x263426086590846 0x195c104832904b2 0xc8c3ec865b0cbe))) (q (q (w 0x16cc1628064853f 0x101c17182e5049a 0x25b432c84190982 0x196c191829f1356) (w 0x197c32586550fb2 0x1961c08379070a 0x26f41b583e90ba9 0x145c292865900ea)) (q (w 0x262433185c700ca 0xdc440383890bfe 0x196217865f0cc2 0x108c4ce429f921a) (w 0x111c0058582858b 0x1ebc2e080f306c2 0xc7420182e50b4e 0x130413089b9062e)))) (q (q (q (w 0x9dc16286590017 0x195c23a835104a2 0x197c31d864b0caa 0x193c4dc8315085e) (w 0xb4a191c065053e 0x98e1318361000e 0x100c17382e511ce 0xc8c32d84bd051e)) (q (w 0x193c4dc863b0caa 0x1962191c065053e 0x9dc4b6800b0846 0x192c32a84750412) (w 0x26e418a865f0c76 0x1ebc13185828017 0xa3c20182e705ca 0xc8c005865b097a))) (q (q (w 0x193c4dc831d062e 0x18ec3258655053e 0x1d62005c065085e 0x2e032800b121a) (w 0x2a032c423091d 0x14083400b9256 0x9ec16884450232 0x165c12682e708b6)) (q (w 0x16260864b0caa 0x142d988df0649 0xabc15682ca800b 0xb4400380028233) (w 0x18408c8004800f 0x9841ad83610676 0x193c00586610982 0xc92002c8070eb2))))) (q (q (q (q (w 0x4661ad836100c2 0x18419280070b69 0x1c92003c35b06c2 0x2672030c35108ce) (w 0x184128825b12be 0x1d64327865706a2 0x12f432d8423100e 0xb9c42c811880c3)) (q (w 0x9dc1264263858e 0x46418a85b30412 0x197c325865506b6 0x96419582088233) (w 0x1841f4427b8cae 0x14d2030c4bd0cb6 0x163c2e28531023a 0xa7e4038408823b))) (q (q (w 0xc5e1ad831506a5 0x195418b825d0239 0x7c1df43178c96 0x193c1e28316863b) (w 0xf4c26488070eb2 0x198c330865f0a02 0x12f432d865100c2 0x2c00286591146)) (q (w 0x141e88662800b 0x74a002c759073e 0x76403784e90346 0x1394033832080c3) (w 0x140408e406789ce 0x129c14d848e862f 0xc8e04983be8643 0xc8a149c2930595)))) (q (q (q (w 0x15e425e865b054e 0xf1432883d70c3a 0x197c28a800b0cc6 0x19841e28005111e) (w 0xd6a002c00b0ca2 0xb9c17283170632 0x198c20184c1058e 0x237c330864b0caa)) (q (w 0x1d64386864f0cc2 0x130408e42cb800a 0xb1208ec2e505ce 0xb1c08e833712be) (w 0x4742828262823b 0x192c32a865705ca 0x196c331864f0cc2 0x197c3ac870d097a))) (q (q (w 0x2c26086590596 0x98e14d827a823b 0x15e4002811d0805 0x24c1f6411d8eb2) (w 0x1448642c790ce 0x167430e411d823a 0xa9c1e18093013a 0xc1c2e442cb8a02)) (q (w 0xc9c0aa82a904b2 0x195c23a82cb062a 0xe041c2864b0caa 0x233c28084c90ca2) (w 0xa9c24741558cbe 0xb2e280855d0936 0x106c24f885900cd 0x109c2ae82cb0cb6)))))) (q (q (q (q (q (w 0x197c28081550cb2 0xe14328864b0caa 0xb1a0aac38106f2 0x824153824f04a2) (w 0x223c46782c7865a 0x201c00283fd02aa 0x198408e800b0ca2 0x140441140058cc6)) (q (w 0x16002839e82ab 0x145432f80751199 0x201c1c485ff000a 0x2c328811d06e2) (w 0xa9c1df40058cc2 0x198a08ec09d0017 0x1432f82cb8a8a 0xefc01a82b4860f))) (q (q (w 0x52c24c42b58182 0x19241538423062f 0x12c2191c6630a96 0x12641a8815b049e) (w 0xa9c192c42300ca 0x141918306866f 0xcee15389968647 0xd4e22a828108a1)) (q (w 0xefa1f4c2e90811 0x151c331442f9076 0xc8e00283230cb6 0x20e4324854b0cc5) (w 0x241c05d449f800a 0x248444a45058aca 0x141406180d90a4b 0x201c191865904c2)))) (q (q (q (w 0x9441f680950c9e 0x151c32d8209049e 0x19241fe849f060e 0x257c00286630a96) (w 0x1594191865904c2 0xc8e403864f000a 0xc8c24fc9110ca1 0x47432d4323800a)) (q (w 0x197c2a8854d0c92 0x1416191888f000a 0x196a295c28d0e21 0xff43318547058e) (w 0xc8c0028505060e 0x842002c005093e 0xc8e0a583078122 0x127e0c681e10949))) (q (q (w 0x1416002857f0ca5 0x14be30e87f31295 0x178430e80cb1351 0x160c29789908b07) (w 0x167639286588b2f 0xe7a2cbc95b0b2d 0x16d63ac85b38a0a 0x195c19283b50589)) (q (w 0x152c08e86488b8b 0x152432885470cb6 0x23022e4c5b50cc6 0x160e1ee85830136) (w 0x19242a486510b92 0x194c33185b50a96 0x1416282865d000a 0x197c2a285150b65))))) (q (q (q (q (w 0x105a2d9c6610cc6 0x9b449645978b2e 0xcb4385899d04b6 0x15fc12886610cae) (w 0x19422dac0310726 0x197425b85b5129a 0x194c28285b30afe 0xdb22dac663000a)) (q (w 0x145c32c826d00ee 0xc41c986610b6a 0x1432985050b66 0x1416198888c800b) (w 0x228a2d9c1af03a1 0xa3c16743938726 0x17261eb84068b6b 0x15ec00245d58c3a))) (q (q (w 0x14741cfc39f0e33 0x20d60ec82389047 0xf7e1f083df04b1 0x18742f0808f114d) (w 0xf8606180cd01aa 0x123c24c82bd0101 0x2e04c800a8103 0x197441cc2e9080d)) (q (w 0x194c00583c50e32 0xfc06885e08e33 0x30c3be80bd0bfe 0x194c1f087188efb) (w 0xa4c2d587ae87c3 0x26941bb8261055a 0xab619e82e90982 0xad21f0c3e10ca1)))) (q (q (q (w 0x193c03b85d5011e 0x197417485790a3a 0x196c25e80050af6 0x36447d42b58cc6) (w 0xad432845ab811e 0xad61f086530cbe 0x193c03b80990175 0xad406188cf0a3a)) (q (w 0xad61f086510cbe 0x75c0ea81bb0361 0x1c662bd865c8bab 0x2643be47af85d2) (w 0x1ebc467851d1126 0xe641b6483b800a 0x20ec15a485984da 0x1944329865f07c2))) (q (q (w 0xdb401a8958856b 0xb2c15a43e18182 0xd0c39a42b58cbe 0x1cd6253848e8597) (w 0x20ee1cc838f04b1 0x224e1e883730805 0x228e227827f1325 0x1c561a582b90e29)) (q (w 0x123d7c7af0805 0x208a15ac2b50afa 0x208e15a865f0a9e 0xba4466c5c7080d) (w 0x237e2bd865d119f 0xf2400288230c9e 0xad632982b50cc6 0x208e128825500d5))))))) (q (q (q (q (q (q (w 0x1f7626084b70fb9 0xad6002857d0569 0x82245ec51b1179 0x108c13f88a306ca) (w 0xd444db43658e4a 0x198c1e4856508d6 0x8241408368920f 0xf2446f8004921b)) (q (w 0x147c32748df8cc6 0x14483865911be 0x96c2954907856a 0x147c32c8725064a) (w 0x197417488cd0c9e 0x141e489070af6 0x2432295c663056a 0x98c1924907865a))) (q (q (w 0xb1c447426388d6 0x19642bd8336921b 0x1944486864f0a3e 0xad432980050a56) (w 0x25ac1ac870e866f 0x193c2bd865d05d2 0x1433183c911be 0xcdc329865b051e)) (q (w 0x141b887ae86b3 0x23c1de452b8ca6 0x167c08447af865a 0x97638788e504ba) (w 0x239229ec53d0009 0x24c387c3bf051a 0xb0c29e88a30832 0x193c28f86590cb6)))) (q (q (q (w 0xf141eb861d0f5e 0xcdc1ac86510a56 0x198c38c82b50ca6 0xf14467452b800a) (w 0xae412c453d911e 0x14f629e87188f5f 0x8641dc83c50ac5 0x6bc4728649051a)) (q (w 0x14e427a84f90832 0x119432e849d056a 0x261a451c659000a 0x233e0f685ff06f6) (w 0x222a0e2c1c509ed 0x8642b181fd078a 0x7140d181af0c92 0x97414688cf0a72))) (q (q (w 0x228c19582590552 0x1974174849d1126 0x195432b846b08ca 0xad400284dd0c96) (w 0x6bc10741c58cb2 0x222e467800484bb 0x12742b2883f1119 0x192241fc4ff0cb6)) (q (w 0x157c10a82190f7e 0x150c27f883f09e2 0x714174849d1116 0xad429e864f0a3e) (w 0x159432d8663000a 0x194429580050e32 0x716329833706b2 0xcde0e28549073d))))) (q (q (q (q (w 0xd6632d85470fb1 0x1419683990412 0xad419b8651038a 0xa6c032889a873f) (w 0x8241a8827b062a 0x172c32d429b8ca2 0xa243ee829b0a57 0xcdc1b881c5000a)) (q (w 0xa6e1cf864f056a 0x19244af809b11fd 0x714329870d0a96 0x98419b865106e2) (w 0xad414d83650cb2 0x1c641cf864f0586 0x224c003429b800a 0x198c14d8358800f))) (q (q (w 0x7142bc429b838a 0xd9625b871886b3 0x167219bc3370cc5 0xd621cfc25b04c2) (w 0x168a1acc00506ca 0xa4c08c85af06ee 0x192c32a8475073e 0xffc08c429389ba)) (q (w 0x46626e839f0526 0x163400480d50079 0x3cc2e08445080e 0x98417482d10882) (w 0xa4e2cf80f2807b 0x1324131803d0cb1 0x193c22b836509ba 0xf632d8651120e)))) (q (q (q (w 0x196413082ad000d 0x197413182e9007a 0x1954483864f0af6 0xd9426e863b0c96) (w 0x198c2a3865b0ca2 0xf60198056800f 0x33430e80950179 0xb4401a84070186)) (q (w 0x193c1b2839f05d2 0x196c2a58649121a 0x1c32886630a8e 0x194c0e2833706b2) (w 0x1c6400282b50536 0xd9408c4057800a 0x223c32783d307a2 0x196c3288057078a))) (q (q (w 0xd6400386630a8e 0x194c0e2829b066e 0x25ea003c2b5000a 0x16842c44057835e) (w 0x15f4003411981e6 0x11c16e4005800a 0x71614685cc800f 0xeb2131c0d90179)) (q (w 0xdc40e2c35b038a 0x32423f877c8537 0xad6137844e855b 0x17fc44b890f0ef9) (w 0x1f841b88355073a 0x11c05e43378a8a 0x34430e85e1011e 0xd6a064c0c30192)))))) (q (q (q (q (q (w 0x9fc4ba43598636 0xd0c397436585b2 0xa6e4b3829a873f 0xcde32f856d066d) (w 0xffe1b885c7112d 0xffc327831b0535 0xdc4002864d066e 0x16aa14dc65f0a8a)) (q (w 0x18742f083a307be 0x32406680d50bfe 0xc5442640c98cae 0xcde16c825b06b6) (w 0xa6c32880c90809 0x1432683710cc6 0x140c27240c98ca6 0x131c20e82f10b46))) (q (q (w 0xa442d785a50b5a 0x192c32a83ad0556 0xab44a042918a9e 0x1d415185ff05b2) (w 0x193c32c826f06da 0x14326851d0a36 0xaae2a685bc8537 0xab632989410fad)) (q (w 0xab432c871b1055 0x194c002864d0b8e 0x197c33185450af6 0xe8e28e87ec855b) (w 0xb744918291080d 0xc6c28e80050c9a 0xdf433184750746 0x10ec18d86630a8a)))) (q (q (q (w 0x198c2a2857b0f0e 0x22c05e42918a3a 0x248c066861d0747 0x111620383ff8186) (w 0x1414882e30c9a 0xa4438d87ec8523 0x1944156864f0a3a 0x197c331857b0ca6)) (q (w 0x193415089768523 0x1e1c1ff8941000a 0x198c2a282910536 0x194c002864d0af6) (w 0x83a064c0c90cbe 0xc6c0e24291838e 0x94413489c0838b 0xab61a5839e8537))) (q (q (w 0x250400287d70c99 0xa5c39a439f8b8e 0x109c4a0890a88ff 0x1432685c7073e) (w 0x153c0e2439f8ca6 0x716002864d0a2a 0x131e150886b077d 0xa8416e89230809)) (q (w 0x193432f81c50ca2 0x201c4b3864f000a 0x3243308653073e 0xe7e28087aa838b) (w 0x1f5c26982870e61 0x140e32b826f056a 0x14041af80610a69 0x153428a831b0cc6))))) (q (q (q (q (w 0xa8c19b40618cb6 0x194428a80050c9a 0x193c403896700c2 0x194c002864d0a06) (w 0x71421480c90cc2 0x16f432c40618cbe 0x71432d854d00c2 0x197c06486610a2a)) (q (w 0x62c0c6858a80c3 0x3c60da80f08193 0x8220e2c11303a9 0x173c09c433784d2) (w 0x1c447e45038b4e 0x1432680d30bfe 0x101420182f30bc2 0x1cba201c65d0ca6))) (q (q (w 0x242a163c32d058e 0x108c3928731050e 0x205a29ec26f0cae 0xb8c466458d8086) (w 0xa94192459d8fae 0x23941468006864b 0x17842d385c10212 0x111417182f305de)) (q (w 0x10ec26e864b0caa 0x1674327837306ee 0x196c33180050c9a 0x14326865d064a) (w 0xbbe04e8912800f 0x10c192c2a505b9 0xb8c17985e106e7 0x13d2222c3ff080e)))) (q (q (q (w 0xb7a2cec3290a16 0x178402182dd0e6e 0xffc20382e305e6 0x1114212859d0cae) (w 0x198432e851f0c9e 0xcdc1b443ff8cb2 0xb1c4c68650866f 0x194c002864d0c9e)) (q (w 0xdca163c66300c2 0xbe413d42ff85fe 0xa8402182ff05ba 0x19341ff89948087) (w 0xbcc4c0427b800a 0x152432880430bc2 0x198c003865d04f6 0x193432980610806))) (q (q (w 0x1c6c1ff852b000a 0x143268663000e 0x1e20180610ca6 0x145c32c826f00e5) (w 0x194429e85d28087 0x17fc021826f0e16 0xdc429188070712 0xb1a039c0050c9a)) (q (w 0xe242ff804306f2 0x19341b88523100e 0x1c039871b000a 0x14ac32980610806) (w 0xe242ff80430cc6 0x19341b88523100e 0x100c039871b000a 0x1e003865300c2)))))))) (q (q (q (q (q (q (q (w 0x20f2021c4050ca5 0x268412c407385ee 0xcdc194865706a2 0x196c2a385bc84f7) (w 0x1c2bd8660858f 0x964194820885f3 0x8c05e42098cae 0x10a19bc2e105ff)) (q (w 0x21ac05e404386e2 0x194c1a8c0c31246 0x259c002864d0086 0x1ca021c65306e2) (w 0xffe49e87d70652 0x9a43ef44038cae 0x9ec14b8208888b 0x82417e84448413))) (q (q (w 0x100c32c8517058e 0x82633180050c9a 0x1432683510809 0x74a13dc523100e) (w 0x259c13d42c780e2 0x10c1048523100e 0xbe400380610ca6 0x10e0d184ea800f)) (q (w 0x18741e280930f6d 0x198c1e4865107ae 0x143268653000e 0x1861a18332800f) (w 0xd7a104c2bb04b1 0xc6c39d427b8636 0xbf61be82d885f3 0x26643c482971005)))) (q (q (q (w 0x193441187971106 0x19842bf8657000a 0x10a21a8c0070afa 0x93c39882d9052e) (w 0xbe628a84dd05f2 0xbe447480e70bfd 0xdc439383510c9e 0x1432688230f2e)) (q (w 0x140428a857f0cae 0x39e003857d0cc2 0x1c411879705f9 0x152432b80050c9a) (w 0x15f44dd42f98ca2 0x9ac17c42fd800e 0x193c18d82fd0e36 0xf141f2806b0536))) (q (q (w 0x1e5c26e80e7082e 0x195c002864d1046 0x39e32880070afe 0x195c41187970fbd) (w 0xa6e00380050c9a 0x1d6414d826b1329 0x39c32f8031088a 0x1432688230f2e)) (q (w 0x1c2be857f0cae 0x256c33186510a92 0x15f4330857f0cba 0x15f41c640e7800e) (w 0x15fc32d85471006 0xe4c003429b800e 0xbe44ad841685f3 0x151c14d865f0062))))) (q (q (q (q (w 0xf74263865b1006 0x15f432e866101ce 0x1c41187970afe 0x198c32b80050c9a) (w 0x19441e7856081cf 0x39c3f985450c3a 0x1c2be86610a02 0x9ac213429b8cc6)) (q (w 0xf6c16c808100d6 0xa6c3c384c70542 0x15fc2be86610a2a 0x208c3cb84dd0a8a) (w 0x195c002864d000e 0x235c49a429b8cc6 0xbe62e283110832 0x39c1d0852f0bfd))) (q (q (w 0x198414d865f0062 0x165a17ec0070afa 0x1934411879707d6 0xc41278657000a) (w 0x15fc32e829b0cbe 0x39c003857d0cc2 0x9a438540e785fa 0x1e5c17c84c686a3)) (q (w 0x15fc12786571046 0xd44327857d0cc2 0x1c01882fd01ce 0x14326829b0cbe) (w 0x39c1a887590f0e 0xc4002864d05fa 0x15f42bf829b0cbe 0x160c2634031800e)))) (q (q (q (w 0x152432d86490ca2 0x197401885470a96 0x1c41187970afe 0x198c32b80050c9a) (w 0x1e1bf8660800b 0x26ba018c1a303a1 0xf5c2b040e78636 0xbe603880be8537)) (q (w 0x120217ec047017d 0xdec32743518262 0xe36211873086fb 0xe4e28980fd0961) (w 0x5da1d0c03f0745 0xefa1edc495099e 0x51410843e5923e 0xac41a081b687d7))) (q (q (w 0x28c050811b02a2 0x546098816a8147 0x84a0dbc3cb080d 0x108c24c42b1828e) (w 0x100e0f184a48683 0x131e1bd83f10811 0x20b2295c14b0425 0x61411d452f8a8e)) (q (w 0x77410e82388a7b 0x5fc0c085888b07 0x168e1e5896e8b2f 0x16960bf818101e9) (w 0x84a2d5c51b1359 0x16be10885ad837a 0x13d22e2c3cb11e9 0x9a2e3c34d0686)))))) (q (q (q (q (q (w 0x6640bb45cd8292 0x174e0a382108b9f 0x35431dc1830bb1 0x1c3626881768cab) (w 0x5da2e3c4230b8d 0xd0c19747198326 0x1cbe08684508e4f 0x234398c0db0179)) (q (w 0x1cde02882de8e6b 0xa0a39dc2eb1129 0x4a602c805d0252 0x2ae03284230155) (w 0x6b60d6850d09ed 0x84a3acc5710a69 0x147413d415182a2 0x1df604381a684f7))) (q (q (w 0x12023c3c28f0761 0xaec4854789826a 0x1f7609a84848f57 0x234a3efc04303ad) (w 0x209a3f0c0c302fa 0x6f411447f38132 0x166a415c15d104f 0x20b602588450fe6)) (q (w 0x5ec41ec1cf0425 0x26c06087c7107f 0x1f1e336804b02ca 0x213603b80970181) (w 0x19b402587c70eaa 0xefc1a287ae8f8f 0x222e13e87af8786 0xa8c04c889d10f2)))) (q (q (q (w 0x5da447c82d0d9a 0x2fc3e380210fc2 0x1f1e314804b0182 0x1f1a223c41b088d) (w 0x1f1e02580c10116 0xb2e16f82cb06d9 0x1f1c44780770ea9 0xdac13f82728f8f)) (q (w 0x63c2ec427386de 0x224e025859a911f 0x1eba44dc11103a9 0xd9c1e147af8d5e) (w 0xa8c44e80510182 0x227443c827d0f5e 0x20b43e383f10546 0x1f8433547af8132))) (q (q (w 0x1ebc0458627012e 0x840bb87c707de 0x20b402880bf0182 0xfbc3d786a900ee) (w 0xcda3d7c7c707e2 0x1e3c05f4337809a 0x2fa3c7c75500ee 0x32c46947c780ee)) (q (w 0x1b4c18285ec8fc3 0x2ea416c1850306 0x21143f988a380ee 0x233e15e84b0919b) (w 0x233246bc26f08a9 0x21243e248cd809a 0xb72424c5770136 0x1e3a445c2e11116))))) (q (q (q (q (w 0x74a3c7c8cd0822 0x3e409088cd8362 0x9bc46fc5d50226 0x2c404b802305c2) (w 0x23d626e87af0f1e 0x20c36181a70f35 0x69e3d783ef0ca2 0x11641b5838f0d91)) (q (w 0x1b1412c84410652 0x125420c84cd0576 0x96c3b181a70932 0x15bc43582e10ede) (w 0x8c010879906aa 0xfbc335808b0c4e 0x25c3c780b10132 0x2641f788f50d8e))) (q (q (w 0x1ebc0c286528163 0x1e3c0618782834f 0x1e6c10d81a70577 0x25c336808b0c52) (w 0x110605886d30132 0x843b1c4cd0929 0x23d643580230f33 0x23d4368877d0f35)) (q (w 0x1af4314866d0882 0x22c04b80b10ca6 0x1e0a058c7af0132 0xae41894441830a) (w 0x10d415a86da8f37 0x2c42cd48f58866 0x21a416588f28163 0xa041b642cb84de)))) (q (q (q (w 0x5f42ec48ff8512 0x30c2bb8956920f 0x374305490d8f1e 0x243e0c181e30bda) (w 0x2c605887f30181 0x9a3f9c13503f5 0x2c2488c15b02c6 0x58425840b180ee)) (q (w 0x17b41f985e6923f 0x176410888569243 0x30c2bb823b042a 0x60c00e878f0166) (w 0x1ebc462803f1242 0x5aa41bc0b1106e 0xdc41b64857830a 0x11163b78444918b))) (q (q (w 0x2c6058804d106d 0x1dbe05887af0f29 0x1dbc3c780c30c75 0xfc405887c50d76) (w 0x83c24e85848f2b 0xcc448981af0d66 0x25e41df83c5068a 0x1e5404d86bb0546)) (q (w 0x2c43aa88450ad2 0x614486458587e2 0x6bc0a847958ede 0x25e41df83450662) (w 0x1e54334809b0546 0x17a406c8625030a 0x1e3c2b985770b0a 0x1dbc0588755108a))))))) (q (q (q (q (q (q (w 0xa8c445415187e2 0x1e5604d86af0b0b 0x25e41988345077d 0xfc43ca88448f5f) (w 0x2c43aa8151006a 0xaec10c86ba82a3 0xfc40c281510f8a 0x1b640a8c76f0162)) (q (w 0xa3424142bb8432 0x20de04089968f2b 0x30c0a881a70f05 0xc20d3c2bb0f1e) (w 0xc60b481fb020a 0x1e4215dc3450661 0x54405887938f26 0x211404d8584921b))) (q (q (w 0x1f1448681510d9a 0x5460588755034e 0x2c435a83f10da5 0x16143aa415182a2) (w 0xfc436680b1108a 0x69e05883f10f26 0x30c424890f0bb1 0x26c3e2876f0f1e)) (q (w 0x2c43aa808f0c52 0xfc436c86d7034e 0x181a0d3c1510af6 0x1ae406180dd12a2) (w 0x88431247558af6 0x1d5635d80d90eaa 0x189406b87290c0d 0x1ae435d80c30442)))) (q (q (q (w 0x1d542f481830af6 0x5440d385770f1e 0x60c11d876f0162 0x15dc0d387550bd2) (w 0x5443b7878f0186 0x60c11d40b18162 0x15a42b7829482a3 0x38440c85ea834f)) (q (w 0x9d214ac0b107ea 0x15f436447558502 0x37c45d829503c6 0x2c214ac0b107ea) (w 0x314391476f8afa 0x1e3e0f186c8818b 0x3161fa80c50ede 0x22fa3b7c57f0161))) (q (q (w 0xb6a062c76f018a 0x3142f583030252 0x1e405e8023002a 0x22b402683f50162) (w 0x9fc13a40c5852a 0xb6e065888e8253 0x1824456804d05f1 0x31614a83f5018a)) (q (w 0xa5406283a30c4d 0x3161fa88ad009a 0x25c31382db116d 0x22fc2f586cb0116) (w 0x22b405883010606 0x1e341fa878b017a 0x1e2c05e886b018a 0x22b4062878d07ea))))) (q (q (q (q (w 0x15dc40a86ca818b 0x2c42be878f07ea 0x36c31380c307ea 0x31406f88bb07ea) (w 0x15dc39440c58162 0x21403480a0852b 0x124415b849880d3 0xade2548490810b)) (q (w 0x214248891f0421 0x1e2e372810285b7 0x84a3c6c6710205 0x1404132478f8136) (w 0x1f1600d81768f27 0x84240ac0970421 0x15c443848198f8a 0x21260c987c4908b))) (q (q (w 0x1db627b87690ed9 0x14ba438c3d7073d 0x12c0bd48b78792 0x101a45fc1451177) (w 0xbac2da490d85d6 0x9c22dac5770aea 0x25c109490f86a6 0xe7a490c1c9123f)) (q (w 0x108c22a4923879e 0x24d62118450925b 0x5d24a0c1c10419 0xcba4a5c1270242) (w 0x213c108494d868a 0x15dc14f49578276 0x30c2bb857507c2 0x193406f865305d6)))) (q (q (q (w 0x2ec06e85e1009a 0x8b40f680bb00fe 0x1fe03880c10f9a 0x1a8214fc1bb1281) (w 0x18e24a0c2eb05e6 0x19b24acc3c90796 0x37c05f495b812e 0x187c0db866a92cf)) (q (w 0xbcc06a808b0132 0x8ac2bb86770bc6 0x7244b3895b041a 0x5ec42781930322) (w 0x1c403f822b02ee 0xa4e22d8292836f 0x1d7a0dbc04b036d 0x6de0db807f012e))) (q (q (w 0x8ac0db80970f19 0x840f481e500fe 0x15ac2e2407f80fe 0x15fc0d041b78c3e) (w 0x15f40f980fd0f8a 0x1fc0db895b01c2 0x2fc04580210106 0x9cc18a81210036)) (q (w 0x19ac03b875f0222 0x3aa0dbc0990456 0x21ac3e28055082a 0x8403f875f036e) (w 0x1dc00d80bf0116 0x1b241c48608836f 0x6dc0bd875e88b7 0x11c20dbc01b0042)))))) (q (q (w 0x15dc48e447191fe 0x1d7c0db88928b8b 0x2476115878c836f 0x256e33683cb0c3d) (w 0x25ae2c585c30211 0x6dc4b7c04b1099 0x2606059821092eb 0x6da4c3c22d1361)) (q (w 0x15f407549219242 0x1fc0f58987044a 0x194c495839e9313 0x198433186510cbe) (w 0x495c22d042a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008533760098310),(2,95663820357678),(3,9150368735829206351897),(5,15772385499),(24,3732265457689240696709228368617514),(27,3800452661534907310087),(30,53199119357155448965939336),(33,6604483882421463040082),(43,8966153550553823953064),(48,133055538471123),(50,1094504467595583690),(51,6855756539071442077305746848661588),(52,27808651428791457931272211),(53,1013422079767593006),(57,1085492868750647503),(63,12416393279),(64,1080993118353596618),(66,129207784546474),(81,9135411188751258165245873797788206449078548275226),(84,66498742218954119836795020),(85,8966198612941531087050),(86,134702725243058),(88,1835103),(98,119861129502807),(100,15089945614031377539106),(115,4243174525901812195402),(118,1324114368224616454),(119,1342130966965354539),(120,34458075464564892649193490),(121,194621209395299),(122,14905419600110310195234),(131,1324083581899038726),(132,194621209362531),(140,282282369181081190045405478946),(142,129207382007995),(145,109962371203209),(148,126458401571015),(155,1342130966160048171),(156,13724918087124272185396),(168,279256165400182801),(170,37783433413509931254767708),(195,34156212967058508257304590),(206,131953275027600),(207,123709890445454),(211,4280162597888548659282),(214,1121529913046163637),(219,118209983750207),(226,1035929081043288214),(252,20273120544812656402614578596299628571),(260,1067478470241165512),(294,14794739153262386675778),(302,133603280773274),(305,86321998733454),(306,4612208499212188868637),(313,1035946125889749142),(317,4243174525351855054870),(321,109412682498185),(328,1103484725191131290),(329,20106885893416695299843607646205214786),(330,544987784935637017),(333,4612235521360111566877),(335,102816753819818),(341,4353949574183386857534),(342,1058466323519676623),(344,1058448728716075162),(346,1044962122311327951),(347,1085496717980573866),(349,133055739773139),(354,74962366992199753001500882),(355,12349489305),(357,8523422700980246069390),(365,8855495625550381531290),(375,133606435152059),(380,10738671758),(382,113810192122001),(383,13624410254),(387,103366643761309),(392,8855495625552529318092),(395,129207784521915),(398,120960977158287),(400,1085496717980950733),(401,129205234262173),(402,129206576603278),(411,13893157024),(413,129207784669403),(416,1094503917571096746),(424,6309335972843594014818),(425,127008761258150),(428,35667554853156912508887110),(434,8486479672687237652682),(441,129206576603281),(442,4612235510914348630090),(446,7895990143215137570841),(454,614091710584585833374241325254),(457,9150688574425945243852),(461,1026940026482163865),(463,563016481593065532),(464,10738704529),(465,10738704526),(466,123709487784078),(468,16308994235),(493,8892389100502855794830),(495,1026942225773822109),(496,534855082416361340200658010191),(497,4464621024824554364945),(498,66196141802114401211973664),(500,4169401061505166336032),(501,103366643802266),(509,14351999287143101546574),(511,73451135912689123112706255),(513,563016477834608665),(517,37782879889577884168896591),(520,14698152078),(526,194620672491619),(527,15772016806),(528,563003285842771994),(530,15705358563),(531,16242229475),(532,16242262243),(533,136355079839911),(535,990912327095566490),(544,508939747201507360),(546,118211393167510),(547,35667554925223303646330918),(557,9150566928848098377817),(561,7785075489943191248970),(567,1080992019110232232),(568,9150634525731381903510),(569,1117024664621220008),(575,1085496717980852429),(579,8486475169637500305608),(582,8670992152169519997106),(591,563016481458577449),(594,68723436617776),(597,97318121816214),(598,131957302051020),(599,1067481769849888940),(600,131957301805228),(611,436896997979717657),(641,2434178864865468816033824912195636),(642,1089992070801309908),(644,123709890887887),(647,563003285842837578),(648,134706416484532),(649,136355885252788),(656,15053083661530871677014),(658,52593586252427145119121440),(661,129205167079578),(663,563012083009683516),(670,508940846780244000),(705,563016478035976224),(706,1026941125456511118),(707,1823994135250616326),(708,14315123789751604543522),(709,15089887040847405711394),(710,120410483581073),(711,14499591248083033849922),(712,14757935756351518851158),(713,113811198918822),(714,3186983),(715,14315123789751940145186),(716,3350827),(717,14429667470),(718,1121529913046393045),(719,13097638698481107927106),(720,3187043),(721,436900847009071133),(722,14905419600110645796898),(723,14942313105852063088706),(724,15052993570294320398402),(725,4243246589543365197883),(726,851283146058317978),(727,102816485294234),(728,3187027),(729,133603213639846),(730,32342344752912631104413710),(732,1090000867498418331),(733,4243165518152532975642),(734,4501537037571945381950),(735,36875705900513246224801821),(738,3579064710501799034897),(739,1094503917571219669),(740,4612122919273658318877),(741,4612217503663738568766),(742,8670879537985821458572),(743,1085463728873414798),(745,1058449279075868826),(746,133053390569622),(747,20106703344301110340738612848971055138),(748,68723436552224),(749,563017031415988253),(797,562982392168710161),(810,563003283695067153),(901,1094495120471548102),(902,8892398111550401233038),(903,66499000446331959068418146),(904,508960089509019718),(905,126457662546031),(906,125359158403281),(907,113813011112078),(908,1085463729074946190),(909,131956831797359),(910,279253966376927249),(911,9150621011629736509529),(912,114363102478507),(913,508958988453543953),(914,1094503917638443206),(915,119861331804371),(916,544969642993778713),(917,1035925782508396694),(918,4501537040870480265278),(919,1044962122311000233),(920,123705595478158),(921,1094495670428688586),(922,123707608768654),(923,114363102445743),(924,1026937277300465809),(925,436897547668422673),(926,1035945575932575886),(927,1058448728514674830),(928,133603213639830),(929,133603280773290),(930,508940846511808544),(931,8855419025868775497821),(932,1080949679992578107),(933,114363101986887),(934,4464643554371925893176),(935,128657491705979),(936,126458199482487),(937,131956831281259),(938,128108541427911),(939,136354878636151),(940,544999332492337208),(941,127006882021545),(942,33249407921889691860066318),(943,12483674175),(944,4464548966684452061216),(945,1085496716839960746),(946,123705125642382),(947,133605831188693),(948,133605831123122),(949,4353868498943659786262),(950,1117026313418776754),(951,1974367),(952,36574359983911165934223398),(953,4464643552723061112888),(954,1062978716488294570),(955,7490080713748104462364),(956,127558852821167),(957,118208238657678),(958,4612167953619255418909),(959,10738679961),(960,113811198836890),(961,32989308649504),(962,119859250683962),(963,36876185524866912287842330),(964,36876296268389996135145519),(965,1089970077414260850),(966,837768498281513018),(967,120409074057386),(968,123154899664974),(969,4612231017210325721117),(970,7489927593561005318186),(971,1026944424327389391),(972,1085496716839960731),(973,8855446083207178027152),(974,136353804157047),(975,96768768712846),(976,127005539819670),(977,1117015867252465760),(978,13892845722),(979,13893066912),(980,113811266068650),(981,1067482319471370445),(982,963869287847886934),(983,8929210537655118815386),(984,98967590600828),(985,1117010367815278650),(986,846779546699423917),(987,120960977592474),(988,11745362074),(989,133606032556210),(990,16309330098),(991,12617998514),(992,102816283836559),(993,120409073827982),(994,96768768688283),(995,14429716622),(996,9597206574),(997,1058448728581857446),(998,11745312918),(999,12550791318),(1000,113811198787734),(1001,1094504467595583658),(1002,436899747228942368),(1003,127008023118031),(1004,4501537037571341279294),(1005,9187528005075795230806),(1006,36876296263881447094837295),(1007,50175956086733257059352658),(1008,32438814482449),(1009,127005338452110),(1010,127007217541262),(1011,963884683359748271),(1012,8929260079443331440723),(1013,10469482555),(1014,4612217506412718964798),(1015,1035930179346415677),(1016,102816082608270),(1017,36876185380734129878220847),(1018,1035945575864721494),(1019,8634085096041432768608),(1020,16309330130),(1021,102816149790862),(1022,113812004274351),(1023,131957099716711),(1024,133055269232743),(1025,131957100232815),(1026,15101288655),(1027,9150548926544216793134),(1028,1053965465556877359),(1029,1008926173768187997),(1030,129206173802669),(1031,131957301846188),(1032,1080987070167130256),(1033,4464643552723061112857),(1034,12617998506),(1035,120410483581070),(1036,846779546095444138),(1037,86321998798998),(1038,118208037339289),(1039,995399433578709153),(1040,7785075503138941591650),(1041,123709353738286),(1042,102816753819802),(1043,103915862720668),(1044,247613398103517356855681761286),(1045,103915862761628),(1046,8265082711149895884847),(1047,4612235524110098858044),(1048,37783433413511580656222258),(1049,1008927826727501980),(1050,101708986810400),(1051,1080993118353580234),(1052,4169401061505434771488),(1053,1121521666105204940),(1054,842266600015085719),(1055,6899870506970986504334),(1056,15772434587),(1057,15772434575),(1058,4464634545523806167096),(1059,96218408665131),(1060,1085463729074946203),(1061,11476926618),(1062,14429937806),(1063,103915594293390),(1064,96218677321870),(1065,96218408771726),(1066,544759811656337900638982529122),(1067,4169459590705384341518),(1068,1121523315238314134),(1069,1058466323049865370),(1070,131953073455153),(1071,131951059410991),(1072,14765744330),(1073,68917073721256414755258518),(1074,972895730905194646),(1075,1094495120404332698),(1076,1040449725315760270),(1077,13960339611),(1078,1026944424931451080),(1079,1058469622188753101),(1080,4612231017210728382493),(1081,96768768606350),(1082,1026942225639637192),(1083,8412710711340798976150),(1084,114363102478511),(1085,96768768565390),(1086,123709085106318),(1087,14698070158),(1088,1080963428250878096),(1089,1026944424662982860),(1090,37783433413511580656353362),(1091,1116994424494465176),(1092,120410617782426),(1093,8412701699742960402574),(1094,14765744338),(1095,563012079787966481),(1096,563016481593032729),(1097,14429839514),(1098,436897547735916576),(1099,563003285842886688),(1100,129207314825370),(1101,127005942472854),(1102,113813011087535),(1103,126456253759655),(1104,126455783997590),(1105,14429716634),(1106,1117012568180719711),(1107,10738679953),(1108,981897978665754648),(1109,133603213492374),(1110,119861130412127),(1111,133603213525146),(1112,963883579619401744),(1113,963883581632667694),(1114,1080981572138434655),(1115,4612194984015663161404),(1116,120960976511003),(1117,11745444006),(1118,34760417766588171598618703),(1119,12550791334),(1120,15100756113),(1121,134702859387036),(1122,118210788769881),(1123,119311374598343),(1124,4169401061505165950993),(1125,118761685434451),(1126,1089973376754548886),(1127,131957301944492),(1128,1094498968963555482),(1129,32438814507037),(1130,1058466322915647686),(1131,1040455773166624934),(1132,1080957378722119729),(1133,133605831098555),(1134,133056142303399),(1135,1089997566144528534),(1136,6604483851631446155306),(1137,120409141239986),(1138,563012083009732682),(1139,247615514129579597174357114886),(1140,1026944424662892697),(1141,8375371313497647243314),(1142,36876296263881448235851818),(1143,134702725243050),(1144,10335928353),(1145,1040449725517127830),(1146,125908511481958),(1147,545000433077903385),(1148,4501550550020094935102),(1149,120960977207450),(1150,113809722359953),(1151,128107534688406),(1152,134156727894203),(1153,120407261945998),(1154,84672664223889),(1155,97315168149536),(1156,102815746965565),(1157,129207784571087),(1158,3579091739247462580241),(1159,8523413693231168807078),(1160,1067464173972308110),(1161,133606434889882),(1162,132506655146153),(1163,3579091737048439660576),(1164,4464548966684787212313),(1165,563003283695140889),(1166,837768498281513023),(1167,12550815914),(1168,968375636120100927),(1169,4612231017210325729309),(1170,35667112131297494145032214),(1171,8486475169637231820950),(1172,4612122919274195189789),(1173,74962330049164860238184511),(1174,1094503917571063974),(1175,4612217503662865891387),(1176,5719040153687721467986),(1177,14497276114),(1178,1094503917638443174),(1179,4464621033075656900678),(1180,13892796566),(1181,13893066902),(1182,1040450275608510671),(1183,120957017759892),(1184,1080977166776803345),(1185,10738688150),(1186,1310870),(1187,136905506832565),(1188,13892706350),(1189,101716571013289),(1190,121510666354899),(1191,6862972488833244708958),(1192,544969643799085081),(1193,136900875386926),(1194,36574359983911165934452806),(1195,842269349196808334),(1196,85768417288283),(1197,8264979100320718872634),(1198,8375353294700285845574),(1199,7785057475544413298758),(1200,37783433278372801751171101),(1201,436900847076179993),(1202,136905506963637),(1203,123705327009934),(1204,123706736050222),(1205,282281160255261575416230772770),(1206,15839617250),(1207,14429937839),(1208,1058466873409659034),(1209,4353949575832922734654),(1210,118209916559423),(1211,13960339658),(1212,120410617757883),(1213,1035929081311772840),(1214,1035929081513132206),(1215,4612122919274396909600),(1216,846779545692676239),(1217,127558852821161),(1218,136904701657257),(1219,810743601982406719),(1220,5050787989168223982341565134798911),(1221,133602676686911),(1222,4612217503663067455550),(1223,1062978718636040394),(1225,8560329705974331457736),(1228,4612231017211601076286),(1229,8855486620552901755047),(1230,9150679560628882538706),(1231,1089973376754548902),(1233,3468402267055859392541),(1235,4501537040870748700734),(1237,8966203116541158547657),(1241,12550668438),(1242,2312442308819152052944432278290450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc49580db0451 0x22ac01f898903e6 0x81406080bb0376 0x1dc03f81d7036e) (w 0x3dc114492b92ea 0x6ec06d857d03e6 0xc724bac07f03ae 0x24ac4ba80eb014a)) (q (w 0x814060803f0176 0x6dc03f807703ae 0x26cc0db89211302 0x6dc42681b700ee) (w 0x248605780ea840b 0x2132495c09b0421 0x740604975803a 0x25d4102498180ee))) (q (q (w 0xf5c36541b7836e 0x842102c9590c4e 0x256604b80bd003a 0x25fa4bac5770809) (w 0x814405497f85e6 0x262602081769017 0x5743e24991828a 0xada4cac20d0426)) (q (w 0x155c2df4997827e 0xff405889628b7f 0xc6c27549a186f6 0xc361868258934b) (w 0x1c924d4c0950779 0x11424d6c28904fe 0x1db40e949af88da 0xb6e2bd82da9363)))) (q (q (q (w 0x26ce253846704b1 0x194a4dbc2a105b9 0xdfc30049b9900e 0xdfc30549bb8cf6) (w 0xdec36b49bd86f2 0x181a4dec9bd0c2e 0x6c24dfc6ab0712 0x5da0d8c1bf09e2)) (q (w 0x13c6143846f09ae 0x26fe4de89bf0d71 0x1bf22dfc3cb0b7d 0xdec30849c1851e) (w 0xdec36a49c38da2 0x740ba49c58c2a 0x27260388944938f 0x1dd24e5c04b017d))) (q (q (w 0x271c0bc47758292 0x4ac0928178938f 0x1d5427882de939b 0x8426c817689e3) (w 0x12c3fd475590d6 0x273e130876a8ff7 0x202a4e8c261088d 0x1d724e9c3c5077a)) (q (w 0x33411d475d897e 0xd5406249d5842e 0x12be21b84ae818b 0x14224cdc4351335) (w 0xfd413d440d881a 0x16e621985b88a13 0x22f24b0c54912c1 0x14741ac48bd87ee))))) (q (q (q (q (w 0xfa61f983e886b3 0x1e224d9c4371365 0x1fe44ce47898aaa 0x26d612289b4933b) (w 0x140a0aac54d02a9 0x8b442b45038862 0x275e066892890af 0xeb24ecc3f50765)) (q (w 0xfbc20343ad87ea 0x27762a9848493b7 0x175a4efc22d02d5 0xfe41ad45d7885a) (w 0x278e116874493c3 0xc20fcc55103f1 0xfbc2024031845e 0xd661fa8358845f))) (q (q (w 0x1e221f9c3f31071 0xfbc2d14789897e 0x20e625c88568b47 0x2542476c4bd11d9) (w 0x145c40949e581a6 0x279e2a389a69027 0x39a155c51b0555 0x214427840e787ea)) (q (w 0x13c628e897287eb 0x144e3b4851309ed 0xef249bc4b5126d 0x9c43924973878a) (w 0x27ae150888a93d3 0x41a4f6c5771251 0xbac2fd400d801a 0xbac31141078d4e)))) (q (q (q (w 0x86c1cf49ef8bbe 0x27c60a481768437 0x27ce2bb857106c1 0x27d6219843712d9) (w 0x27de35382610de9 0xa6a4fcc1bd03a5 0x9439e429b8ad6 0x1f1601087c493f7)) (q (w 0x27f6228835308e5 0x24962bb85711249 0xe8a4e7c571139d 0x12c43949ff8096) (w 0x15d42b8877090e7 0x280627984268ee3 0x280e047831d1205 0x1a624f9c9f30d55))) (q (q (w 0x2762502c5ed05da 0x1143b249d98636 0x124404284b0940f 0x282e37481029413) (w 0x1cf2487c90f08a9 0x13cc1e14a0d854a 0x14243554a0f8852 0x1daa508c6d50d7a)) (q (w 0x140435d4a1384b6 0x6dc0e94a158d6e 0xa2e1458010942f 0x10ae0bc842b05bd) (w 0x1db250cc07503a5 0x13fc3ac4a1b835e 0x287e1bf8924943b 0x1ba437285010dd5)))))) (q (q (q (q (q (w 0x10cc0814a218206 0x28960d481029447 0x13aa1a3c3470a21 0xf3c36445118836) (w 0x4c43ca4a278c6e 0x28a60a388188f2b 0x14ba515c32d09e9 0xa9c4bc4a2d8442)) (q (w 0x8441128a24945f 0x6a41054a318426 0x26fc2024a338446 0xdbc13f8874946b) (w 0x244519487586d6 0x28240af84909467 0x4ae09589fc946f 0x25ca51cc11103a1))) (q (q (w 0x43c5124973862a 0x226a51dc1d303aa 0x15142734a3d80ee 0xa7c4a58a22947f) (w 0x79c0f58a229297 0xa4614889009483 0x290e010802510cd 0x176a522c40d0161)) (q (w 0x15f42b486170a02 0xf742fe832d0c2a 0x181c05888a90c32 0xf14522860507f2) (w 0x67c00f83c28ad3 0x291445485690132 0x14421545698162 0x291636e81028bb7)))) (q (q (q (w 0x1bb2523c22b03fd 0x12524c4c3097e 0x8ac3ae4a4b8ebe 0x1fce11587f2949b) (w 0x7fa527c8bd0ce5 0xe43514a518aaa 0x15442a6867494a7 0x1b5448c861494ab)) (q (w 0x1b3408149198162 0x296636d810294af 0xcb444488750779 0xa04144870a90eb) (w 0x2226115892e8513 0x1252497c22b03f9 0x28041094a5b8042 0x25e404e814b0932))) (q (q (w 0x286c29d89009403 0x297618284da9437 0x133e24884cf146d 0x4de115813703f5) (w 0x15e215fc2bf0961 0x2c42bc4a378456 0x131425f869e94bf 0x1e2624e878894c3)) (q (w 0x2c2531c1af09f1 0x1142e74a6581be 0x98426082d08b9f 0x221e07e888694cf) (w 0x1a52534c5570761 0xd42bc82c90e7a 0x15fc35a8839045a 0x297c21d8751051a))))) (q (q (q (q (w 0x144a164c43b0ea2 0xb223a8c76d12fa 0x11ec35d8547045a 0x141c29942c988fa) (w 0x3cc2e1858b08f7 0x2854299447d89ba 0x11f632086ad08fa 0x2fa41cc097114d)) (q (w 0x1d424bec071007e 0x1adc3a8c669035e 0x29ae35d85450a96 0x3ca536c0c312f9) (w 0x175c2d085310a02 0x29ac2bc45d78b12 0x10640b284c3045a 0x29be3b7843b0eae))) (q (q (w 0xb74215848b14b9 0x10ae182804902ee 0x13fc50a89010cd1 0x8e4299821914bb) (w 0x78443980c30d76 0x1ae421d875708ba 0x141c08c4a7182fa 0x28a433441198a02)) (q (w 0x28a635d82150432 0x15842b181530231 0x14b40a9855e94e7 0x169c2c1823901ea) (w 0xe0453983d30802 0xa9c24c4381870a 0x152c3548669028e 0xe021c2c6bb0a92)))) (q (q (q (w 0x1904356868114e2 0x28a435d86ab0d72 0x5f4537864f070a 0x1ad42bf84190d66) (w 0x8ac3fd86688703 0x193c0be83810803 0x14da1c0c6b514de 0x10ec3ab845d03c2)) (q (w 0xf442d3445d8d72 0x62408c85308b4f 0x1fd421e842b0bd2 0x10ec3ab86410d5a) (w 0x11740be86bb0d72 0x10f63598a6f0c9e 0xa4e29b89990525 0x1a5407982e70b3d))) (q (q (w 0x17a42af842b0a02 0x175c204818902a6 0xf4414981dd046a 0x117421e8a7307a6) (w 0x1d5c32086ad0d02 0x1aac3b786b90876 0xe1451486bb0afe 0x1acc0be8a6f0c9e)) (q (w 0x193c1c084010832 0x54e35a817d14de 0x17a433480d50bb1 0x6262678199028e) (w 0x28a411d80c310e5 0x1aac35984190312 0x54c35a86bb0afe 0x6263b7857882a7))))))) (q (q (q (q (q (q (w 0x54c21d841914d5 0x181c53685e8846b 0x8ec4f2829381aa 0xe062bf86ab0d72) (w 0x193c26182350af1 0x1dbc21d875702a6 0x133c3fd41538d6a 0x19a43278147046b)) (q (w 0x10640a9822b045a 0x133c40c41538d66 0x85410c8669028e 0x10ae045877e8803) (w 0x10f606180cd0c4a 0x17a431280450745 0x117606180d5019a 0x1dfc038801b12cd))) (q (q (w 0x30c26485810a6f 0x8ec11b81e30c0e 0x18922cfc1530d72 0x88433483238646) (w 0x167c10a86bb0432 0x1d5c23e459f8d66 0x21ca23ec6bb0d72 0x181c2c080e981d2)) (q (w 0x63c2f4847d03c6 0x62c0c681850c9e 0x10ec264845902fa 0x11f62cf81530d72) (w 0x282426781611031 0x28522cfc1470922 0x193a2ebc4ff1202 0x13242cf8873845a)))) (q (q (q (w 0x54c23e822b0cd2 0x25620a9c4190d66 0x8f410a86690186 0x1aec23ec237094a) (w 0x7f4041877e9453 0x30c27f84f70346 0x7f610c85d90abe 0x1d0633480710e81)) (q (w 0x7640f1860703fa 0x28a635d86b91452 0x8640fd81311311 0x13fc27b81a314ba) (w 0x1aec2a384590a66 0x78c074860694bb 0x5f40c785e914ba 0x1ae421d87571452))) (q (q (w 0x160435d849d0a8e 0x4d43a840e98992 0x3a432782c90906 0x1adc25d843b0832) (w 0x12742a386b90836 0x1742164c1530d76 0x8641c045d18192 0x27419747518d76)) (q (w 0x144c148876914bb 0x29ae33481af11b6 0x2344534a6d8ea2 0x172c35d4a6f8c4a) (w 0x1ad425d876f0eae 0xb2621d81530592 0x29aa52eca5d041d 0x1adc1648a718456))))) (q (q (q (q (w 0x54e20c81530836 0xb2635b88010fd9 0x1764149c0d30525 0xb22539c6bb0fdb) (w 0x12d435d857d0162 0x29d60a9857b0d6a 0x15ec058872d0d69 0x280253bc1530afa)) (q (w 0x15c07b8a09004a 0x29dc2a486a914f3 0x11f40ec843b14ea 0x29cc334859f0d76) (w 0x54c2bd857d0d56 0xcba53ac4190d66 0x240446d8a790a16 0x19a42cf8a751002))) (q (q (w 0x106423e81d914e6 0x15f4355857b0876 0x29d635981530d76 0x4da53bc0b11111) (w 0x16640648137836a 0x297a079c0f30b86 0x167c334854b096a 0x29d40c2864f0afa)) (q (w 0x54c35d857b0d6a 0x3ca0dac4190d66 0x152c11c81b50a36 0x10042cf845d0cd2) (w 0x29d40c2818b0c9e 0x106432086ad0d66 0x1ad435d857d0d56 0x297a079c1530af6)))) (q (q (q (w 0xea433441b58afa 0x8ec2ec821514bf 0x1aec2be86ab0526 0x3cc20d86b702a6) (w 0xf440dc850294eb 0x14bc2af823907a6 0x4e2281c49d0a8e 0x157c1e881b90ba2)) (q (w 0xbc42814139880e 0x1ab434082390272 0x117424e85470c82 0x206209cc1850c9e) (w 0x86433482f1828a 0x6143278139042a 0x3cc20d8a7502fa 0x15f435580b10a46))) (q (q (w 0x54c2bd86b50d76 0x42c0ae87ac81e7 0x142c0e887fb14ba 0x24040d788db1436) (w 0x106c35b8139835a 0x19a4327859f0d66 0x15ec079822b045a 0x2822079c41902a6)) (q (w 0x7742c5814f0292 0x190435684a5093e 0x10742e186b30832 0x1ae42bf86b501e6) (w 0xc20a9c6690afa 0x7640ee858b0266 0x193c25c84a5093e 0x19a42a5821902a6)))))) (q (q (q (q (q (w 0x10742e186410d5a 0x1ae42bf86b501e6 0x52c50441338afa 0x7840ee858b029e) (w 0x1acc20c86410d5a 0x15fc079841d0b86 0x5a20a7c57d0d72 0x4544fe810501de)) (q (w 0x8dc10e821f0b16 0x167c32784b9029e 0x1904356813303ea 0x166435986b10832) (w 0x1ad4079841d0b86 0x23ba077c57d0afe 0x24040d785130296 0x4ce1e486a8822b))) (q (q (w 0x25b20a7c3d30b4d 0x6b62af81538936 0x3bc1e9c7ed0d55 0x29bc2f4449f8cd2) (w 0x140e06180d5019a 0x854191c2210645 0x1ada2d3c5030476 0x174635c8515022a)) (q (w 0x3bc35585a7093d 0x61432740ef8d66 0x8e224fc6b50b3e 0x324327845d026e) (w 0x1aac35a81850316 0x1904356857d0af6 0x32610c854b0b32 0x193c09bc111138d)))) (q (q (q (w 0x3cc077817d0d62 0x5fc08c81ac8b33 0x32435c85990302 0x1904356854b0432) (w 0x10742e186b30832 0x5d2064c0ef01e6 0x165c32781470222 0x1aac35c85030b06)) (q (w 0x19a424f857f0af6 0x106432086ad0192 0x10742d086b30d62 0x326077817d01e6) (w 0x3cc077c1370d61 0x2c44d386b48233 0x4220d6c57d0af6 0x141c4b5441d8b82))) (q (q (w 0x62c0c6855f0a02 0x6b224fc547093a 0x7f450a45998a8e 0x151c20c81fd8abe) (w 0x78c303849d0432 0x129406485990d72 0x166424f86b88b3f 0x190435686b50b3e)) (q (w 0x19a410c80c901e6 0x10f621e85d8893f 0x16842cb81190c9d 0x1ab428085070212) (w 0x5f435c80f30c82 0x8e40ec8a388233 0x11dc2bc450788ba 0x1dbc06485470abe))))) (q (q (q (q (w 0x2794303843d0232 0x15ec2bf86ab0d72 0x4663348219093e 0x151c20c85d70abd) (w 0x127408c85990d72 0x15e221ec6b50192 0x4dc23bc64f097e 0x1aac281823b02fa)) (q (w 0x1ac421e857f0ede 0x464064854701e6 0x1de4088812a887b 0x10642eb412b826e) (w 0xf3416183fa893f 0x162413e85a91326 0x118420b844f0b16 0xdc419e845708be))) (q (q (w 0x30c11985350a66 0x15e42c083fd0832 0x151c2ae83c50966 0x1ae435a849d093e) (w 0x10f410e821f0b32 0x3cc35880c90232 0x8ce34086ad0c82 0x78c30380e512b1)) (q (w 0x1ae42c08233047a 0x85411086250b32 0x39608c843d0192 0x10643bc84d5026d) (w 0x3b2119c0f30d62 0x3b60b4816b0012 0x8442ae80950265 0x12fc076813108f2)))) (q (q (q (w 0x16242ca82330c9e 0x1aac23e81e10bae 0x190435680e50afe 0x166435c85470832) (w 0x87410f82210c4a 0x32408c843d042a 0x11439a40e581e6 0x6140c7864f0bd2)) (q (w 0x18942cc86b50b02 0x39406481190442 0x11a43974133887a 0x1dbc178847683c3) (w 0x854072817d0266 0x3242a38119087a 0x46622e823a81cb 0x157c26f81b912d5))) (q (q (w 0x4640c5818d0472 0x4ac2be86ab08ba 0x1ac420c86410d5a 0x1274072854701e6) (w 0x864099c0c90d6a 0xc29041b98cd2 0x294400484e300c6 0x148c3ae816903f6)) (q (w 0x151c07986410d02 0x61410c80e50ada 0x157a001c0c9026a 0xcf611b80098a4e) (w 0x193c0c280030d72 0x151c33482190372 0x32435a849d01ca 0x137c48086b68007)))))))) (q (q (q (q (q (q (q (w 0x8420dcc41909fe 0x1aa404a83bf0f2a 0x6e42ae83c50792 0x6e610a82210c4a) (w 0x151c2be86ab0232 0x1ad424e80e50ada 0x74208cc0030192 0x1de40888a250a7e)) (q (w 0x85440c813b130a 0x4ac08c817d0266 0x3cc35884190d5e 0x6e411d41198006) (w 0x151c2be86ab0a06 0x32424e80e50ada 0x46432781850006 0x2b428941198d6a))) (q (q (w 0x145435b8901035e 0x106400181190d72 0x764018400381ca 0x8642b68547046e) (w 0x23842894031826a 0x4d401885970366 0x106432086ad0432 0x4242d080c90a8e)) (q (w 0x1adc119864f01e6 0x3942bd86b90a2a 0x145435b8a6b0006 0x394001857b0d72) (w 0x255a001c6bb0832 0x744512804b012e 0x193c3bc81110a7e 0x1064357822d130a)))) (q (q (q (w 0x8ac33480f30d62 0x4ac32740318006 0x3cc3588419045a 0x2b626480310006) (w 0x135426985db121d 0x8b432787790222 0xc01880ad0d6a 0xe20c80f30d62)) (q (w 0x117435d84010475 0x1202018c57d0d56 0x444487804f108e 0x5144ca40ad8966) (w 0x279c09c88008193 0x2b435885d90cd2 0xc43598547093a 0x2c435586bb08ba))) (q (q (w 0x157a018c0030afa 0x25b424d8a29142a 0xc435c8401070a 0xf141dc86a8815b) (w 0x55418a83ab051a 0x28542bc81a711ca 0x1acc2a380e90d6e 0x12d43ab8003015a)) (q (w 0x1ae4264812b0d62 0x1aea018c6bb0062 0x4c418340ad8bb2 0x85411086250902) (w 0x1294334823701cb 0x4142d982c881d3 0x16242ca816901da 0x25421086a881db))))) (q (q (q (q (w 0x126416d828d0106 0x3b2079c57d0d56 0x3cc0988169022e 0x15f405886410d5a) (w 0x87c334862503b2 0x8ec2ec821d0442 0x15f4355829308fa 0x181a076c64f0972)) (q (w 0x152c11b81e303fa 0xb1a079c1530d72 0x1adc2a284e70346 0x3cc33485d7022a) (w 0x8dc0ec81e30c0e 0x3ce07686b90006 0x152c35b81150cd1 0x36c4ac41098a8a))) (q (q (w 0x88433481158c4a 0x3ce07982150432 0x1ae44b6849b0679 0x174433482190212) (w 0x3b42c080ed01e6 0x25c2076c0310992 0x3b435940f3812a 0x12742a3855e81db)) (q (w 0x1e2433485d701ca 0x12740da86b90006 0xc432784b90a8e 0x24431240e581da) (w 0x8ec10a82210422 0xc24081310213 0x2b4334849d0a8e 0x12e42be86ab0526)))) (q (q (q (w 0x45e4778512815b 0x19a40988901035e 0x12e400187890902 0x145435b849d0a8e) (w 0x193c07280ad0d72 0x422018c0ed0062 0xc435d40ad8a06 0x396027873e8063)) (q (w 0x744076c1d9046d 0x42650a84e70346 0x44408cc1490b25 0x12dc35886950267) (w 0xac209cc6b3096a 0x19a40a9c1af013a 0x15242a586b70d52 0x15f405885790a8a))) (q (q (w 0x44408486b682ab 0x8642a580030846 0x1c430341098d76 0x7640f181d5034f) (w 0x11642218105046e 0x86408481b38d62 0x1aec0aa86b90006 0xc540d1848c8213)) (q (w 0x39427284e7115a 0x108c08886b7142a 0x2dc39f40e58006 0x110c15881051156) (w 0x1ac42138459035e 0x1ae4001857901ca 0x1aa205bc6bb02aa 0x15142a486b702a6)))))) (q (q (q (q (q (w 0x1aec0848669016e 0x2de32786b30272 0xf5c35480f30c49 0x452072c3c50792) (w 0xc2079c2150442 0x69c0e940b7816e 0x8dc084c1d903c6 0x1adc50a84e70346)) (q (w 0x2c42be86b90006 0x86425c8579022b 0x108c0d941398d76 0x1aec00182190272) (w 0x15e4058857d0d72 0x3cc05841398972 0x1aec334811501e7 0x41407685b2822b))) (q (q (w 0x108c35884590886 0x4e433480f3022a 0x15e4058857d0d72 0x3b635d84b90006) (w 0x1adc35482ef0cd1 0x3b42a285490a96 0x278a076c0310d76 0x3b405b40f383b2)) (q (w 0x15f41e940b78d66 0x1adc28a86b901db 0x1aac2d386b2822b 0x45433486b90afa) (w 0x1d5a08ac6b70a2a 0x1acc08a842301da 0x8ec10a87be81db 0x3b43348139835e)))) (q (q (q (w 0x1d5c2be86ab0526 0x3b635981150846 0x1d5c28a84230d6d 0x3b435d41158d72) (w 0x3a205bc031016e 0x151c24e84b30006 0x3b6038889a81d3 0x3b432787890e81)) (q (w 0x3a40ec81e30c0e 0xc2a381ad0d72 0x2dc23a84250852 0x1ae2074c6bb0062) (w 0x117429386ab0afa 0x193c11d84a50abe 0xc24e87890432 0x54e33486bb0aca))) (q (q (w 0x1d0c10a85650679 0x2b435541558d72 0x120409881550afa 0x10a42598003093a) (w 0x54c35d856508ea 0xc601880b701d2 0x12dc34a804913e1 0x193c0c785e902fa)) (q (w 0x1aea056c031030a 0x1acc056857d14ee 0x19a40a38988816f 0x193c0be80b701d3) (w 0xc40c785e9030a 0x2b435940b78d66 0x54e02280bc815b 0x11644aa800d0885))))) (q (q (q (q (w 0x774006c5890b2a 0x1ae4056800c82ab 0x62c0c2818d016e 0x1ab432080030062) (w 0x2dc35c845908f6 0x1ab409b86b102aa 0x62c0be80030c82 0xc40c2864f031a)) (q (w 0x1aec05b80ad0d72 0x2b642189f0801b 0xa9c02080290b99 0xf5c35486250126) (w 0x126c3ba40b78792 0x5f410c80b70ac6 0x1594359818f0bd2 0x15f435586bb001a))) (q (q (w 0x3a401881850c9e 0x17a40c2864f02fa 0x2de3598031031e 0x2dc3ab81150255) (w 0x193c26486b3001a 0xbc2006c031030a 0x12cc44440b7842a 0x1141a8817681d3)) (q (w 0x193c0be8003093a 0xc40c785e9030a 0x1aec00685550966 0x76408885b2801b) (w 0x344c8866882ab 0x17a40c2864f02fa 0x1e7a006c031031e 0x5243d440318082)))) (q (q (q (w 0x6361538a008317 0x3435a857b0ea1 0x19a42818138834f 0x1ad42bf86ab034e) (w 0x52c1064139801a 0x8ec10a84e70346 0x15ec35c8a150006 0x1aec09c86b70a8a)) (q (w 0x1aac0d386690a06 0x4e600686b50afe 0x29b20d3c1a70cd1 0x1ad409c857b084a) (w 0x55423e41ad801a 0x11dc0d681a70d76 0x4e435985470ede 0x6b600686b50d76))) (q (q (w 0x51402787550425 0x151c00184e70346 0x1adc0d386bb0d66 0x1ad42bd86b9142a) (w 0x69e09c81ad001a 0x1dbc0d387d90d29 0x1aec09c86b30a8e 0x151c23b800d0d6a)) (q (w 0x1aec3b781390d66 0x1aca09cc00d0d6a 0x1fd20d3c17d0316 0x5f40d381ad826e) (w 0x12ec07741b38272 0x15e409c817d0366 0x1aec334854b0ede 0x242a077c00d0d6a))))))) (q (q (q (q (q (q (w 0x1a5421181b3860a 0x130c26286b30d62 0x193c0c185e9097e 0x15e400686b5036b) (w 0x1aec334854b0ede 0x3435a813901de 0x6942d885968373 0xf241e884e700ce)) (q (w 0x6e435b8a15073e 0x152c10c80ef0c9e 0xc32086ad0cd2 0x1ae435d857f0d56) (w 0x4e400686b50af6 0x1fd421180ac80cf 0x4e40be86b30316 0x1ac40aa823881df))) (q (q (w 0x19c28180ef0976 0x3435a857f0d56 0x3435a81b5016e 0x2de033813902fa) (w 0x3be00681890d69 0xa9c10984f30931 0x1524354809d145e 0x1aec359814b01de)) (q (w 0x1dbc2e580b700ce 0x2dc00686b50d76 0x19c0728560816f 0x1ae450a857f0d56) (w 0x2dc35b85450af6 0x1acc00686b50d76 0x39609c817d035a 0x17a434a830506e5)))) (q (q (q (w 0x3943278183098a 0x3435a86b30272 0x1aa44d4862481cb 0xf141e483d7062a) (w 0x1dbc072857881df 0x1aec05b86b70a8a 0x1aea072c00d0d6a 0x39403382150646)) (q (w 0x3bc1cf40e58d66 0x1ff432740ef89ca 0x15e425e84bf0d2a 0x2dc35b854501ca) (w 0x1dbc09c817d00ce 0x19e00686b50d76 0x19a42bf8a730d55 0x15ec35981150ba2))) (q (q (w 0x2de00686b500ce 0xa4c072c5270471 0x15ec35c857f0d56 0x4e600686b500ce) (w 0x193c0c181b30bd1 0x15ec3598115034e 0x2dc00686b500ce 0x1eb40d5850682ab)) (q (w 0x15fc355899703c2 0x1ae428a86b70eae 0x1ad4033857b022a 0x15942b04189801a) (w 0x25b42658992834b 0x160c2d2814f04ee 0x5540c4864f034a 0x1acc08a80b70272))))) (q (q (q (q (w 0x1aec32086ad0d02 0x15fc35582930eae 0x1ad42bd86b900ce 0x15ec1c040b7801a) (w 0x69208ac00d0d6a 0x4dc3ab40e581ca 0x15ec033811502fa 0x121208ac00d0d6a)) (q (w 0x193c09a81ff1172 0x15b40018669022a 0x1aa41e280b70aca 0x19c14980e50792) (w 0x15fc355857b0d72 0x2de00686b50d76 0x2dc0d78095085d 0xf241eb86a90c4a))) (q (q (w 0xa4c35d80e5078a 0x145435b857f0d56 0x1ad42bd86b900ce 0x86452f40b7801a) (w 0x145435b80b7042a 0x15ec35d86b900ce 0xac2006c00d0d6a 0x8ac33481af012e)) (q (w 0x19e006822d0c9e 0x8b43278111083d 0x109c11a40b7801a 0x19a40a38067016e) (w 0x34116864f0456 0x221c0a2894a80cf 0x44445585b300e2 0x8ac3348a71084a)))) (q (q (q (w 0x2de006822d0c9e 0x26a208ac07f058d 0x285407741399042 0x15ec35c80b70d6e) (w 0x19c2b8856b0006 0x3be006822b0cd2 0x1ad4033852f0d65 0x254387415581de)) (q (w 0xf241eb86a90c4a 0x3bc35a8155078a 0x3411586690006 0x2112077c0670d66) (w 0x28fc35881a30212 0x1adc2148a150256 0x15f435a86b9016e 0x19c07786ab0afe))) (q (q (w 0x15c4001822d0c9e 0x51448f4003801a 0x189404683ea80cf 0x3411586690442) (w 0x21cc35d8003042a 0x4344d74003801a 0x8641158238801b 0x129c14b8494816f)) (q (w 0x42604187d081df 0x4ae27e8769065d 0xb720aac2eb0bd1 0x15e20c4c7170f36) (w 0x6142ec41a58986 0x8641158834834f 0x210c010888a835b 0x53c2d241b38932)))))) (q (q (q (q (q (w 0x6e61268590836b 0x7862c785b70715 0x7f60ab815f0929 0x3c2106c30b0619) (w 0x8ac0ff81fb00c6 0x3c611585aa80c7 0x260a0fdc5150d6d 0xdc41f441ff825a)) (q (w 0x6f40e081d0843b 0x87e0388966837b 0x277a119c10b133d 0x140431c42358072) (w 0x1ffc376424d8c6a 0x152436142938ea6 0xbac3ea42c98a8e 0xb6e20283790d4a))) (q (q (w 0x1c12178c5450d8d 0x1b22183c5190a3a 0x1422185c7090792 0x244518430d80de) (w 0x84c0ac82288647 0x12fc278420f841e 0xd460278850867b 0xdce1e485490ac1)) (q (w 0x1be2178c54905e1 0x245a1c0c5470a8a 0xde42fc437786ee 0x1a8216dc2db080a) (w 0x1d821c2c4bd0966 0x1d821c5c63713de 0xe2c1eb8709020e 0xba42fa42db85b6)))) (q (q (q (w 0x1c1a1c5c9410bce 0xbc617886cb0a9e 0xeae26284c30d39 0x1a6c4c984c10db5) (w 0xf362198253086a 0x1a5a1e8c46d08a5 0x101420483c905d6 0xfee11685fe87a7)) (q (w 0x5e207ac1df01e9 0x8ba0efc1950216 0x60c11a44018796 0x131425c86a0846b) (w 0x10be15384948843 0x196221ec22d0ca5 0x1944326865f117a 0x114e1e489da8887))) (q (q (w 0x11762fd83c90bd5 0x117e31982210e05 0x188a230c1a3125d 0x21c311446991a6) (w 0x152c365446d8d2e 0x11e6087899e88ef 0x14c223dc9290c3d 0x752216c431085a)) (q (w 0x5b411e810503b2 0x120609889de88fb 0x123636383cb0c69 0x117a24fc379112d) (w 0x40a22fc2390e8a 0x152c33b44a5837e 0x155c23b44cb8e06 0x134e28a86a288ef))))) (q (q (q (q (w 0x13560f281ab1431 0x137e06680d50bbd 0x7ee18381fb0d71 0x1bf2183c3c90de9) (w 0xb2616486cb0aa6 0x1bc2273c0cd07e5 0x13fe40086b10a3a 0x2412281c22d0475)) (q (w 0x33431145078116 0x1bf41e486c28a43 0x144628e85108a4f 0x161a298c1610921) (w 0xc6441440898112 0x14ce26188f88633 0x269229fc51f0349 0x55c081455d8836))) (q (q (w 0x1e342aa8a448b13 0x163e2a686fc8b17 0x164633d81350df5 0x164e37d85530d91) (w 0x1c2431b877d0d91 0x19d22cac67b0df6 0x24a44f745978a96 0x19f22ccc409020e)) (q (w 0x1bda2cfc5550a8e 0x7522d0c677026a 0xa341e045a780e2 0x16a628d86ec8783) (w 0x1ec223bc4770f09 0x1c1a2d5c78d0a96 0x19e22d8c5510a96 0x16c62d8867d0a8a)))) (q (q (q (w 0x18022dbc5190d49 0x1a922e0c6090aae 0x1e1a2e1c6050712 0x1afc08145cb8aa6) (w 0x17461c4867a8b9b 0xbac2fc83890bb9 0x170e20284070b86 0x1922ebc5ef0205)) (q (w 0x1c222edc34102b6 0x18022f7c6190712 0xf5c35345d18ba2 0xf2408346418c46) (w 0x17ba356c409080a 0x1aea387c5c30792 0x1ab2397c61906f6 0x16dc34a470f8e1e))) (q (q (w 0x1aa428f86c08b6f 0x1aec28f86f48e83 0x1b2428c86a88e87 0x18dc28c86248e8b) (w 0x1a5c01c85ea8ea3 0x1ad428c87008ea7 0x1d8648984248ebb 0x19da2cbc59f0b2d)) (q (w 0x28323b7c6f70aaa 0x163c38347759086 0x225c37a43818702 0x167c2cb86fc8b1f) (w 0x1df640784948b3f 0xf4a3c2c3c907e5 0x1c3c22e86cb08b6 0x145c33d43d38b86))))))))) (q (q (q (q (q (q (q (q (w 0x145c378445b8ce6 0x146c38245c38a2a 0x1e1e28a85f88e1f 0x1e2633e81350df9) (w 0x1bca23cc0f908f1 0x15e42e1c5c30e1e 0x1e3628a87008e1f 0x1bba269c4d30d49)) (q (w 0x146c35147958a36 0x9bc1b6479b8d3a 0x1f5609a8a468f3f 0x170c3ecca490af1) (w 0x199c2ab86968fdb 0x1ffe4ad866a8feb 0x28ba400c9290c61 0xe04410c11d0576))) (q (q (w 0x15143d8482985e2 0x21163168102906b 0x1aca423c5170db5 0x25da439c6ed0a3e) (w 0xf5c4f748b98546 0xdec35a48e1820e 0x270c359490b8c26 0x1e9604587a4922f)) (q (w 0x24be377851f0d69 0x2506317851f0c49 0x252e300837b0cd1 0xc924aac08b0175) (w 0xfc208495b809a 0xbfe01f82fe92d7 0x248e30f89230cd5 0xb2a3e3c03f0f8d)))) (q (q (q (w 0x1fe443a42cb809a 0x1bea4b8c32d0132 0x1dc4a249778a2e 0x17e401c86a49307) (w 0x265652985f69313 0xafa097c12f0515 0x1dc50b416382c6 0xc60c880308517)) (q (w 0x2582100c22b0401 0x8ac52842bf8456 0x265e1fc8a6692c3 0xe822dfc3ef0b7d) (w 0x154c47643a181b2 0xa460d482908aa7 0x1c72476c3ef12fd 0x7044fc471d845a))) (q (q (w 0x1fce2aa87f292ff 0x5aa11ac4c50469 0x8b411b416b898a 0x9ee1f7827a933f) (w 0xb6a1f7c54d0a21 0x13c3aa42db87e2 0x14461fb85ca87e3 0x27522a6c8290b61)) (q (w 0x15c407245cb8456 0x1d5600f87ae81cb 0x2132414c0711469 0x56c08140b38166) (w 0x17a428c85f882b7 0x269e24e86d0934b 0x26a633982610ccd 0x26be2f185570bd5))))) (q (q (q (q (w 0x19a24e1c2610d49 0xf3c30f49bb9376 0xbb44cb49d58cd6 0x19f4297867493b7) (w 0x1acc1bf861093df 0x1f2e08587ca93f3 0x19b2500c11113f9 0x18a2334c66906f2)) (q (w 0x13043504a098f26 0x1bd2389c7130dde 0x1bc250bc6fd0556 0x1bd2514c6f90976) (w 0x1a6251ac6fd0976 0x1a9a51fc6cf0982 0x285c3834a518982 0x294e0278a0c942f))) (q (q (w 0x11ee33e847b0cd9 0x297636c83790d75 0x19ca52fc8f90de9 0x1b0a533c6750976) (w 0x1c22535c6c10976 0x145c51b4a6d8a8a 0x23b647685e294df 0x232a119c0f90465)) (q (w 0x1f6400248cb86e2 0x29ce3ec8a4a94e3 0xcb444687671339 0x294652886f48ecf) (w 0x29d633985570d81 0x29de33b84b50ce5 0x1eb4505837914ad 0x19b42a886d49417)))) (q (q (q (w 0x29ee2a8867694f3 0x1b5a334c6690cf5 0x144253ec6cf0a2e 0xe45264a7f810e) (w 0x2a0e08589c69503 0x1df6152877d0649 0x27c2542ca830205 0x78c4f149f18082)) (q (w 0x2a260698600950f 0x2a2e21282910a25 0x22aa546c1af1226 0xf92395c1af0e56) (w 0x57c4074a8f854e 0x13c0bb849505ba 0x1f3a548c149054a 0x1c44e54a9380e2))) (q (q (w 0x2a56116865c9397 0x30254bc3fd0b01 0x12c41f4a99807e 0x120624082129537) (w 0x17dc2f485090bd5 0x15e429489e2953b 0xde41b580028a53 0x68c1004a9f86e2)) (q (w 0x199a100c8a1026a 0x1c42fe446988d2 0x7f40d04aa18116 0x155c36241fd90a2) (w 0x69c3844aa38cee 0x232c1d74aa58cf6 0x152c38448cb880a 0x244c3824aa78cf6)))))) (q (q (q (q (q (w 0x164c2ab854f0cf6 0x20a406045938d92 0x552414c3fd009a 0x26fc34a8071120a) (w 0x20a4203840506f2 0x1c4075415587fa 0x5143e787b90b9e 0xd64026874a9053)) (q (w 0x102445e82e30c46 0x18bc312863506f2 0x8b419e474b8796 0x194436186a90d8e) (w 0x20a454681550e96 0xadc413415587fa 0x5540a582130422 0x193a0aaca8d084e))) (q (q (w 0x181a3a5c65f04f6 0x78c12d861506b2 0x2a74171871d05be 0x1bc4df874b0812) (w 0x1341d180c101ae 0x1932303c3a107fa 0xff411689b90a4a 0x1d2e06b877e8a4b)) (q (w 0x28cc3d6827b0f15 0x941a8819300de 0x1cf430387fb0182 0x5543a589bf009a) (w 0xd461fe8a97151a 0x14963ab852514e1 0x14940a28a9b0f9d 0x2a5c0aa83a106a2)))) (q (q (q (w 0xd443ba83d286a3 0x5543a583a1084e 0x17321a8ca97151a 0x1fec4288a330326) (w 0x1942292c1450096 0x17ac0f185250e3a 0xe843a583510c12 0x249a0aaca9702aa)) (q (w 0x9cc19982510686 0x1dc026872b0667 0x5560aa859b1126 0x121a8c0250e41) (w 0x64c08145258fda 0x84c0a38a8a8b9b 0x23e43604607835e 0x1dd603787cc8e43))) (q (q (w 0x124a414c8971469 0xa9402782dd0e1a 0x7742d244938292 0x292c524894e83bb) (w 0x86407245a582aa 0x1bd445ec3c90e1b 0x249e22d89058a2e 0x25d22d2c1550b4a)) (q (w 0x26341fe88930cd2 0x25d6533867d0792 0xde444b8a3514bd 0x224c00149b98456) (w 0x249c4ba89b91467 0x19ca2d2c1550b4a 0x1d7c525845b034a 0x6060c08062924f))))) (q (q (q (q (w 0x25d60aa875f1319 0x1a744dcc04d0b35 0xc4ba84c3098a 0x554525889706f2) (w 0x292c0d286f492eb 0x24144ba81550ebe 0x1252482c155124e 0xa940c5887909a2)) (q (w 0x65c54144d18292 0x52426780ac924f 0x133e1bc8a32815b 0x13440a485cf0d5a) (w 0x169654b85a5120a 0x1d622c7c4c30b1d 0x14041b982318462 0xdce11586790cfa))) (q (q (w 0x1b023acc8970cf9 0x14ce335822b0a66 0x1c86335822b0e41 0x29ac26084930d2d) (w 0x292c21386c10e42 0x5d2249ca970a66 0x692299c1970216 0x292c0d2c5170456)) (q (w 0x19aa390c6c10cd6 0x294c34b41a5834a 0x292c5378a6b0982 0x69633586c1034a) (w 0x29ac26084d10d2d 0x8ac39085790d82 0x1694360866b0a2e 0x11da0aaca9702aa)))) (q (q (q (w 0x5560aa82f1151a 0x169649580250f5d 0x1eba09cc3c50271 0x4e430e4905854e) (w 0x106c280829b0ac2 0x197c32d86630cb2 0x20fc3e74139845a 0x4e43d7801f004a)) (q (w 0x5542e185a5042a 0x28941e685788537 0x9449389570426 0x29c43d782a3003e) (w 0x5542e18a970536 0x242214dc155120a 0x25bc2cd8139003a 0x4e614d81550b86))) (q (q (w 0x16f452c429b8a4a 0x84c0d48957148a 0xefc4938145003e 0x4e414d8405078a) (w 0x6340aa85c3152e 0xf1442a413982aa 0x1acc1cf841b079b 0x297435886b7142a)) (q (w 0xa6c1f582151126 0xde40aa85c307fa 0x4e60aa818d0272 0x6d214dc06f139d) (w 0x19cc37a85d90b06 0x222c34e41b58c86 0x15e421b84c3098a 0x1fb41538843091e))))))) (q (q (q (q (q (q (w 0x4e43af8a4b084e 0x20ba292c1550b86 0x106c1e685010462 0x19e433e86750a02) (w 0x1a7a118c22b0ce6 0xf3625d84c10546 0x1bb425e82a30d39 0x10141e283bf079a)) (q (w 0x199a118c2310af2 0x8c21e6c6730982 0x5542e18139151e 0x5da09cc525099e) (w 0x9840da4231920e 0x29220dac2410006 0x133e525894f054e 0xa8c3e6829b0ccd))) (q (q (w 0xd7a14dc22b0ce6 0x133c00187570eea 0x1d5c546800306f2 0xef41df8315065a) (w 0x1bd21dec1550272 0x133e22d85170e1a 0xde4001832d1265 0x55409c840506e2)) (q (w 0xf9209cc3bd078a 0x4742d843bd86f2 0x28bc1c045018702 0x14960aa81390b62) (w 0x140429283b5062d 0x55409c83810b62 0x2a342cf4317884e 0x226409cc3170272)))) (q (q (q (w 0x1cc16c450182aa 0x27dc2a589a885b3 0xc15383bc8a4b 0xc5c0aa8501065a) (w 0x55604b81398272 0x2a7c18bc0770005 0xe043ec43bd86f2 0x170c0aa875f1496)) (q (w 0xdcc44b8a168a03 0x5560aa83810926 0xfc41b9c0770665 0x4e40aa83790006) (w 0x1e220aaca970a02 0x1fac52381351002 0x21aa23dc3fd08f6 0x173c204859905c6))) (q (q (w 0x84049847b1496 0x2640aa447b8106 0x210409c41558272 0x1a7a0aac155084e) (w 0x1cf2249c4bb0982 0x45a280c0230036 0x4e40d789010042 0x1bd208bc42502aa)) (q (w 0x1d3c539453f8a7e 0x140435645618ebe 0xde42b080210b9e 0x2a5c3ab81a50006) (w 0x69608b874f0272 0x8022b0c1170ac1 0x116c28b86ed00ee 0x69409c80830ac2))))) (q (q (q (q (w 0x80608b874f1496 0x158648e81ab0515 0x1d3c2bc882914d5 0x133c18386c08b07) (w 0x13542f743078a2e 0xf2446544cf8f62 0x16642ec866a8b33 0x15842c184cf00ee)) (q (w 0x249c0bb884902fa 0x4e4041801b0042 0x80418381a50e9e 0x45e08b8a9702aa) (w 0x167c001837908f5 0x2a5c08b8139013a 0x55421281170ece 0x3e414f8056822f))) (q (q (w 0x2443df880d0452 0x6960d780230042 0x11dc39088970a7d 0x1d7c525800306f2) (w 0x55408b8139034a 0x11dc2c785788403 0x1dc27988a0853f 0x1c8414f8841077a)) (q (w 0x1d7c525830708ee 0x55408b8201034a 0x841ed42018272 0x80414fc0230036) (w 0x80608b8a970272 0xee41bb81b512bd 0x10141e28641085a 0x1a9a0dac00306f2)))) (q (q (q (w 0x28340da43078a96 0x13344db41b58eae 0xfb4128834b090e 0x129c0da832d0772) (w 0x6c0108093092a 0x6943af8a4b0046 0x45c54b813907fa 0x45c14f820102aa)) (q (w 0x177208bca970272 0x229c09cc0d501a6 0x30c05d80c300e2 0x2a820d2c11702ab) (w 0x2fc06681b581a6 0x69408b80c30036 0x8b42c9870e822f 0x45c37986610986))) (q (q (w 0x8062ec8708834b 0x60c0d28a8d0cf6 0x45c33081550bf2 0x26fc1e58962834b) (w 0x3742cd86370c2e 0x694453803f0742 0x69608b86c907fa 0x1c44df88970e11)) (q (w 0xff40d288930f9a 0x69608b86c902aa 0xd2e2d289811255 0x270a1bbca6d0e09) (w 0x15e21dcc3610546 0x1984261822d06ee 0xdde08b86f30b86 0x8021dec07710e9)))))) (q (q (q (q (q (w 0x19ec0aa85f90306 0xee41f24201822e 0x37406089bf00de 0x1ae410088a7007e) (w 0xddc54683bd0eae 0x1bcc37483fd0cc2 0x80608b81a502aa 0x99c12f831f0631)) (q (w 0x1014157836106be 0x1a4432387050812 0x1ae43ab86f30dce 0x1f3403889bf00de) (w 0x15e212fc89307fa 0xa8c14d854b0926 0xf9433d8709054e 0x1c44df825f0c0e))) (q (q (w 0x224c3e687570d72 0x45c37983fd0402 0x16320aac1a502aa 0x78c38e41a5860a) (w 0x97e0d7875a8403 0x277a062c0c50005 0xfdc35042678b42 0xfdc2f5429b8d8a)) (q (w 0x1c2431d867a855f 0x201405843198bf2 0xdde04c8938863f 0x1a74302845911ed) (w 0x15f400183f90d4a 0xee645a80b10ade 0x1dfa1dec1450425 0xc7c1dc8a650132)))) (q (q (q (w 0x2c42be87668773 0x21bc441893287b7 0x1fe405883db084a 0x3121dcc3b9065a) (w 0x2ba1edc3b900ee 0xca443143f780da 0x166a216c2f50f2e 0xee4062804d10d6)) (q (w 0x116420a80b088b3 0x11661ed804d017e 0x30c45488d90529 0x2fc4b387650042) (w 0x2c42be88a50b36 0x37c39488a888f7 0x6c42e80bb0186 0x229423d803f0096))) (q (q (w 0x31405885770afa 0xee61dc845907b6 0xcc21edc09d0f5d 0x2c41e183bf07b2) (w 0x116604c87b687b3 0x30214ac2950c09 0xc7603b8099063a 0xee404c82a307b1)) (q (w 0x11ec03b837688f7 0xfe414a86a488f7 0x1c4061818f0006 0x22c445a80c1017a) (w 0x11ec05880991182 0xa5400f83d8852b 0x71214ac3b90132 0xd2c41380f7110e))))) (q (q (q (q (w 0x36c44988df1142 0x1dc04c80bb01be 0x15f41dc80b1052a 0x85428141c58162) (w 0x11ee0e280c4852b 0x8c46f841510f1 0x1342cd884d017e 0xee4058847b00ee)) (q (w 0x11ec1b988ac88f7 0x2c42bf83b9038a 0x1a942018666838b 0xee600183f90d4e) (w 0x312201c09d077d 0xf8c45840c5863e 0x30c06f80e10c0a 0xc7e1fc88b50162))) (q (q (w 0xc7c456809911f5 0xee40d78480863f 0xd400f856907b2 0x67c3bf88b310ba) (w 0x103c04c88c10f72 0xc1fc86a5063e 0x22b405885730afa 0x316058857f018a)) (q (w 0x71606287d70389 0x2ec207831d0189 0x31405880770132 0x1c8c15785e6863f) (w 0x78c061829b01c2 0x15f445280df1152 0x71605881c5063e 0x260a14dc1610451)))) (q (q (q (w 0x1f020e2c0c5038a 0xabe42681af012e 0x1054058857f0389 0x3140588077128a) (w 0x31615183da8163 0x177a0e2c0cb0bb9 0x17f218fc0c7019e 0x33c30941c5838a)) (q (w 0x28b433e43b98bea 0xf6630f86750cee 0x25aa1f1c57f0dc1 0x1b8412c43f981c2) (w 0x1206153873288f7 0x123a243c215133d 0x712249c433086e 0x31c30f41c5863e))) (q (q (w 0x2c42bc431f8c02 0xe1425b86f6899b 0x5ae09a816a899f 0x14fe35285170d39) (w 0x158634c80d50bcd 0x189a288c0830a21 0x268a2b4c609018e 0x2c4444456f8162)) (q (w 0x101605884048ae7 0x24322bbc1350469 0x33c2f645798162 0xe8409cc1390c16) (w 0x10ae06b842a8b07 0x163636184bd0d2d 0x102a231c46306d5 0x30c4c1440b8162)))))))) (q (q (q (q (q (q (q (w 0x164e07089828b1f 0x1a7a2ccc0db12a9 0x28da1c2c385099e 0x10cc28944cf8162) (w 0x12c13145bd8202 0x17be0f68a1884c7 0x1b4a203c0b1080d 0x145c3774607934e)) (q (w 0x85c28b86368c83 0x2c41d746438fde 0x191e4bb86ec875f 0x1b42356ca7f0c51) (w 0x1c02358c699097a 0x7d432146418c82 0x190e2ab84ce83eb 0x189a35cc8470dd1))) (q (q (w 0x1ab434c46ed819a 0x8a2356c6d10d7a 0x14f2386c0c9037a 0x2c4498453d845a) (w 0x1c8651686768e1f 0x4da391c5790cd9 0x2c41e941998332 0x118e058846287a7)) (q (w 0xf423adc08d1039 0x181c36c410d821a 0x45e058811687a3 0x8e40be82151031) (w 0x148434c4607847a 0x18cc06686d28a43 0x1a9c25e86fc8ecb 0xd6e058835a8ecf)))) (q (q (q (w 0xec2204c0b10811 0x2c41b043b18162 0xd8e058836286c3 0xeca1afc0b106bd) (w 0x2c41ae43b38162 0xb3e05882ce86bb 0xb32168c0b105a1 0x2c416942cd8162)) (q (w 0x1dd605888c885a7 0xda3c4c0b11331 0x2c41f040378162 0x172605885c887c3) (w 0x12078c0b101e1 0x2c44eb40058162 0x1ede05889e68f5f 0x13c2155c0b10555))) (q (q (w 0x2c452544f18162 0x1f5e0588a688f83 0xcf2074c0b101d1 0x2c447c433d8162) (w 0x1cb6058872c8fb3 0x14a23f6c0b11251 0x2c41f245298162 0x2c6058815487cb)) (q (w 0x120aac0830765 0xf3c2b747ef82ee 0x200612d83608ff3 0xd8a3fcc28f0ff1) (w 0x9841b04805862a 0x20a601a89969033 0x40a417c57b0dfd 0x1b520cac191032a))))) (q (q (q (q (w 0x2dc33c483f8afa 0x21263ba86d4908f 0x15e242ac3f30d45 0x4dc002485d8792) (w 0x218e11d853d02fa 0x197a437c5d90e0d 0x33c30a487593c6 0x15c40ec81ed047a)) (q (w 0x26540b64883831e 0x75444d81050cbe 0x15b42b8818f1106 0x260c0fd416d8bee) (w 0x15fc37f48838afa 0x222244cc18f1113 0x17dc503865f030a 0x15f40fd80771132))) (q (q (w 0x37c39486149133 0x15c444c88830186 0x10a2441c57d0e0a 0x289409381ff0f96) (w 0x44444d81d7110e 0xce41ab89b483ff 0xd5e2bd81fa8673 0x101a3e5c3c90e0d)) (q (w 0xd1a172c2e5078e 0x6fe0e9836b037e 0x13fa1a3c2e3080d 0x1f421e3c13700ee) (w 0x224a43dc05110f6 0xf1c43d83330132 0x18d21e3c13709fe 0x166c33c808b0b96)))) (q (q (q (w 0x226c0b884ff109a 0x5f444186d503aa 0x68402a80bc82e3 0x34487887908ca) (w 0x55c01080250ef2 0x12c20f817b0852 0x5c403b84ff0222 0x23fc237400d878e)) (q (w 0x4ec48d867882af 0x1e2c0ec88830daa 0x7b430a81eb03ce 0x211a0b8c707001a) (w 0x7b430a80d303b2 0x1c1c00688830daa 0x25604a8a30878f 0x34c0b88607078d))) (q (q (w 0x340ec81ed0c2a 0x3644186d50ae2 0x342e18a3d03f5 0x17dc06a823c82e3) (w 0x49c0dd878b0322 0x5c40ec807703ae 0x1b542b8817502fa 0x170c08881fb1106)) (q (w 0x7fc2ea4171801a 0x4440ea86e503d2 0x17520ffc00d0b86 0x5c40ff878b0276) (w 0x4440ea81d70376 0x7ec03b800d0b86 0xb8c204400d801a 0x34c03886148277)))))) (q (q (q (q (q (w 0x12320b8c8830daa 0xfc35188170742 0x10142fb82e305d2 0x220c36a87750812) (w 0x1adc4e2817103ff 0x20bc038888300ee 0x3d20b8c07703f6 0xe0c0dc40f583b6)) (q (w 0x15ec38241b98712 0x13fc026884c83b7 0x78c0c1899e8707 0x207406c86150bee) (w 0xf5c04c86350176 0x86445e80e50d8e 0x3432f88830daa 0x19e42bd870502e2))) (q (q (w 0x36405d43c78e0e 0x3940ed4465811a 0x220c36a822107ae 0x15c43948704891b) (w 0x17dc0c1875b0c2a 0x1c1c246863508ca 0x3432f8171078e 0x21221abc3570af6)) (q (w 0xf1e1ab86ff1106 0x28ec33c86550e0d 0x1b5437289c503da 0x5c4006865f1106) (w 0x12363cf86b688cb 0x5c41e3837108ca 0x24ec0b888cc878f 0x5c444189c503da)))) (q (q (q (w 0x3f43ba8371091a 0x5c444186d5078e 0xf1e1ab85f70dfe 0x15b42b885290811) (w 0x5c40b644658aca 0xbcc2328705078e 0x1bfc44186d50bee 0x5b6006865f06ae)) (q (w 0x7fe1ab81ff0dfd 0xe1c0dc83d507e5 0x36406e86350c2a 0x1a3c3718355128a) (w 0x7fc0b6843b02e2 0xd5c37f88830daa 0x3744a1877e8373 0x220c0dc86b7138a))) (q (q (w 0x6e60ff816d02e2 0x1e7c35b88fd1389 0x7fc1b881b90d46 0x5b60b8888302da) (w 0x340b8838311bd 0x6fc2a141b982da 0xa044cd81d4837f 0x197c079836d037e)) (q (w 0x5b427f85c30dfe 0x36006817106ae 0xba400683710811 0xd5c37f81b90d46) (w 0x17da006c8830daa 0x35430a86350a0e 0x5c400680d3019a 0x1332006c8830daa))))) (q (q (q (q (w 0x5c637f816d8972 0x17da0dcc00d0999 0x33406a86350742 0xd5e006816c83ff) (w 0x14aa1c1c04b0e31 0x15cc3834387812e 0x1d2a1e3c679001a 0x342678679011a)) (q (w 0x32c31a83dd05e2 0x1a8c25b81ff0daa 0x17dc2bf86ff081a 0x30c4be81ff0daa) (w 0xb0406182fe87ab 0xf54061841711d2 0xb40ff86d50dca 0x30c1ea841711d2))) (q (q (w 0xb060ff86d50dca 0xfc02c807d017d 0x30c20b82c102c6 0x7fc36a83d50afe) (w 0x133408e82f080b3 0x197c2b9822d0cf2 0x3425684b10062 0x25c33c407d8e0e)) (q (w 0x1be43db82c18456 0x8c2dc80210932 0x1c1c006807d1182 0xc0c35184b70612) (w 0xf542bf86ff00b2 0x1f1202cc1ff0daa 0x18d203ec00502fa 0x1642fb80cb0e96)))) (q (q (q (w 0x17dc06586350116 0xe8431a405980b2 0x185406785f7018e 0x8b4266405980b2) (w 0xc2606e82f883ff 0x14f21eac9e30dfd 0xed4040440d8442 0x105e25c81fe876b)) (q (w 0x9fe142827f11a9 0xd7a142c03505a5 0xc6c1b142d38ae2 0x12361bf836088cb) (w 0xb42256c06f06c5 0xf74114450785da 0x20ac0b9452987d6 0x4c420c855282e7))) (q (q (w 0x21444ab81028a57 0x26c3aa4573828a 0xc4e02a83128b73 0x27ea2a7c54f0999) (w 0x27ea027c14d009e 0x941ed45cb803a 0x1be60c185f88c0f 0x53238cc7790009)) (q (w 0x39c33546078c0e 0x12ec36847298cf2 0x8ac2a884cc8f17 0x264c13e844e8aa3) (w 0x3e407e819a84fb 0xbce17984068337 0xec20c3c4b9030d 0x12fc26643b18106))))))) (q (q (q (q (q (w 0x1f8240ec547102f 0xf2c2b7482b831e 0x8642a58562908f 0x21ee473835a9093) (w 0x22ea441c127138d 0x5143e78067039e 0x221e03b87a280cf 0x101244cc51b0019)) (q (w 0x12fc26748a586f2 0xa940a48498899f 0x6ce15081b29153 0xfa2167c4b7059d) (w 0x52c40a48ad81a6 0x22c61bc8408902b 0x7960f281a903a5 0x20ce1df88330785))) (q (q (w 0x6a429985cd02e9 0x22ce38d84cc8a67 0x1a7c34e855d0d29 0x13fc17886970d46) (w 0x22d61bd89ce8abb 0x17723fbc7f70d9d 0x25cc1af48bb86f6 0x147400648c9880a)) (q (w 0x119613084649197 0x1942299c1450a65 0x233632f864f0a12 0x1fa640c87e906bd) (w 0xfec21e822d06f9 0x7fa40cc4cd06fb 0x13fc2bd829305e2 0x1fc246cc077035e)))) (q (q (q (w 0xa4c0ff48e7809a 0xbc446684ff0af6 0x1bc0e788e700ee 0x242c36948cd835e) (w 0x193c1bd895291d3 0x1dc46688d90bfe 0x23360e788e700e2 0x1acc35d8a2d0c49)) (q (w 0x232c1b047db8fb6 0xcf44e248d98fb6 0x245c1be80050fb6 0x6741d0880b11b2) (w 0xbc01580ea833b 0x3ac0ce805a8057 0xbe04b812f017a 0x50404b84351461))) (q (q (w 0xac01382d5005e 0x10d408181410afa 0x1154228898504b6 0x2f447388cd0876) (w 0x73c03781a9009a 0x25c03880770af6 0xa015c1af0852 0x206427f855d0fd2)) (q (w 0x10a4178890f09fe 0x1c403b806f070a 0x6bc0e7857b0056 0xae0e788bf0346) (w 0x1972017c1ff0cbd 0x15f4015412f83fe 0x6761be827a8057 0x15f432780050ca6))))) (q (q (q (q (w 0xa19ec65f0ca2 0xbc420b855d9196 0x2034407433d867a 0x10844ad82a5092a) (w 0x1ad432e88cb025e 0x20540a582f1067a 0x1bc0d7802b083e 0x1c403b857b039e)) (q (w 0xe0446581fe8057 0x15ec06283850006 0x1dc0d7802b120a 0x22d432c412f812e) (w 0x194c00285ff0c9a 0x15f4001817b121e 0x80c3aa80c5025e 0xac48285a50852))) (q (q (w 0x6bc03b8071012e 0x1b4a015c1cf00de 0x1b4a097c38b140a 0x8842ef41ff8972) (w 0xe2e1be8404867b 0x1332248c1470921 0x145c39645a58a2a 0x19cc2a586f48eab)) (q (w 0x1dd63ba85fa8fb7 0x19aa3f4c7130999 0x155c35e480f91da 0x202c356866c9033) (w 0x22d611283a88d5b 0x18da465c1af0255 0x61411186330af6 0x854087823b0206)))) (q (q (q (w 0x23660f48102919b 0x23b609088250205 0x19b247bc94b0809 0x15ec33b48f98afa) (w 0x23f6088890e91f7 0x19221e8c3d10905 0x24e2241c22b012e 0x1c28448ff80e2)) (q (w 0x6760ce843c800f 0x674186837f12d1 0x192426e80c50ca2 0x193c03785ff0456) (w 0xdf43b5419d80ee 0xb8420a825b087a 0x22bc012857106a2 0x193c05e819d0cbe))) (q (q (w 0x19240378077009a 0x120c47f89390456 0xc36116819d8c9a 0x82e105884f0341) (w 0x13f44ab80e70cf1 0x15fc0e781a10006 0x21440bd832f084a 0xd44128826b0f52)) (w 0x8ac03b80230fce 0x1cdc43c828d00a2 0xe7874e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1753174),(2,11677450286),(3,614070852001862865070195941398),(4,37783433413512129942093881),(5,15772385499),(6,16241320050),(21,136901748482199),(23,8929007825088714522734),(24,11745468561),(27,463914747386011655),(30,53199119357155448965939336),(33,6604483882421463040082),(39,70730646913613845308473515),(43,8966153550553823953064),(44,16241279009),(48,133055538471123),(49,2474736252199820223822533220450344),(50,1094504467595583690),(51,1532079),(52,27808651428791457931272211),(53,1013422079767593006),(57,1085492868750647503),(62,85216312303662),(63,12416393279),(64,1080993118353596618),(66,129207784546474),(68,122407096840672632358789126),(74,8412701688745696755869),(81,9135411188751258165245873797788206449078548275226),(84,66498742218954119836795020),(85,8966198612941531087050),(86,15772434607),(88,136354878144609),(89,118210050662555),(91,68723436617760),(98,1089991520709894331),(100,102816284008621),(114,4612231019409416093728),(115,38884482933915235619205544575654125631),(116,563014832191529019),(118,127005942472857),(119,1085496716705767594),(120,63229301415995),(121,101712409255968),(122,14905419602859089215513),(131,927820696397815889),(132,113811198754843),(134,1121523314097250473),(138,11946631231),(139,136354877874273),(140,129206509232294),(142,129207382007995),(145,109962371203209),(148,126458401571015),(149,1094498968896454834),(151,1080987069696835665),(153,129208120107183),(155,15503589551),(156,123155504037921),(157,114905475383328),(167,122408351372412926619615298),(168,279256165400182801),(169,96218006110353),(170,698125018559299658),(171,8855486620552029077654),(173,1067478468093370536),(177,16108069005),(181,32341680539510592244146190),(182,549504033309048879),(184,73148867073344479030657071),(185,57128349699393020943892622),(192,20273039378020927273554194891043864618),(195,4169243409676329164814),(196,72543814313632103021019278),(197,129206509240495),(198,129208053096635),(202,1026919682966675601),(204,132506654728337),(205,131953543487662),(206,95662746624046),(207,123709890445454),(210,132505849684113),(211,563012079788089376),(214,101713214660640),(216,134704335896755),(217,1058471271926030543),(218,698140961880154140),(219,14429921343),(220,1089938187684266046),(222,12685058214),(223,75264561540096216784109718),(226,85772108693537),(237,133057081180274),(238,122105972343534686463975458),(239,96218610016398),(240,2434136767347830231678982132613144),(242,102816485154966),(250,9150620974244126236731),(252,2393609092689340831520927024373787),(253,136355683942519),(254,594282250702166730546974163086),(255,1080987063321100335),(256,544961395582771217),(258,119857237205085),(260,1067478470241165512),(261,39880633124903514459722945253778522254),(262,1085492868750647441),(263,842272098311438490),(269,4612231017210392829981),(270,977343248056573984),(271,15100747918),(279,436899747497443360),(280,6457126115808710713376),(281,1089973376754507945),(282,43433863757841),(294,1089956879851757596),(302,133603280773274),(303,1094501716333125801),(305,96217804783761),(306,4612208499212188868637),(307,594281947880123246812879773710),(313,1035946125889749142),(317,4243188036150737166358),(318,8560329705974331482318),(319,1058466323519627465),(321,109412682498185),(322,644075225155715142),(324,1094502817254269129),(325,14429863999),(328,1094498966815809690),(329,131957100691567),(330,103907070435360),(333,130304812941468),(335,132506923163803),(341,63229100089406),(342,1058466323519676623),(343,16309215419),(344,1058448728716075162),(346,1044962122311327951),(347,1085496717980573866),(349,133055739773139),(351,562999985160208413),(352,133051309768767),(354,74962366992199753001500882),(355,12349489305),(356,15705260155),(357,1040456872678252694),(358,360331405865566222),(359,508950743660183566),(360,495439944778039310),(361,396364601467854870),(364,8892357580805170086086),(365,74961001577306090384318496),(370,436899196936232992),(375,133606435152059),(376,16242131067),(377,508960090381090833),(380,10738671758),(382,113810192122001),(383,13624410257),(387,113257952690235),(388,10268844174),(389,1117012562409168989),(390,11677581375),(392,8855495625552529318092),(393,72543814259587258091184289),(395,1237078),(396,9150422809263519162400),(398,14765744343),(399,837755302798901281),(400,1085496717980950733),(401,1026923530787553437),(402,129206576603278),(409,8929260079450915717270),(411,13893157024),(412,294664187425529203101050404882),(413,129207784669403),(414,702640715096104976),(416,1094503917571096746),(419,114905475416096),(421,1089991518964899994),(424,13960339627),(425,127008761258150),(427,8928773633509708775471),(428,517963990832963654),(429,531473140380483654),(430,396364601467912214),(431,531473140380483606),(432,531473140380385302),(433,531472590289027094),(434,8486479672687237652682),(441,1089997568292348110),(442,4612235510914348630090),(443,14698537110),(446,8265105211009849303103),(448,16242262139),(449,132502896615594),(450,131957100494959),(451,15772115122),(453,554661821551351283942427189280),(454,614091710584585833374241325254),(457,9150688574425945243852),(461,1026940026482163865),(463,563016481593065532),(464,1286289),(465,10738704526),(466,123709487784078),(468,16308994235),(469,126457662529583),(470,4501419935184466886730),(471,549489738181656602),(472,698125018626482250),(473,549489187821797402),(474,8855495625552663634131),(476,1080947483117223969),(478,102816284008602),(480,990912328638873675),(483,133053390143598),(486,1035941176476033082),(488,4868357728519133859144001338818602),(489,74961444524348241982791712),(490,8929305058261913165856),(492,8855491099958440591418),(493,1089991520709853371),(495,1026942225773822109),(496,65289927052778483911098447),(497,15369773168),(498,8080583716078418067488),(500,508960090113040416),(501,103366643802266),(503,4243233078744013488178),(504,132505044115611),(505,508960090381475872),(506,70428415458710187276583054),(507,544757697290793402271590973580),(508,15101288593),(509,95667712679960),(511,73451135912689123112706255),(512,436899197539844125),(513,120960977551547),(514,53332488683552),(515,53332488618016),(516,53332220182560),(517,4612167954171159003215),(518,563012078982660125),(520,14698152078),(523,67078129066031),(526,222109000056931),(527,15772016806),(528,131955220668463),(530,15705358563),(531,16242229475),(532,16242262243),(533,1286297),(534,73450656270314461604733078),(535,129758144454826),(542,123156980039743),(544,508939747201507360),(545,599232500292460147552742465582),(546,118211393167510),(547,35667554925223303646330918),(553,563003285842821152),(556,14765744335),(557,1117019163908300858),(558,981863890114289680),(559,8855139751011073515552),(560,806211407535628314),(561,65289927034748691030958154),(562,35667554893689309088047126),(564,7600896313666168029216),(566,8043708243427744768027),(567,1080992019110232232),(568,9150634525731381903510),(569,1117024664621220008),(571,14631256187),(572,1089998115900424361),(573,1080980472493310064),(574,45338776798494378483253262),(575,1085496717980852429),(576,1094503916833038551),(579,103907607314479),(582,4464643538427194843158),(584,1062978719843836079),(585,15772459210),(591,4612231007314721300512),(594,1103507265045233832),(597,97318121816214),(598,680108420758126662),(599,130307833176236),(600,131957301805228),(611,436896997979717657),(613,131953878589552),(614,67078129041470),(615,549504032906371119),(616,132506923425967),(617,1117025762320244814),(618,133605092663449),(623,85771571437601),(627,508960090381475869),(632,517974437468495934),(639,133056343752823),(640,126458200187035),(641,32988570443808),(642,1089992070801309908),(643,4169459600052776476686),(647,563003285842837578),(648,698116772289273935),(649,1117026313418735794),(656,1008919576698273825),(658,8486430117692468551751),(659,1053962166686457949),(660,557139818910471008349402267802),(661,1022411130838671439),(663,563012083009683516),(664,1058470169930997930),(665,8892357567059395469478),(667,15100805273),(670,62126433886240),(671,1117019165250478158),(678,16242098299),(679,531487985331036222),(680,64878904459323),(681,481939042305957930),(686,16242098295),(688,1008919575892967457),(692,981870490875019297),(695,414381198463688733),(697,8412557569709665632398),(699,481928594797748241),(700,436899746691678225),(705,123155839647777),(706,1026941125456511118),(707,1823994135250616326),(708,1026919682966642856),(709,8633913994994351669371),(710,1053962173397459034),(711,1761313),(712,9150639005135377129515),(713,15101255825),(714,74962034874220488720056367),(715,128655343722619),(716,15100780694),(717,14429667470),(718,1121529913046393045),(719,15704998011),(720,8855491099955487432747),(721,53332421574685),(722,549505682711101502),(723,12349391001),(724,1053968764628787306),(725,837768498281513083),(726,851283146058317978),(727,102816485294234),(728,16241868923),(729,133603213639846),(730,32342344752912631104413710),(731,1117010369157455950),(732,1089991520709730447),(733,4243165518152532975642),(734,136355751174322),(735,436899197137412125),(736,981886983549706264),(737,136355684073591),(738,3579064710501799034897),(739,1094503917571219669),(740,563003285104230429),(741,126458200187051),(742,8892357563210970554536),(743,132502896590993),(744,9150422813660022513722),(745,1058449279075868826),(746,133053390569622),(747,810742502202146832),(748,68723436552224),(749,1094503917571096749),(759,136903627522201),(771,73148646149317538956542123),(797,562982392168710161),(800,1117024664419229808),(801,64878568759355),(803,1117021365884346474),(810,563003283695067153),(820,9150593984536695742522),(854,70730425570698809547391072),(856,1053965471932342368),(860,136354878759031),(886,981870487184031777),(892,1116971880478548015),(901,1094495120471548102),(902,6973711530860809076892),(903,698125018626482258),(904,508960089509019718),(905,131956832059503),(906,125359158403281),(907,113813011112078),(908,1044962122310074414),(909,131956831797359),(910,30789479956497),(911,9150621011629736509529),(912,72542411928681953903460381),(913,67706708501589254056706065),(914,1094503917638443206),(915,119861331804371),(916,73148055704821316499095610),(917,1094501165839007894),(918,549504033309384766),(919,963853891463290969),(920,123705595478158),(921,1094495670428688586),(922,123707608768654),(923,114363102445743),(924,1026937277300465809),(925,436897547668422673),(926,1035945575932575886),(927,1058448728514674830),(928,1035947775424913498),(929,126458199507063),(930,1117012568717582426),(931,8855419025868775497821),(932,1080949679992578107),(933,10537353369),(934,4464643554371925893176),(935,128657491705979),(936,1117010365802012700),(937,8043708236831480209423),(938,549505682576826430),(939,136354878636151),(940,6862625694617493258272),(941,118210050629785),(942,1117024663345487984),(943,12483674175),(944,1094501168523468954),(945,1085496716839960746),(946,1080987066341130273),(947,128656685891695),(948,133605831123122),(949,4353868498943659786262),(950,1117026313418776754),(951,1080992565912625264),(952,4464621029225151324198),(953,4464643552723061112888),(954,5313220801711062056992),(955,7490080713748104462364),(956,127558852821167),(957,118208238657678),(958,8855495615104014434446),(959,10738679961),(960,113811198836890),(961,32989308649504),(962,4612194978517702271008),(963,1116971880411979792),(964,563016481593212990),(965,1053965465556934752),(966,1117024656970113136),(967,120409074057386),(968,123154899664974),(969,4612231017210325721117),(970,1080990362393010288),(971,1026944424327389391),(972,1085496716839960731),(973,1089997567486255182),(974,136353804157047),(975,1040450275608486038),(976,127005539819670),(977,1117015867252465760),(978,13892845725),(979,13893066912),(980,113811266068650),(981,1067482319471370445),(982,963869287847886934),(983,68725987016733),(984,98967590600828),(985,1117010367815278650),(986,846779546699423917),(987,563014832191529022),(988,11745362074),(989,133606032556210),(990,16309330098),(991,12617998514),(992,12483674158),(993,120409073827982),(994,11812593819),(995,14429716625),(996,9597206574),(997,1089933788496765019),(998,11745312918),(999,12550791318),(1000,113811198787734),(1001,1094504467595583658),(1002,4501487472134567878682),(1003,414381198463688730),(1004,549505682375499838),(1005,126456320450662),(1006,36876296263881447094837295),(1007,50175956086733257059352658),(1008,32438814482449),(1009,127005338452110),(1010,127007217541262),(1011,963884683359748271),(1012,8855473096552765898814),(1013,10469482555),(1014,563003285641101341),(1015,792727002435534894),(1016,102816082608270),(1017,481918149437308975),(1018,981897980947685454),(1019,8634112177563386011744),(1020,4612167953620597694493),(1021,12550799535),(1022,113812004274351),(1023,8265123232005697019962),(1024,896281202939060246),(1025,131957100232815),(1026,950324398400258070),(1027,9150548926544216793134),(1028,1053965465556877359),(1029,123159933321309),(1030,129206173802669),(1031,539798077492263185423331180576),(1032,1080987070167130256),(1033,544997684231733273),(1034,15772123323),(1035,549504032906395695),(1036,1008926171553595451),(1037,86321998798998),(1038,563014831788507183),(1039,995399433578709153),(1040,1090000317138518203),(1041,123709353738286),(1042,102816753819802),(1043,103915862720668),(1044,644071377401937999),(1045,62126366629905),(1046,8265082711149895884847),(1047,136905438937200),(1048,37783433413511580656222258),(1049,8265127745504016564378),(1050,810742502201974899),(1051,1080993118353580234),(1052,12550668433),(1053,1121521666105204940),(1054,842266600015085719),(1055,136905438937184),(1056,15772434587),(1057,15772434575),(1058,810742502202245148),(1059,436899196600541213),(1060,68726725247035),(1061,11476926618),(1062,14429937806),(1063,103915594293390),(1064,96218677321870),(1065,96218408771726),(1066,73147612658715919842508832),(1067,508967234186854414),(1068,1121523315238314134),(1069,1058466323049865370),(1070,4612122917624323768337),(1071,131951059410991),(1072,14765744330),(1073,1040393640490795040),(1074,972895730905194646),(1075,1094495120404332698),(1076,1040449725315760270),(1077,13960339611),(1078,1026944424931451080),(1079,1089933785946259488),(1080,4612231017210728382493),(1081,1053968771004162154),(1082,8929007820690331992096),(1083,8412710711340798976150),(1084,114363102478511),(1085,19608141404119561020420062722006466566),(1086,123709085106318),(1087,14698070158),(1088,1080963428250878096),(1089,101716571005094),(1090,37783433413511580656353362),(1091,1117015863024607328),(1092,133056007389296),(1093,8412701699742960402574),(1094,14765744338),(1095,563012079787966481),(1096,563016481593032729),(1097,14429839514),(1098,436897547735916576),(1099,563003285842886688),(1100,16241320039),(1101,127005942472854),(1102,113813011087535),(1103,126456253759655),(1104,126455783997590),(1105,14429716634),(1106,544988887400505376),(1107,10738679953),(1108,129207784562863),(1109,133603213492374),(1110,508960090113040409),(1111,133603213525146),(1112,544988887064903712),(1113,8855473078960579854398),(1114,133603213549725),(1115,4612194984015663161404),(1116,14698545359),(1117,5608458770086332391440),(1118,37783396511004687499485216),(1119,12550791334),(1120,15100756113),(1121,134702859387036),(1122,118210788769881),(1123,119311374598343),(1124,542264285204920222572702072854),(1125,1094498968896454843),(1126,314458793866665466997366334532731384627228),(1127,131957301944492),(1128,1094498968963555482),(1129,32438814507037),(1130,1058466322915647686),(1131,1040455773166624934),(1132,1026922431947047065),(1133,133605831098555),(1134,133056142303399),(1135,1089997566144528534),(1136,7600761199081552584785),(1137,120409141239986),(1138,563012083009732682),(1139,113812004266150),(1140,8855446079355061403737),(1141,8375371313497647243314),(1142,8412557572458243481754),(1143,134702725243050),(1144,10335928353),(1145,1040449725517127830),(1146,125908511481958),(1147,64684394222778556648734752),(1148,136901680693306),(1149,136901680824378),(1150,1040455773099507887),(1151,13892796569),(1152,134156727894203),(1153,120407261945998),(1159,1040455773099507878),(1160,1067464173972308110),(1161,133606434889882),(1162,132506655146153),(1164,73148276912643758413807648),(1165,563003283695140889),(1167,12550815914),(1168,4543804501660713809402361021595788),(1169,539798077934985047591614906426),(1170,3800425643785434161174),(1171,16174669993),(1173,120409141239978),(1174,1094503917571063974),(1175,1080990368768385136),(1178,1094503917638443174),(1179,544997684231815238),(1180,13892796566),(1182,1040450275608510671),(1183,120957017759892),(1184,1035945572509343772),(1187,136905506832565),(1188,13892706350),(1189,7896044216647773003834),(1190,121510666354899),(1192,544969643799085081),(1196,12617998496),(1197,15772287183),(1198,8375353294700285845574),(1200,481918149437243418),(1202,136905506963637),(1205,14698152081),(1206,15839617250),(1207,14429937839),(1208,133605361377430),(1212,120410617757883),(1213,1035929081311772840),(1214,10738671761),(1215,12685058198),(1216,14429806746),(1217,1761440),(1218,136904701657257),(1219,810743601982406719),(1220,9150512881256066572303),(1221,133602676686911),(1222,4612217503663067455550),(1223,1062978718636040394),(1224,102816149790865),(1225,8560329705974331457736),(1229,1080992019110232231),(1230,1117026313418997970),(1231,32989107322927),(1232,53332488675353),(1234,1117010364996706320),(1237,8966203116541158547657),(1238,1094503917571219657),(1239,981886983012835344),(1240,1117026313418719382),(1241,8892398125847945208020),(1243,1058466322915647630),(1244,14430101658),(1245,9150548933144977547322),(1246,1117015863091470423),(1247,1117015867252736089),(1248,1053910488633172043),(1251,11812593830),(1252,1310873),(1253,11745362073),(1254,128104850071694),(1256,292188609947429303471884066854),(1257,1008921775722152029),(1258,8043618171438351753274),(1260,4501523517975896342554),(1261,4169428079254035374094),(1262,4058765635258407272490),(1263,495422350444281870),(1264,4353827965996922167366),(1265,62126165450784),(1266,544988885387018265),(1268,73450914556265487358607560),(1269,8670996655768945770638),(1270,4612122915973982584861),(1271,8633913958155342544954),(1272,129204428857489),(1273,67707741537276728908963862),(1274,1925349),(1275,1035941172315086919),(1276,8634040080387332194393),(1278,9150666051479267508390),(1279,11745362077),(1280,9150666051479267565736),(1281,120960977207453),(1283,123706803404945),(1284,554644290319046350903282720827),(1285,74961665921321318558793817),(1286,1058472370632253582),(1287,8634098664021563957402),(1288,73148277209932459902959638),(1289,7342335619424651501590),(1292,118209849475225),(1293,133605830910137),(1294,1103448435065348152),(1295,36573806464478319221088278),(1296,9150675030637351862389),(1297,124806650757288),(1298,1026923531391565992),(1299,9150566931049000927325),(1300,1089999768120082543),(1301,1099011914909573335),(1302,563012083009683485),(1306,128658296504431),(1308,127005942497455),(1309,8523422685585539956886),(1310,127008022921391),(1311,1035951073422860384),(1312,136904432885932),(1313,133605361377451),(1315,549472143847800858),(1316,128658296397871),(1318,481917598943272974),(1319,569508637365048019613859307578),(1320,126457662636143),(1321,1058472370632253615),(1322,128655343706227),(1323,1008905284121591904),(1324,1035926881885814886),(1325,129758144315547),(1328,128656685785135),(1329,134156727763131),(1338,1035947773545898086),(1339,1080990366889271354),(1340,1089994267609227360),(1341,1080966173405634672),(1342,1117019166458437728),(1344,3947959048583220944913),(1346,1026919682899566764),(1347,544997680473178137),(1348,837753100084658209),(1352,131957167612079),(1353,12550791321),(1354,131953073193023),(1355,16644964449),(1356,10335994001),(1361,1080983769819603056),(1362,9150422796068909867040),(1363,136351925100664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e07383b10fa1 0x11d443c828d0ad6 0xec643587d084d7 0x22e40bd883d0cd5) (w 0x9ac1d8802306a2 0x9ae43c80510456 0xec64ad88b90d85 0xa342b5895b01cd)) (q (w 0x39e13583b110f2 0x294c135c1490fc5 0x21f41d8c05100ee 0x1c8433a448380a2) (w 0x21440e7820a8a13 0x1ff404b814511ce 0x120c284820b8f9e 0x14411580e70602))) (q (q (w 0x14410540e7861a 0xc12d88048417 0x224c44e83bb00de 0x275404c82a306ee) (w 0x15c411583010416 0x82a1ddc3c5061a 0x22e4335820b8afe 0xf3c186822b0776)) (q (w 0x187a04fc09f01ce 0x8ac3c083a3012e 0x82c30f40e780a2 0x27c11580e701b6) (w 0x8ac33e409f861a 0x27e186809f0416 0x25c0a2883d11cd 0x284c44e40e7861a)))) (q (q (q (w 0x9ec33c420b8ae2 0x19ac0e784250256 0x94151817b0fc6 0x19b4001894b0416) (w 0x1dc03883b101ce 0xc34028822b00de 0x1ffc1a340e7813e 0x19b404c808b10d6)) (q (w 0x2fc06187d10456 0xc3407387cf00a2 0x1f8c280409f813e 0x1540bc40e78042) (w 0x82e3f1811106a2 0xc4e988ef0e51 0x9ee11589650a86 0x9ec4df80b113e5))) (q (q (w 0x944129832f0206 0x1cdc3f3825b0252 0xfd40c88055039a 0x9415187a902f6) (w 0x82c212873d051a 0xe8407387811182 0x1bc03b80710762 0x21aa094c05103be)) (q (w 0x2fc0c8c7c500aa 0x14404f81290fa2 0x1f3c186409f861a 0x4a6115809f0cce) (w 0x1f2411587f10ccd 0x20f404f830d02ca 0x199c0948097028a 0x27e115830d013e))))) (q (q (q (q (w 0x4a617082b305bd 0x7520e6c44b1335 0x27c266420b8056 0xace01283e484f7) (w 0x1ebc51188b50c45 0x144c163830d83d2 0x1a541bc86a7035e 0x792163c6990d4a)) (q (w 0x15ec2bf82c700e2 0xea410a89e483cb 0x1a640f28605058f 0x27c2bd86a50afe) (w 0xb1e04f82c683cb 0x75c186844d1189 0x135450c80750a26 0x79408b82c70c0a))) (q (q (w 0x6bc34c86a70d4a 0x22820f2c57b0afe 0x1d40f481030192 0x45c30b84d51432) (w 0xb1e0d785bd07fe 0x2362186c5010161 0x1da422685b3037a 0x74012807305c2)) (q (w 0x25c457835102b2 0xb1c4df830d0752 0x15ec0d785bd06e2 0x185c28c876a8777) (w 0x6f4037810303d2 0x113400188ab0b66 0xb84434876904b6 0x56400e802500e6)))) (q (q (q (w 0x15ec0d785bd06a2 0xeec0d7891f0752 0x10940a380ee8777 0x1d41cd85131142) (w 0x185c18682c709aa 0x6bc2de83bb022e 0xb5c26d40ef8af6 0x213c0c984a9101a)) (q (w 0x10942388a570f6a 0x1d428981e91142 0xb1e0d784d51432 0xb1c28085cb115d) (w 0xb1e077860b0af6 0xb5e1a8886b0425 0xb5c10a882d133d 0x140ec81af0752))) (q (q (w 0xb1c03887a103a6 0x3be0d780ef0c16 0x85418281390471 0x1b5c0f183a905ae) (w 0x3bc03c857b035e 0xd341a18a62858f 0x16f416b83ff00e6 0x4ec16b430d835e)) (q (w 0x102209dc1af01a6 0x26fc09d40d181a2 0x3bc03c857b061a 0x1d843b440ef858e) (w 0x3bc16b8073012e 0x1ce2bd81af0b7a 0x3be17188b10005 0x27c2bf807303c9)))))) (q (q (q (q (q (w 0x4ee0d7891e80e7 0x61411d80c31095 0x4ec1038145000a 0x1cc350809f042a) (w 0x240209dc1af0f7e 0x8a20f2c53b1482 0xea40de85810e6a 0x56400e85b303ca)) (q (w 0x7960d7891f0752 0x236a03ec53d00f9 0xb8439e842506ce 0xa4421c8102858f) (w 0xb1c087844d09ee 0x56400e802505c2 0x79404b88af1226 0x1eea0f2c3a9035e))) (q (q (w 0x56447682919446 0x70409081af115e 0x288c064889e858f 0x6c1708a1b089a) (w 0x4840e082c70046 0xea40f281d703a6 0x1ce039813b035e 0x74c0eb82c704b9)) (q (w 0x1dfc30840c9835e 0x742090c0c3018e 0x26c1a5413b8416 0x7961d4838083a3) (w 0x61437b820d09b5 0x8d411d85f302fa 0x15ac1df8121095e 0x222c34f82c90dba)))) (q (q (q (w 0x22bc098801d004a 0x444224809d000a 0x298c318832b084a 0x6f411182c91202) (w 0x3f40f28215038e 0x48636e83810ad6 0x8a420180a51205 0x7409081e58592)) (q (w 0x22ba090c02502b2 0xb241c08121013a 0x82e04e82c88243 0x4861c081210751) (w 0x30c36c872f07c9 0xefc05e8071033e 0xea410382c91486 0x151c012801d0702))) (q (q (w 0x22ba090c1d30242 0xe04090819f8416 0x67e0cf83808243 0x40a0adc43702b5) (w 0x940f242078522 0xe041d48159003a 0xe040cf83a90382 0x17ca090c59f0242)) (q (w 0x18c20cfc5e30aaa 0x120f2c61f0aaa 0x4f41c1419d833a 0x83625b85068417) (w 0x27a148c5b5013d 0x145441842c78b8a 0xc36492809e85af 0x5aa1a1ca1f013d))))) (q (q (q (q (w 0x14742a7416b8456 0x39e00d80e68697 0x117a1a6c0970ae5 0x8b423e4383845a) (w 0x45e29181168777 0x1f6216bc54505ad 0x12c1a643f58972 0xffe047881a869b)) (q (w 0x112e34585550cc9 0xb721dec09d0779 0x4ea104c7170412 0xa040e6445f820a) (w 0x11c601c85f4839b 0x11f636c854b0cd9 0x120e20488e10809 0xdaa257c1cb09f1))) (q (q (w 0x19b2283c0770652 0xc541d745099512 0x144e0f1891a875f 0x14ee30081e30cf5) (w 0x153e2f185d90bf5 0x12aa2b9c3f30d2d 0x2704365411f823e 0x16d6405852e8957)) (q (w 0xb422dec5d90db1 0xf2435342d185d2 0x172e1b888968b8b 0x19f22fac5530ce9) (w 0x19263f5861f0442 0x17322e2c5c50d2d 0x13043794197832e 0xaec1e145cd8d4a)))) (q (q (q (w 0x56c24c42bb877e 0x38c141415b891e 0x7f202ec05d00b6 0x47c0d040e380a2) (w 0x2fc02a80e3027e 0xa94529807700a2 0x1c4c14987c512b6 0x155c33840e38e36)) (q (w 0x614002411f8d7e 0x18a406585ec827f 0xed427a41a189be 0x18642a5860083fb) (w 0x159c4ae81fc8507 0x1f6c22b857b0aca 0x167c14388d50a4a 0x16c414480030502))) (q (q (w 0x7f629c846b08ee 0x1c2a140c0d30505 0x1c9429280030732 0x167c23b85b104b6) (w 0xa261838666850f 0x11f42b382d10e05 0x152c1688676860f 0xb4623e8567060e)) (q (w 0xfcc23b80c31205 0xd41e28677060f 0x152c18387028733 0xb4401a83c50732) (w 0x15ec2be847d07da 0x7f41438251049e 0x24c42d42878512 0x9fc188854309da))))))) (q (q (q (q (q (q (w 0x7f42be83ed050e 0x15ec2d8824f04a2 0x296a0fec59f08ee 0x150c23780f70962) (w 0x108c12c8833069e 0xa84040843307be 0xaf415c898e84ff 0x219a13fc2a104fe)) (q (w 0x9fc38a836510d6 0xa8404084330846 0x167c23b857b0b62 0x139c31c427f83fa) (w 0xf142a586eb07be 0x15ec26581fd08ee 0xa1e13f828908fa 0xa2423e83f30995))) (q (q (w 0x19c41ef861f019a 0xf1423e827f050e 0x9fe0fe84770af6 0x15ac06686490471) (w 0x76423e83df0c72 0x1bac23b886d04fe 0x1ec1ff42878a96 0x1ec24380a680f7)) (q (w 0xcc0a98005030a 0x7bc2fd87b1011e 0x30c14080d503e2 0x76426584770ad6) (w 0x132c1f982d188fa 0xf141f6847d0a96 0x7f4128824f0af6 0xc1e2be8289050e)))) (q (q (q (w 0x140c780490bf5 0x152c2b589e3047a 0x15f41f682d103b2 0x7f418382a10e2e) (w 0x152c143824f04a2 0x15ec265859f08ee 0x7f61f982888093 0x26da143c4cb009a)) (q (w 0x167c23b83c5068e 0xf1414381fd08fa 0x7f623e857b0996 0x29c0ae803f0079) (w 0x16ac007807b0066 0x3540f881ef0bc6 0x187c1ef808f0502 0x11dc0fe80c3019a))) (q (q (w 0x9fc23e80490ce2 0x3fc2d5400f8afa 0x17ea019c10101f6 0x167a01ec5e30a96) (w 0x18e2024c477054e 0x210203dc61f0a96 0x218423b40a78846 0x1b22007c049001e)) (q (w 0x126007867b0aae 0x154a051c2790145 0x12d436d41ef8262 0x7f6260860483e3) (w 0x188a13fc28f0fad 0xa3c1674281842e 0x1b5c06a85f8850f 0xb460f185fc859f))))) (q (q (q (q (w 0xc1e194839106d5 0x10fc27180890839 0x1fcc4b085530076 0xee09a8a4d02d2) (w 0x2262fe80cd0c15 0x24e20b4c0c70c51 0x842e7431190d6 0x294413436582a6)) (q (w 0x209c0b084968723 0xed600784cc8733 0x12c4244880d0421 0x217a040c081057a) (w 0x227215ec3030602 0x9621efc26f054a 0x34220ec5c7135a 0xb0c03940d185d6))) (q (q (w 0x115e1bc835a887f 0xd62237c1651165 0x16f433643599416 0x1b4c0d386d8890f) (w 0x1841b744898cda 0x132e40c866c892f 0xc9c24a82d90101 0x4740a5809d06ce)) (q (w 0xa8424980c512f2 0xddc21f838105e2 0x11dc040c43f05e2 0x137e04085b0887f) (w 0x21da271c0810b3d 0x27ac16e8a0d076e 0x138c0d98423009a 0xede26f82a308b2)))) (q (q (q (w 0x3fc21b848f0b15 0xedc080843301f6 0x17021dbc0810546 0xedc21f44df950e) (w 0x139e0268a0c876f 0xa8424981b30846 0x16c421f83b700ee 0x1332040c4e30102)) (q (w 0x1edc31843b78ea2 0x1f3c0158212887f 0x4ec3fd816f012e 0x8ac116861f0c3a) (w 0x217c14a821082df 0x1f3c01f801d000a 0x15ec06080bb0186 0xa56015816f012e))) (q (q (w 0x233406188a70341 0x3f40a2800512f6 0x18b4107821301f2 0x5bc09d857d0a46) (w 0xa5604b82950f7e 0x187c324846103a5 0x124e041829500f6 0x15ec319807d0f05)) (q (w 0xa5430f864902de 0x15f43148493036a 0x34c3bf808880fb 0x69c00241b58186) (w 0x138e44785de8927 0x13b631c857b0c66 0x18cc27680410925 0x18c2020c6390af6)))))) (q (q (q (q (q (w 0xb424a88330b6a 0x15ec319802702c6 0x6d402086490c72 0x187c03e857d0c52) (w 0x3a2013c16f052a 0x18bc21289651132 0x52408188630c62 0x18cc31681df0062)) (q (w 0x10432486390af6 0x1f42be8629036a 0xb60b782950c3e 0x9c01684410009) (w 0x6d4324857b0c66 0x187c03e857d0c52 0x18ca013c16f052a 0x187c324857b0882))) (q (q (w 0x18a403e81b5052a 0x8c4002402d8afa 0x18e40138025005a 0x15f431481b50082) (w 0x5bc14a861f00fa 0x18e42bd863309c6 0x1f40da82950c3e 0x1dda013c57d0c52)) (q (w 0x632016c5490a8e 0x18d4313814b0682 0x18e42a2854900f6 0x81419689d28063) (w 0x22401f877a8083 0x1f606180d30342 0x812074c3410c61 0x58e31483c510c2)))) (q (q (q (w 0x18e42a380310c61 0x5f40c287ee8063 0x34c0f6808882df 0x6d6013857d0c52) (w 0x1430f89910bbd 0xe0c05b817d031e 0x18e42bd8633047a 0x6d60da802703b2)) (q (w 0x187c30e81e70699 0x18b40da822b045a 0x30c4474027804e 0x160446080bd0bbe) (w 0x18e400f80230992 0x22bc30f41b5804e 0x18dc2af824d036a 0x151c0128023004e))) (q (q (w 0x8ea0dac639093a 0x1f8c002818511e2 0x77e00f80250046 0x8ec16880c305f1) (w 0x8c60138637046e 0x18dc28b81df0c5d 0x77e25b84cd004e 0x18741a681a9070d)) (q (w 0x77c115822d0c3e 0x18c415386270a92 0x6d631c862d036a 0x18740efc5af0699) (w 0x18b4115822d0c3e 0x133211bc0250046 0xa5625b81b50062 0x9c14a88930ea1))))) (q (q (q (q (w 0x18c44c08340852b 0x189c310861b0076 0x1d4431a862f10ce 0x9c31b85150a2e) (w 0x140c284b7036a 0x6d401884cd052a 0x5bc118403b896e 0xee01d80210036)) (q (w 0x14543a882af0c69 0xec30f80270c6e 0x12dc0da8031099a 0x6d607c88808077) (w 0x25c1a687fb1182 0x8ac116861f0c3a 0x9c31685810076 0x25c0ef403b8992))) (q (q (w 0x25f42fe41df828a 0x8c606180d30342 0x19241d487890c69 0x85401386370c72) (w 0x8c43144295845a 0xec25b82948463 0x18740ef8648852b 0xee316803b052a)) (q (w 0xa5630f81df0c39 0xec31c802d0061 0x46422688a8805b 0x12d430e86310c5e) (w 0xec31184b90966 0x106449b862e85a3 0x18dc08c88a9089a 0x96c01d8623004e)))) (q (q (q (w 0xec02686228233 0x9c1fa86368707 0x18bc43483b68883 0x10fa1dbc0270882) (w 0x187401387510232 0xe0c17082d1076e 0x27c311802d0c72 0x145c21f41198076)) (q (w 0x464137862f1522 0xb8416883b70c3a 0x9c31b86390706 0xec311809f0992) (w 0xb413d4119805a 0x46415286310966 0x1d42016c03b0c46 0x8c00f802d0b36))) (q (q (w 0x1922016c0270232 0x1cca01dc2150752 0xf1410280410046 0x18d4118803b01ca) (w 0x9c31b85150ea2 0x18cc31c857f0c52 0x53c0ee4041805a 0x187c13b85d90472)) (q (w 0x1f8c4578259000a 0x7c11b829d0656 0x2641df89d3004a 0x18ac31683c5040a) (w 0x45c31c86210c36 0x9c31b857f0c52 0x46601686330076 0x176411c84a10301)))))))) (q (q (q (q (q (q (q (w 0x187c03d81351092 0x1f8c4578631000a 0x9400f8237054e 0x18a408b86390c56) (w 0x137401386370afe 0x46401686330076 0x2294312407b8132 0x18a404c807b10ce)) (q (w 0x18dc01686330afe 0x271a03dc119004e 0x188c088887909b2 0x45c25f84bd0c3a) (w 0xb4319857f0c52 0x4aa08cc0270c6e 0x245442281ab09aa 0x46431884230bb6))) (q (q (w 0x18e44f285fd131a 0x15fc31481170082 0x18cc01d80270c6e 0xee03d8627005a) (w 0x18b4115822d0529 0x14cc38687be8233 0x25442fe414f8222 0x854114897f00e2)) (q (w 0x60608c80270c6e 0x68c51288eb1229 0xc402081810f7e 0x46401d824d0c6a) (w 0x18dc2bf8629022e 0x18b40168633004e 0x77625484948303 0x774118c81d0c61)))) (q (q (q (w 0x53c00281810282 0x45c02086390c5a 0xb4319857f0c52 0x53e08c80270c6e) (w 0xb4319857f02c5 0x18e40138637073e 0x192408c803b0c6a 0xe7c31c403b829e)) (q (w 0x188a0a7c0270c6e 0x189c4c684c511fe 0x18e40a7863500f6 0x1f8c00280230082) (w 0x45c01d8025003e 0x15fc31489e50bfa 0xb431980270c6e 0x844324407b8232))) (q (q (w 0xa9c118414f842a 0x140a7807b040a 0x8c012801f0fc6 0x9c31b81170076) (w 0x18cc31c857f0c52 0x9e08c8041005a 0x130c25f80e90c5d 0x187c2dd8635099a)) (q (w 0x140418021012e 0xd9405e86271016 0xfc4b586250062 0x30c0d0807d05fe) (w 0x18a40208119004e 0x9e01686330afe 0xb6228812d13f9 0xc633d827f0df5))))) (q (q (q (q (w 0x16b201dc8410181 0x1061f5834d028a 0x1b3a03dc18f0be5 0x1fe42ef407d8792) (w 0x12bc2a140e98bd6 0x17fc44886608233 0x4c40a285f4825b 0x27c115804b0fc6)) (q (w 0x53e088841f0832 0x25c457813113b9 0x196c04f828f0aea 0x53c3af865f0846) (w 0x232a0a7c22d0832 0x1d7c32f81af0516 0xb0c4874163845a 0x7760888181813e))) (q (q (w 0x243c102c1b71479 0x53c0b182318222 0x53e04f82c3074e 0x8c604f82c30461) (w 0x193c18d840b0cb5 0x289211bc61d079e 0xe1c40a814b0a62 0x8dc126c657021e)) (q (w 0x8c43af809f0302 0x4b211bc22d029e 0x194c1b88395072e 0x1524147829108c6) (w 0x8b430e83cf013e 0x4b4126865a825b 0x213401a803f0bc2 0x8dc0db807703aa)))) (q (q (q (w 0x53c11682310ebe 0x237424b836c825b 0x8de0db807703aa 0xe1a126c04303a5) (w 0x9343ef875f0392 0x10a420c85710a92 0x4b411b864f0636 0x53c11683a709ba)) (q (w 0xe1c01580068393 0x72403780710bfe 0xe9c3af82370c9e 0x13740968429045a) (w 0x107c21441c9829e 0x4b40e4811109ba 0x10a4118412d829e 0x6bc3de8040829f))) (q (q (w 0x444046841f029e 0x12c0f787e28393 0x27c33a81dd0832 0x72420f82050456) (w 0x14ac0b141dd8222 0x27c1d384dd115e 0x8b432d875f011a 0x3dc0a0832283df)) (q (w 0x8160db80771476 0x36c118c38b0879 0x2343a580bb0186 0x15f400342378ebe) (w 0x8b432785ff0462 0x197c48981ee800f 0xe842f080cf000e 0x17fc102823700de)))))) (q (q (q (q (q (w 0x195c3af808d0e96 0x1e096822d03ba 0x1cd43a580130151 0x194c04680db1046) (w 0x27fa009c22d0ebe 0x4c0e4866d01b6 0x4b400383c50792 0x35c47b40078456)) (q (w 0x142447b40a98186 0xf2405480b900e2 0x224c02587310cda 0x2842054c22b0116) (w 0x1bc01589bf0162 0x22bc3a587cd0426 0x23402581450e6a 0x1c1d380a912de))) (q (q (w 0x15d414280c08153 0x9842b884ac8173 0x54e0708152825b 0x2e20e4c0df0efd) (w 0x2e604f828f04c2 0xfac10981cf02e5 0x2a40258145012e 0x287427d41738f9e)) (q (w 0xc544dd867b0a76 0xeb439489650356 0xc493820b0206 0x15241d3807700e2) (w 0x4aa0eec22b0ce2 0x14443e641ef8356 0x8ac4ea81dd013e 0xa3c0548173074e)))) (q (q (q (w 0x1c23a8425013e 0x774297867683bb 0x19241d3822b13aa 0x8fa0eec0a902e6) (w 0xdc0c7858701ea 0x180404f82ed00d2 0x18f407080df0bc6 0x30c11586650cde)) (q (w 0xde2a485630946 0x27c01b83f30cd9 0x275430f80070ce6 0x30c0548649074e) (w 0x173a01bc22b02e6 0x15fc33b40698292 0x1c8c1158173006e 0x275404f80690bc6))) (q (q (w 0x19d406183a70152 0x5cc01b867703ba 0x37c4dd40378456 0xe9c4ea88f680d3) (w 0x2a418f80371306 0x19da054c22b02e6 0x19ec4dd857f1026 0x1c33980371306)) (q (w 0x8ac054866d0c02 0x2a4336857d02e6 0xdc4e5822b02e6 0xc6c139864e806f) (w 0x2a604f82c3062a 0x8a41f788150cb5 0x44c19980f70c9e 0x74c0ea81a30352))))) (q (q (q (q (w 0x27c16183a70152 0x13743af822d0cb2 0x1dc232864e8153 0x196404f857100de) (w 0x3d60038037045a 0x196c00e83991029 0xc6c1d680b9051a 0x2a445081b70c9e)) (q (w 0x137421380f50182 0x1d7c00386590a92 0xdc116861d079e 0x197c3b081628153) (w 0x2a405cc75f045a 0x25c01b8007074e 0x193a054c0370ebe 0x8b404f82c306e6))) (q (q (w 0x4a07ac0b909ba 0x2a401b83c50792 0x8b409686588027 0x2e407a831b013e) (w 0xdc3af80a9011a 0x4c11b83a7000e 0x2a404680f506aa 0xe9c00380370ebe)) (q (w 0xba009c4cd000f 0x15d42b5800d077a 0x1c363822b0cf2 0xfac32f402f8e0e) (w 0xde1158679045a 0x1bc438283430c29 0x1f8c03780710056 0x25bc35b804b0182)))) (q (q (q (w 0x8b401b865f0406 0xb04017822b0cf2 0x21d201bc1b9005f 0x1bfa054c1e301a6) (w 0x1c1a096c0a9034a 0xdc29a89e50ab2 0xe2409686a3098a 0x197c017800d03c6)) (q (w 0x20442a412d8c2a 0x1c1430a882f01a6 0xbc1ab4163825a 0x58c41781738cbe) (w 0x76a0b1c12d0e0a 0xbc0068171025a 0x156c38341718cbe 0x197c0c280d30a06))) (q (q (w 0x1c140b18171105e 0x76a096c615025a 0x5b437f83fd1232 0x34c017800d0cbe) (w 0xbc430a86c70f96 0x117c0c3400d825a 0x1c7432f802f03b2 0x5cc0548705001e)) (q (w 0x197c30a80d30072 0x5ca054c00d0bee 0x2a605486a30102 0x34c38e81e303b5) (w 0x1bfc00685f70c2a 0x802006c65f0152 0x20426640a981a6 0x342bf86d4825b))))))) (q (q (q (q (q (q (w 0x58e02c865f07aa 0x78c382800d107d 0x2222006c61502c6 0x18d20b1c65f0972) (w 0xe020b8c3dd081a 0xdc2d882f1023a 0x1c1c37f817102c6 0xdc17880590afe)) (q (w 0x25aa08ec65f02c6 0x5c6006816381ba 0x19e431a80d712b1 0x3410a82190442) (w 0x164017823b02e7 0x5460a885f6830f 0x16432f802f0742 0x5c40a841a582e6))) (q (q (w 0x5cc02c865f005e 0x1724051823882a3 0x19e404383d70fda 0x60c2fb80dd1072) (w 0x18d40a886c7030e 0x1a3c3228173034a 0x1b5432f802f0dc6 0x1c1c006811d00b2)) (q (w 0x28e04e85d2801b 0x10208ec0d713fd 0x10600680970dca 0x1e820a8c1ed03a5) (w 0x4440c641718376 0xbc41e3814702ea 0x51e00680370702 0x5f402c802f0475)))) (q (q (q (w 0x340518215028e 0x16c401b82f10702 0x237424c402f806e 0x1644374037913a) (w 0x106020867902fa 0x166020818b0019 0x5e402c81111451 0x104017800d00a2)) (q (w 0x10409b800c80b3 0xbc35184c10de2 0x6ac0cb400d80b2 0x260a017ca39026e) (w 0x25bc1fd40418826 0x77a02cc22b0c02 0x25c45140a38c1a 0xbb425c83e0828f))) (q (q (w 0x25c05a804d0c0a 0x23042ee8147109a 0x10405185ff012e 0x1862051c57f0c26) (w 0x20ac2fe40b5834e 0xf7c30241478bba 0x12dc308860f000a 0x5ce25984b50972)) (q (w 0x166c2c9808b028d 0x15fc30980a30c02 0x51e03b83e08147 0x6c2ee860505da) (w 0x5cc051803f009a 0x1642bf86130082 0x106496800c8037 0x22202cc3c90fad))))) (q (q (q (q (w 0x2122044c1390742 0x7f430740a38936 0x5d621c84a482e7 0x1ee20c3c4fd0019) (w 0x1d4c4ed418b8132 0x69602280c0832f 0x1a820dcc0070cf9 0x1f4c00641db88e2)) (q (w 0x77e196800c83bb 0x320d5c1ab0019 0x13dc00641fd8a1a 0x80e27a800c8403) (w 0x32102c4f90019 0x1374214420b8846 0x8de277800c8463 0x3211fc4f30019))) (q (q (w 0xcac006424d8652 0x9ee26e833084ef 0x3213fc4dd0669 0x142c00641af835e) (w 0xa56433800c8523 0x3214ec4dd084d 0x267400642c191a2 0xb864c5800c85a3)) (q (w 0x3217fc9130019 0xb140064323928e 0xca64d5800c858b 0x32195c7250019) (w 0x1674006432d8ed2 0x196032800c8663 0x3219ac4dd0a09 0xe34006405780ae)))) (q (q (q (w 0xd5e26e88de869b 0x321b9c4dd0ba9 0x1db400640ab8156 0xe264f4800c8707) (w 0x28821c5ca2b0019 0x2404006438d89ba 0xe5e2d9800c872b 0x321ccca630019)) (q (w 0x4ac00643a792ca 0xd061a0800c8257 0x321d6c9b10019 0x137422143b789aa) (w 0x7ee26e81fa877b 0x321e3c4dd09fd 0x13742e143cf8bb6 0xf7e26e879a87ab))) (q (q (w 0x16c21f0c4dd09a5 0x13742a643eb89ba 0x102e4b8800c87df 0x8ca206c4dd08f1) (w 0x13742dc423389ba 0x108e26e8a788827 0xcca213c42d0019 0x13740e8433389ba)) (q (w 0xabe157800c83a3 0x3121edc4dd07b5 0xea400640c589ba 0x10a626e88208753) (w 0x181a216c8af0019 0x13740df443f89ba 0x110649a800c837f 0x3212ec25d0019)))))) (q (q (q (q (q (w 0x81c006407380e6 0x326064800c840f 0x32030c4dd00c1 0x137417844438a0e) (w 0xe0626e838085e3 0x157215dc4dd0575 0x97c006445189ba 0x117e240800c84bf)) (q (w 0x32231c72b0019 0x107400641ef83de 0x29e053800c883b 0x320a7c4dd029d) (w 0xbbc00641198232 0xc1e183800c85df 0xda232c8cb0019 0xbc006403789ba))) (q (q (w 0xbe3a48676801b 0xa5c23d81f104b1 0x7c6149871302b6 0xa5e36180070df9) (w 0x1332238c08b0f99 0x12fc002447985e2 0x1c328447b8aea 0x19aa240c663000a)) (q (w 0x18da0dcc22b0372 0x27a249c6d70b7e 0x19b224bc22b149e 0xf5c10d449b87d2) (w 0xf5e28e84788437 0x26ba113c15d044d 0x19b223cc4cb01aa 0x1ea2250c61f019a)))) (q (q (q (w 0x21c36444a3827a 0x34c0b444a58c6e 0x31c31641698112 0x32c42244af8c1a) (w 0x32c31b44bd8bae 0x273408140cb8bf2 0x132e25b86768993 0x134e12984351325)) (q (w 0x8c2202c9bf0809 0x16fc31944d58e7e 0x10cc26944d98cee 0x137645d85ec89a7) (w 0x40a271c0390775 0x134e26981eb03ce 0x6761bf88ad0339 0x27a276c11111cd))) (q (q (w 0x135447e44ef87d2 0x1356276804b0222 0xfec39a819d0879 0x1c4413865d0cc2) (w 0x28940608915130a 0x10fc495878f0826 0x193c32b80050462 0x10a426a84810136)) (q (w 0x1ba20cec4d50902 0x14a419a443f8f12 0x1afc00386ea89ab 0xf144d0860c89db) (w 0x1b3427683351526 0xe544b787ad04ae 0x10cc11586710872 0xcd608080fb01fe))))) (q (q (q (q (w 0xe5412b809b09a9 0x19c4219896f0872 0x3ec4c383350456 0x26e27680ff0202) (w 0xf1c25d80130f61 0x25bc3bc86dd14b2 0x3fc07d81010922 0xbc435f8437086a)) (q (w 0x4e2198439072a 0x1ba4370851502d9 0xe5404d857d0afe 0xe5417884330872) (w 0x4c00284330872 0xe842eb40138136 0x40425780cf066b 0x12be30680ff01f6))) (q (q (w 0x133226ac2190dd5 0x1de436d44ed8136 0x12e425a800509e7 0x26c21a843309da) (w 0x175a276c57f0dc2 0x5f40c184db061e 0x10d407f80fb0202 0x244cf430f886e)) (q (w 0x1ec437486dd093a 0x1de4002857d12da 0x26c21b84350866 0x40407d867109aa) (w 0x4c08f84ed01fe 0x280409f857f0dc2 0x15fc370857d0d72 0x10cc009811f09da)))) (q (q (q (w 0x1b82004c09b01f6 0x12009c185061e 0x12ec26186dd0922 0xf8a08fc4370866) (w 0xc3e266813f896a 0x15fc3bc84210009 0x10cc09f86db11ea 0x169437444b5886a)) (q (w 0x20d404d84b50afa 0x10cc00484390716 0x12d607f80fb0202 0x296436e813f09e1) (w 0x10dc21a87790922 0xe5425a87ad0136 0x3ec08084330872 0x5b41f1413f81fe))) (q (q (w 0x147404d813f000a 0xe5441a84b50f5a 0x3ec08084330872 0x26c11d413f81fe) (w 0x5b609f867109aa 0x1de452c851f061d 0x16ac0b68013000a 0x10cc25a87ad027e)) (q (w 0x3fc08080fb086a 0x25ac25e40138136 0x2407f80fb0202 0x12ba09fc0130186) (w 0x4c06180930efe 0xca004c009027e 0x10e42198835072a 0x4e07f810101f6))))))))) (q (q (q (q (q (q (q (q (w 0x10dc21982a1091d 0x10cc21c83948067 0x4fe26187888127 0x1a6a0b6c09b0f11) (w 0x11ec26286dd0066 0xc3e0b686e88067 0x15ec04d80050066 0x3fc07d87b10126)) (q (w 0x47c3c440338202 0x1ba4019877914b2 0x26c21a84330af6 0x3fc07d87b10126) (w 0x15ec21f40338202 0x3ec07f87b10136 0x1de452c811f0202 0x3ec04d84350866))) (q (q (w 0x1eb2049c10101fe 0x131434d88f506b2 0x1b6c227825b061e 0x3fc07d84330202) (w 0x26c0028009086a 0x1afc2bd86e9027e 0x3fc07d87b10066 0x26c04980050202)) (q (w 0xce21c8433072a 0x18b430680d70f01 0x1642b789e50106 0xa3415086bf0792) (w 0x130436e869b02b6 0x1b3404d84330976 0x40407d82190012 0x26c00987d880b3)))) (q (q (q (w 0x1ec4019867100b2 0x1ba408080ff01f6 0xc541e040598af6 0xf1427284850d7e) (w 0xe341cf841b131a 0x1f540d180830402 0x130c36e87f3026a 0x145c02c800512da)) (q (w 0x26c21b84390866 0x86400980090d9a 0x3ec3d880330ce2 0x15ec374810101fe) (w 0x68c0b6820080b3 0x86421c84330fe6 0x144b686dd08f6 0xcc338809b086e))) (q (q (w 0x40407f80fb0f62 0x1de4219857b0dd2 0x10d421980590db6 0x7c425c87188067) (w 0x3ec12984330202 0x1b8404d843504ae 0x146c27940598066 0x16602c84cc8127)) (q (w 0x24a08fc0130136 0x1afa049c4350866 0x147c357838b116e 0x1b3421c843314b2) (w 0x86401986e10012 0x3fc08080fb0f62 0x24c4fa86dd0ce2 0x10d42198779023e))))) (q (q (q (q (w 0x35419a862c823f 0x47c00281a7019a 0x40407d86710f62 0x24366809b01fe) (w 0x18b207dc0330dc2 0x34c066860d0eb6 0x3fe07d80090d9a 0x1d40f6839d037d)) (q (w 0x10e407985428203 0x87401986e1086a 0x1b6c15a869b01fe 0x147428d86e90d5e) (w 0x10e421983950a2a 0x3ec00486cd086a 0x26c00280330dc2 0x2404983948013))) (q (q (w 0x16407d84390866 0xbca004c0130136 0x31413f401381aa 0x1b3a019c2c300e6) (w 0xe4c10040598f16 0x26e22c827e8127 0x1ecc062c5d90f39 0x217c079c803099a)) (q (w 0x94406187e7000a 0x21ac19780bd1182 0x256c45c804d0066 0xb0c04f857d0afe) (w 0x3ca07dc0770102 0x39c00282bd038a 0x9d405e827f0156 0x24fc026845905aa)))) (q (q (q (w 0x15f420a87a7066e 0xbec04082c3013e 0xd2417a83010606 0x3ce0048797068a) (w 0x5e42518111009d 0x1dc07980fa809f 0x13c3d440f380e2 0x1614197404f80a2)) (q (w 0xc4c3f340fb8012 0x13c07d825104aa 0xec401980e7017a 0x13e03b80f300a2) (w 0x14f441684d90d89 0x1924161809f0476 0x27c002831502d2 0xe8403b80330586))) (q (q (w 0x9dc027807101e6 0x1dc04d80090e72 0x26e0048739068a 0x3ea07fc9bd06b9) (w 0x26c408832f0132 0x26e026807701e6 0x23a41bd80b51295 0x96c05e80c306ba)) (q (w 0xc5403782df10d6 0x1418b807101e6 0xcc02682c3013e 0x2d6027809b00ee) (w 0x20416e828d07a1 0x19b409a8803009a 0x13c00280770066 0x2d436882c3013e)))))) (q (q (q (q (q (w 0xce079809b12b6 0xb8c204857b137d 0x248204dc0d5009f 0x253405e80190692) (w 0x22e443582dd065e 0x8ec10a809b009a 0x27c02980d50306 0x1374204409b8586)) (q (w 0x2d617183050272 0xb7c12d857b01fd 0x3cc18a806f016a 0x134019831700e2) (w 0x94402787e6816b 0x26c00280e701f6 0x3cc161809f01aa 0x1dc026803300e2))) (q (q (w 0x221c1af404f816a 0xcc027857b137a 0xc540378071062e 0x13e1b4803381e6) (w 0x96204dc3eb0999 0x241cd40b58012 0x3ce004879681cf 0x40a07dc0090589)) (q (w 0x2441d40ff8012 0x47e004834c8207 0xb2a09ac0091475 0x2416c413f8012) (w 0x7c6004842682db 0x162204ac0090129 0x2439c42018012 0x6ce00481b284a7)))) (q (q (q (w 0x82212bc0091509 0x2420e42098012 0x36004800c84b3 0x13220cac0090329) (w 0x91c44240098012 0x11ec3ee4275848a 0x112c12382430f82 0x1e7a15ac66508ea)) (q (w 0x1a4215ec93d0066 0x40c15e42c58af6 0x5b6156816c8207 0xe2c05a834f08bd) (w 0xab610583290642 0xa8415e826f02d9 0x1a14287869282db 0x1a0c12282430afe))) (q (q (w 0x91412183748543 0x91412084568597 0x90c08483b285ab 0x24dc3484109848a) (w 0x91c12188e485b3 0x151434942f58d1a 0x90c120871085f7 0xc3e38886848607)) (q (w 0x6ca189c7dd0d15 0x15f416c41b38416 0xc5e396868885b3 0xca6122824709d5) (w 0x20c04387310c41 0xb2e1658692866b 0x19219bc20b0675 0xbbc15386650146))))) (q (q (q (q (w 0x28e19b83c50d26 0x15fc34988e50d19 0x28c34582470486 0x914120835a8147) (w 0x15fc16c868c85df 0x28c34482470482 0x1a1418180728147 0x4cc34542d98146)) (q (w 0x4b425c84b30c96 0xc0c33f8081062e 0x1a1416c86650456 0xbd4349412d8146) (w 0x1a2433f81b30d16 0x1a04346812d0a3e 0x90c051830e825b 0x1a3409682d98482))) (q (q (w 0xbd61818684825b 0xa5216cc2d90d19 0xb6433f82a30132 0x1dc205412d825a) (w 0xb6628c82c4852b 0x1a1416c82d50589 0xa54340812d0146 0x4b628c82d48147)) (q (w 0x4d2150c0a30541 0x1e840a683a90382 0xc3a0a6c1ab01fa 0x90c12080730afa) (w 0x3220e0c2a10d1a 0xd8c03782c582aa 0x91412182410a32 0x1a0c2a481c10d22)))) (q (q (q (w 0x90c16241c18146 0x1a0c3498549048a 0x70434080770146 0x90443d41c18d26) (w 0x431f86870496 0x146405186830492 0x180c0aa81c88003 0x4b4342800106fe)) (q (w 0x19942ab82450486 0x605186830382 0x155c2be82cb0d09 0x28c34181c10cca) (w 0x634080010d22 0x1a142f286550d25 0x199416e80f304a6 0x19fa079c67f0382))) (q (q (w 0xe3c221412d809a 0x4b415280f282ab 0xc4c00081550cfe 0x1a3412382430972) (w 0x70433285570542 0x422079c0a30d06 0x704332855700ee 0x433f80a30d06)) (q (w 0x3ce079864b0213 0x1a22096c1c10569 0x1a2c152886907ea 0x19942ab822b025a) (w 0x19fc05186830382 0x192c07986910002 0x134150868d0212 0x1a3417a80018cfe))))))) (q (q (q (q (q (q (w 0xcd434140f38542 0x3cc0e086650146 0x155c12282430766 0x28c34181c10cca) (w 0x1a3400084b7050a 0x612182410542 0xbac44a8371028d 0x2ec06180d90bca)) (q (w 0xeea051c08b00ee 0x14432580f38306 0x166c01a80a30cfe 0x2ec06c85e50186) (w 0x1a4a051c0770116 0x5b415e86830b96 0x130c345868d0d12 0x144325847b0972))) (q (q (w 0x19fc17582cc8213 0x3642f280a30212 0x166c05d80350186 0x90c12080770116) (w 0x180c1bd835a8147 0x91412087a501ae 0x405186810a3a 0x91412089e08213)) (q (w 0x405186810a3a 0x10a084c1090cfe 0x1c41ff815105e2 0xde41bd86910c06) (w 0x147412282470212 0x10e00080a30d02 0x19941bd8a930c05 0x2784116864b0456)))) (q (q (q (w 0x10e02186848147 0x192c4b780a30d01 0x15c404f822d0cca 0x28e12282410456) (w 0x426000851d05dd 0x9042bd87110d19 0xca4000412d8486 0x4b6096867e828f)) (q (w 0x5440d181470102 0xdec348860300e2 0x428e810906f2 0x54617d80008213) (w 0x51c28a812d0d21 0x434281a302a2 0x51c28d8689027e 0x1dc00081a302a2))) (q (q (w 0x4b634281090d02 0x76411c82210d25 0x1a0403b812d03a6 0x188406680a30212) (w 0x23ca021c6850086 0x9d2051c2bd00c2 0x15f434886930a2a 0x417d80430002)) (q (w 0x47c12880fa8003 0x61c0ba82b70afa 0xcac092820b0406 0xadc08f40438082) (w 0x9340f780ff0afa 0xcac092820b04a2 0x24a084c0430082 0x26cc1b6846b039e))))) (q (q (q (q (w 0x10c084832f016a 0x82c0ee808504b2 0x2aa021c32b0082 0xcb44d98473049e) (w 0x1940ad81ab074e 0x4941058043004a 0x3ea020c0410656 0x2d4136832f0afa)) (q (w 0x10e020820b010a 0x3dc23982a50711 0x9342bf80938962 0x944042834103ba) (w 0x4262be820b0086 0x3dc1b581cf13f9 0x7742bf84b10126 0x94404282590682))) (q (q (w 0x15f41058043065a 0x9403240438212 0x15fc05540658086 0x1942458255010b) (w 0x43c0ad40938086 0x2ae10584410356 0x2ac0e6802d03a9 0x9c41b383ad0416)) (q (w 0x2d4253857d01f6 0x19424580410416 0x212016c0930086 0x10c032848b049e) (w 0x82c3d580b48083 0x24c0328041005a 0x1060338676805b 0xed2021c0d90f8d)))) (q (q (q (w 0x210c01d40658e26 0x10454a40858416 0x26ec18640418456 0x62c3af40938006) (w 0x36603783608157 0x69207dc0ab0371 0x178a084c75f0132 0xd840378109058e)) (q (w 0x98406185710cda 0x15fc04f822b0ce6 0x1dca084c22b0cd6 0x15c4115867b0a76) (w 0x19cc06f857d023f 0x3ec24b81090082 0x424020849b0456 0x3ec061809f092e))) (q (q (w 0x2643e641098456 0xb0c03b8333024b 0x19a2096c75f013e 0x1d7a034c22b00d2) (w 0x252c47c4125824a 0x424034812500e2 0x8ac07d812d0006 0x7b42d341098372)) (q (w 0x8ac4a584ee824b 0x51e11588fb025b 0x42608482950371 0x1d7c025887f0371) (w 0x544038814682a3 0x19b408480fb0186 0x45c33d41098456 0x426115866d0212)))))) (q (q (q (q (q (w 0x1a40eb826101b1 0x6dc0f981bb0006 0x37c339809f0ae2 0x54611580fb0212) (w 0x1bc03b83430005 0x1804339815103aa 0x19ec07d810901be 0x96c3b841518456)) (q (w 0xdc4034807706da 0x19ec0a88105023e 0x10407d80df0ce6 0x15f411581090afe) (w 0x252c15941098212 0x12c04c82950fc6 0x3ec061857d0cda 0x4243af8111024a))) (q (q (w 0x53a0a8c1b90456 0x4440a88155883e 0xa0a8c75f0212 0x1bc07d806905a6) (w 0x804429859b029a 0x53c4e3804b0fc6 0x4243af8111083e 0xc54102406982a2)) (q (w 0x6ac51c81c300d2 0x271c3f1814f0402 0x424088804b083e 0xf0c0dc40698ebe) (w 0x12c3f18853004a 0x3ee034875f0216 0x2ac061814711f1 0x7ac0ea80770372)))) (q (q (q (w 0x1d7c034810b024a 0x1dc04940ab8456 0x42c0ea806f00e2 0x24e115875f00d2) (w 0x102084c22b0ce6 0x249c034411f823e 0x26ec08f81478ebe 0x2ac08481e9036e)) (q (w 0x8ac03480fb0ce6 0x1a408588828157 0x24e04980fb8ebe 0x15f433685090259) (w 0x24c09281d500ee 0x1d7c034810b0ce6 0x51c07d822b0082 0x103411f81808127))) (q (q (w 0x3ec0498a39147a 0x1d7c034810b0156 0x10f41be83e480d3 0x10441df840f018e) (w 0xfec1118481004e 0x740a08207004a 0x10b451c8115021e 0x8b412e81af072e)) (q (w 0x27b2049c069012e 0x10f401580c3100e 0x1f0c05e86630c3a 0x7c107813700d6) (w 0x8940ae825104aa 0x9fc1ed81d101fa 0x25c049819d04f6 0x1872035c069045a))))) (q (q (q (q (w 0x25432d83c5145a 0x12043318429111a 0x67407b806b0282 0x552055c22d00d2) (w 0x3fa055c0ab0222 0x25c0e3883d0282 0xe5c0e9810f0752 0x1ac0558399035e)) (q (w 0x20f43e1406b80d2 0x24c0ce84130282 0x1a404b822d0902 0x8c421484808127) (w 0x8b404983970302 0x554006409380d2 0x1ac02080930222 0x15ec16b866080d7))) (q (q (w 0x125432d8a2d0082 0x58430e8315078a 0x74404a89790806 0x166c2408663003e) (w 0xb8407b81410166 0xa2c4b781350346 0x8b403580771306 0x3dc1c8404180d2)) (q (w 0x3d4089831d03a2 0x25bc0ea84630166 0xd5403b89830516 0x1f0a035c04100d2) (w 0x8b424080690826 0x111c32d409380d6 0x15c404981cf070e 0x193c13080690aea)))) (q (q (q (w 0x104116865900d6 0x1a2049c105013e 0x12341fd40958f86 0x754330806f00e2) (w 0x1a42b880930276 0x1964035864f04c2 0x24e04f8041045a 0x2f41df80a51185)) (q (w 0x109400e8025072a 0x25c17f80b9085a 0x1a402b83a901ee 0x1f3c02bc0930082) (w 0x111c37a409380d2 0x15c400386bb13ee 0x1e04f82c30aea 0x1c36089d10d51))) (q (q (w 0x5143c7842d052e 0x27c2ba85710562 0x414035804100d2 0x25c04981cf00ae) (w 0x15c03488bf00d2 0x10604b8068800f 0x15e00381b70005 0x97a035c14500d1)) (q (w 0x209403780ff1002 0x6dc2b8819d0192 0x50400380570082 0xef2049c22d00d2) (w 0x27c16180c9012a 0x8b402b804100d2 0x24c32c826101b2 0x15c04f857106fe)))))))) (q (q (q (q (q (q (q (w 0x8b4003807f07f6 0x79c07f405780d6 0x50402b866103d6 0x1ac0038069045a) (w 0x104c2404057803a 0x8b400381b700d2 0x104034842d0182 0x84c034406b80ae)) (q (w 0x1fc0e5806a80ff 0x1ae003804100ae 0x1c10981cb0f9d 0x1ac020806900ae) (w 0x1dba020c4cd000f 0x15e1c08121035e 0x1a6003802f0471 0x1332035c1651141))) (q (q (w 0x18a03fc00714f6 0x1c3c182390236 0x24e00382aa80c7 0x19dc377871301e1) (w 0x27e00387e8812b 0x2ae38980a70709 0xeea059c12f098d 0x1c11e40b9806a)) (q (w 0x3d6003823a81b3 0x1e2207bc0070471 0x1c4f240fb800e 0x16003800481fb) (w 0x1d52082c0070f6d 0x1c1a54109800e 0x45600388628227 0x5ba000c00103c1)))) (q (q (q (w 0x1c4a8411b800e 0x4960038816823f 0xf5a04dc0070135 0x1c032412d800e) (w 0x1e003846e80cb 0x1d32048c0910859 0x7441d441358a32 0x50628a8040826f)) (q (w 0x1020a2c2a502b5 0xcc1e141478a3a 0x536151809906ee 0x19da0a7c92f0081) (w 0x15ec37d415193de 0x57642f850282ab 0x1020b6c3d50081 0x3c020416f8702))) (q (q (w 0x606262804082eb 0x1c220c3c4770081 0x67637a85170af6 0x1c0a0d2c1d901ed) (w 0x22c32441b7896e 0x24c09541b9812e 0x147c0204093839e 0x1dc049412b8d76)) (q (w 0x1bf437a8099017e 0x8402587e3084a 0x202c17985fa8127 0xe9c2be81950db2) (w 0x145c0ce87090e06 0x24c06180410a36 0x1f8c37a817b084a 0x22c3e280210096))))) (q (q (q (q (w 0x24e04b809908ee 0x5f40dc80c301e9 0x2ac095419d8f8a 0x2fc14f877d00ee) (w 0x1bd404b809908ee 0x126414e849502be 0x8402587e30046 0x24a055c19d0f8a)) (q (w 0x12c3f180ab146a 0x35420440938042 0x102029c053020e 0x5f406c40ab8eae) (w 0x4ae5308040820f 0x179a0afc2f10081 0x1e92028c04500a2 0x4740d0419d8186))) (q (q (w 0x179c0ce81a0823b 0x22408e8005098a 0x22606a83fd01a6 0x1426283a10c45) (w 0x22406680c306ca 0x1d9425b852081a7 0x34c210800513fe 0xe8a069c3fd0186)) (q (w 0x33401380c3008e 0x56a044c0d30112 0x20402040cd9446 0x4760a4842e81a7) (w 0x2640258911119d 0x476005811d054e 0x1b12000c2790001 0x1a9a0adc697096e)))) (q (q (q (w 0x17120cec703096e 0x56e0ad83c9036e 0x1020b8c1711135 0x9b405a41b78842) (w 0x70623c80408377 0x1861b6806106dd 0x1b3a0c0c1810ac1 0x80206ac5f101aa)) (q (w 0x49e0bc817b024e 0x1020c9c1930009 0x43400241c383f6 0x74628c8040821b) (w 0x77633385130d4d 0x78c07e85590269 0x1207ec5190082 0x86408a413591fa))) (q (q (w 0x51e0a3800283c3 0x79e33586690eb1 0x226a0f4ca770081 0x79c3364127824e) (w 0x1b5c08486d283cf 0x7b407641098d9e 0x80e10a80f481db 0x12031c17f00c5)) (q (w 0x5c4093417782ee 0x192407b41278222 0xe0a0b8c00d03b2 0x3410580850396) (w 0x163c0e8800282ff 0x7460f180b68397 0x392103c4010c45 0x332110c6a70b8a)))))) (q (q (q (q (q (w 0x82c15281ef079e 0x245423f8259057a 0x4441b940cd8416 0x4ce09980048447) (w 0xdc41bc82bd0005 0x8ae0c780d8844b 0x12116c4b90225 0x19244384127824e)) (q (w 0x1a9a11cc67d0c3e 0x17211dc5e70c76 0x210c2fc88330052 0x140c0be8183054e) (w 0x2d4233832b04fa 0x82c48a83210582 0x5fc0024029855a 0x456324811480bb))) (q (q (w 0xdca0bfc17d0a05 0x664002423d86ce 0x9060d386a68333 0x7a2121c1fb01a5) (w 0xe7c2e641e987aa 0x9161e68a510432 0x1b3a0f4c3eb03d1 0x8ac2f142478afe)) (q (w 0x184c0f180688457 0x92e26086228493 0x93607388650169 0x12128c4d10009) (w 0x45c51f425394a6 0x9660f8832484ab 0x140a055c58f0155 0x904350425f8432)))) (q (q (q (w 0x46e08d85d884c3 0x1152135c26b0009 0x7ac119423d847a 0x99427082be8467) (w 0xdb419381ba84cb 0x12dc36941bb86d6 0x132c333426d8d32 0x6ee07381ba84e3)) (q (w 0x93213aca090db1 0x2d413480e7009e 0x39e08e8004809f 0x62c002411d8842) (w 0x26415382ba8317 0x9a62e288a4849b 0x9e61b882bd0e3d 0x18ba056c0ad0009))) (q (q (w 0x342125c21b0496 0x18042f186670ba2 0x9e613c89be81a3 0x19f207dc0fb0db1) (w 0x42c002427b820a 0x5260a480048217 0x120bcc1790009 0x444002417b82f6)) (q (w 0x9f60b2871a8223 0x12025c04b0009 0x4f40024045808a 0x9fe0b28802827b) (w 0x12142c7e70009 0x5941ab428b883e 0xa764e38004852f 0x1214fc7d10009))))) (q (q (q (q (w 0x1f8c00242a187e2 0xaae50380048547 0x12156c7790009 0x2a4400242b1947a) (w 0xad63dc80048567 0x1215bc8930009 0x249c00242bd8f9a 0xb164f88004857f)) (q (w 0x66a163c7810009 0x644002416582ca 0x66e12b80048323 0x1212bca390009) (w 0xd9400242cb8762 0x19e0338004859b 0x12169c9ff0009 0xdc002415382a6))) (q (q (w 0x360068004806f 0x12004c0090009 0x128c0024195832a 0xb5e238800485ab) (w 0x1216cc8530009 0x24c002426384c6 0x3b607680048127 0x12028c0510009)) (q (w 0x5c400242238446 0x8ce119800482e3 0xa002c7e50009 0x5340c342dd8b1e) (w 0x1af2175c27d05c3 0xd0213ac6d704ea 0xbbe153824d003a 0xf2027c307009d)))) (q (q (q (w 0x8ac33b405380a6 0xb3606e82cc8457 0xa2a179c0db05a5 0x8e0118149006e) (w 0x5a201bc0c305a5 0x7fa166c1a1059a 0x105c33b40898112 0xb4e229866a83ff)) (q (w 0x40a17ac2a7106d 0x98a081c26f0252 0x33c30c4129811e 0x49437d42638bf6) (w 0x20454b810884df 0x1b410180ae8213 0x3ac0c481b51022 0xd44163817d00aa))) (q (q (w 0x140bc8071002e 0x44409382a305b2 0x2762084c1091292 0x5d20fcc31b03f2) (w 0x80e08482b30526 0x53436083c90ac5 0x1bd410c849d001e 0x1e5428d86cf0ce6)) (q (w 0xacc08482030b52 0x66e16a819a8407 0xdac4cd81b10a85 0x7b403a839d03aa) (w 0x11140c880eb0bde 0x1dc2cd80bf05ae 0xf9c1fb41b19292 0x73c10280eb0522))))))) (q (q (w 0x6540bd803300e2 0x6414c829f044e 0x140415a819b004a 0x10941d381b10e7a) (w 0x80c4a4814d0566 0x89c05740198212 0x6d40c480eb00da 0xd4400b80551022)) (w 0x5ec0bc8005058e 0x4444a480ed05b2 0xcc1090032 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297135835857889432578336325656),(1,1753174),(2,127007217270830),(3,1080990362594361391),(4,1049437680767713326),(5,15772385499),(6,1085494516138262574),(7,16711630971),(9,62128917282833),(12,8855446075509051867168),(13,123709487775768),(17,1058459722288357422),(19,1277980),(20,22655962938329229080108146283099488694282756677664),(21,136901748482199),(22,1058472921126355058),(23,1080966175620202557),(24,614088988508725350115566018586),(27,10536468513),(29,129207784095886),(30,102264246067216),(32,8188248174),(33,14429692049),(34,9731956782),(36,119859250684024),(37,1171502),(39,7933032308978427805810),(40,78620316254224),(41,62266542547535346768027736),(43,131957099815024),(44,1053968771675185248),(46,9150670557278253236270),(48,981902929555538035),(49,2474736252199820223818135375265824),(50,9187559539075588767862),(51,1531950),(52,8855274910680699306016),(53,126455783800879),(57,12550291534),(61,1053921485226065969),(62,8486511148949247336539),(63,8855274889790180163694),(64,1695867),(66,129208119640178),(68,1080987063320698913),(72,102815746990194),(73,10402889774),(74,8855473096557060841584),(77,102262501171310),(79,1080990368231538806),(81,8523377664983972364403),(83,129208119681138),(84,544988884380098577),(85,1117019159613259809),(86,15772434478),(88,136354878144609),(89,594278926303588081232192471065),(90,14228750536),(91,68723436617760),(92,5534667297335940603936),(98,9150548896305096556576),(100,102814673191026),(101,1116978479159509025),(102,8892389116448660381810),(104,74961001712418480406143034),(105,13892501614),(106,1035951069262037025),(108,3758489632),(113,131956831641711),(114,4612231019409416093728),(115,131957167710254),(116,539789010548616072404778049552),(118,136904701059118),(119,963885227343355936),(120,63229301415995),(121,5534518643912547115022),(122,4026925088),(123,4026990624),(125,1008872844702892128),(126,4612231014461949534233),(127,12081004712),(128,1121523864993734771),(129,1121523315238363278),(130,68727396507755),(131,11878727712),(133,11342766126),(134,1121523314097201198),(136,15503515694),(137,63229301317719),(138,1040433778973876256),(139,15436030049),(140,75264635327072511286501490),(141,6272532564935394680864),(142,1080993117883711599),(143,66524480274457),(144,15704932475),(145,109962371203209),(146,67078129016879),(147,127003660501038),(148,120407060521006),(149,1053955570690605103),(150,119854485848151),(151,1080987069696835665),(153,129208120107054),(154,1040455773099507758),(155,14698381499),(156,123155504037921),(157,136901748523174),(158,11611234350),(159,127008023109782),(160,67078330409070),(162,1058470171139014824),(163,117655932395630),(164,15771983918),(166,1794255),(167,8855473100950812360814),(168,8855491099954145361978),(169,123705394077742),(170,132506855604330),(171,8855486620552029077654),(173,8855419053356499083357),(174,1080943079433035808),(175,119854687215726),(177,14698094737),(178,131953543487535),(180,123155772538913),(181,3947959048583220944910),(182,1117019159613300846),(183,128650780237934),(184,72846303865298761837559840),(185,1035941174194331672),(186,136901680873582),(187,96768432914478),(188,96768164479022),(189,93469629595694),(191,97310805975072),(192,67707446605563026588688417),(195,119859250643054),(197,14698151982),(198,129208053096635),(200,932333643954790446),(201,132503030833198),(203,36225641418078197049764358956226306065),(204,132506654482478),(205,113811534512174),(206,131955220775023),(207,1053944577050763280),(208,123155772473377),(210,12415631392),(211,563012079788089376),(213,12148170866),(214,101713214660640),(215,12550824050),(217,1058472920723611762),(218,131953543487632),(219,1080977168454828079),(220,1269821),(221,8523382168583398432918),(222,12685058214),(223,75264192533156596718682227),(224,67707889516584074595909665),(225,1117010363520278638),(226,85772108693537),(228,15100756121),(229,67078330368033),(230,131957033328807),(232,563016477834477593),(237,8855364976076176875535),(238,7600896294425989857305),(239,120410953375858),(240,1040400240983105568),(242,1053944577856069660),(243,74961665939354409704570912),(244,9150666050926826905658),(247,1017933376915939442),(248,8302003222002040750194),(250,9150620974244126236731),(252,20273120544812656402614583544974491707),(253,136353804116083),(254,136905640812658),(255,8855274891989404303407),(256,98967926169768),(259,62265435531203597417693216),(260,1067469673812541582),(261,129208120270962),(262,508950193299922958),(263,842272098311438490),(269,4612231017210728374301),(270,977343248056573984),(271,15100747918),(272,539804121272784000783433039904),(273,1040433778571239470),(274,1040445321497026649),(277,8855274904080005660704),(278,517976085662195759),(279,436899747497443360),(280,15705333875),(281,1121498573138976814),(282,43433863757841),(283,134705409581170),(284,6862891423489994793018),(285,7600707119599589908512),(286,69823804979456082401607795),(287,124808731189362),(288,7600567508011141423136),(289,1117010369224532078),(290,74961887246224700763660380),(291,132506587021408),(292,72542412068318283310170144),(293,4665464287288788970168875716714555),(294,129207314858099),(296,132506923425838),(297,1058472370632253486),(298,1035951073422942319),(299,127005942497326),(300,71032693905580362717839474),(302,103366643630194),(303,562982392235941920),(304,8855364939788736389152),(305,83572548403233),(306,4612222010011070980125),(307,594281947880123246812879773710),(308,65894057772544545421639712),(309,129208119574574),(310,1080987069696565344),(311,9150638969951005622319),(312,1080977172749738042),(313,1035946125889749142),(314,74961665939322519102947387),(315,120410819158130),(316,9150593980686123450457),(317,837734409461129274),(318,131956831281199),(319,131957099716655),(320,927827290380279867),(321,102264782938136),(322,963884683359748142),(323,4169446095851635728398),(324,113262180917326),(325,15771942958),(329,131957100691567),(330,14698602610),(331,1035930178943868975),(333,130304812941468),(334,11812519982),(335,113809789468718),(336,132505043951662),(337,127005002678318),(341,123705125642286),(342,127558852821038),(343,14429937778),(344,127008022921262),(346,10738679854),(347,14429667374),(349,986405979695562867),(350,10335993902),(351,16174620718),(352,1017933926604423282),(354,129204428611630),(355,113810192154670),(356,15705260155),(357,129206509035566),(358,1085490665967960097),(359,1117015862554853409),(360,1117016966630621298),(361,65893319920795995079131168),(363,10537320494),(364,91269868142638),(365,74961001577306090384318496),(366,704545),(368,113811936690286),(370,436899196936232992),(373,8855473097106816679983),(375,1058472920723669135),(376,14630740083),(377,15100780590),(378,131957167767771),(380,10738671758),(382,113810192122001),(388,10268844174),(389,1117012562409168989),(392,13960339606),(396,9150422809263519162400),(399,837755302798901281),(400,1085496717980950733),(401,136903292002418),(405,1058473471284658290),(408,1121520566459342962),(409,8486484176836486152307),(412,294664187425529203101050404882),(414,702640715096104976),(419,114905475416096),(424,13960339627),(425,127008761258150),(431,531473140380483606),(441,102265722683507),(448,15704481907),(450,131957100494959),(451,15772115122),(459,102816686588018),(460,134154512982130),(463,563016481593065532),(464,1286289),(466,123709487784078),(467,136904365744242),(468,12617998450),(469,126457662529583),(471,950326597759229978),(475,118209647943794),(476,1080947483117223969),(477,5534518644463309684750),(483,126458199466099),(486,1035941176476033082),(489,74961444524348241982791712),(490,136354877857907),(492,8855491099958440591418),(495,1035941171979771982),(496,1117005965272440910),(498,8080583716078418067488),(500,508960090113040416),(501,12483256435),(503,14362304627),(505,508960090381475872),(508,15101288593),(511,120407060586646),(514,74961665921305920362217504),(515,53332488618016),(521,986405978688839795),(523,67078129066031),(528,131955220668463),(529,1008908579367706720),(530,15705358563),(533,1286297),(534,102815746965618),(552,14362271859),(553,563003285842821152),(557,1117019163908300858),(558,981863890114289680),(560,806211407535628314),(562,1017933376915988594),(564,7600896313666168029216),(566,8043708243427744768027),(571,14631256187),(574,123157785567328),(577,7600761199081552543776),(579,1008908577555218464),(580,8855446063958139985952),(585,74961665660079549385949243),(591,4612231007314721300512),(592,1008908581581832225),(594,9150566931048664883227),(597,1053962167894270027),(598,680108420758126662),(611,436896997979717657),(615,549504032906371119),(617,9187518997882849403052),(623,539798077787402087802549428256),(625,45338776875055572148551697),(627,129208053055695),(640,126458200187035),(641,32988570443808),(656,1008919576698273825),(658,8486430117692468551751),(659,1053962166686457949),(663,563012083009683516),(667,15100805273),(669,1116994972370288697),(670,62126433886240),(671,1117019165250478158),(679,837748698749599760),(680,64878904459323),(681,481939042305957930),(688,1008919575892967457),(692,981870490875019297),(697,65894057736515748738318368),(699,481928594797748241),(700,436899746691678225),(705,123155839647777),(710,1053962173397459034),(711,1761313),(712,9150639005135377129515),(713,15101255825),(714,74962034874220488720056367),(715,128655343722619),(716,15100780694),(717,14429667470),(719,15704998011),(720,8855491099955487432747),(721,53332421574685),(727,102816485294234),(731,1117010369157455950),(734,1008859097048940576),(735,436899197137412125),(740,563003285104230429),(742,1117019165250486383),(748,68723436552224),(797,562982392168710161),(800,1117024664419229808),(801,64878568759355),(803,1117021365884346474),(804,12483526717),(810,563003283695067153),(854,70730425570698809547391072),(856,1053965471932342368),(886,981870487184031777),(892,1116971880478548015),(903,698125018626482258),(905,131956832059503),(910,30789479956497),(915,119861331804371),(919,963853891463290969),(925,436897547668422673),(926,1035945575932575886),(928,1035947775424913498),(929,126458199507063),(930,1117012568717582426),(931,8855419025868775497821),(932,1080949679992578107),(933,10537353369),(935,128657491705979),(936,1117010365802012700),(937,8043708236831480209423),(939,136354878636151),(942,1117024663345487984),(945,1085496716839960746),(947,128656685891695),(954,5313220801711062056992),(959,10738679961),(961,32989308649504),(962,4612194978517702271008),(963,1116971880411979792),(966,1117024656970113136),(967,120409074057386),(968,123154899664974),(969,4612231017210325721117),(972,1085496716839960731),(974,136353804157047),(977,1117015867252465760),(978,13892845725),(979,13893066912),(983,68725987016733),(985,1117010367815278650),(1008,32438814482449),(1014,563003285641101341),(1018,981897980947685454),(1019,8634112177563386011744),(1024,896281202939060246),(1028,1053965465556877359),(1029,123159933321309),(1030,129206173802669),(1031,539798077492263185423331180576),(1034,15772123323),(1039,995399433578709153),(1042,102816753819802),(1044,644071377401937999),(1049,8265127745504016564378),(1056,15772434587),(1057,15772434575),(1059,436899196600541213),(1067,508967234186854414),(1068,1121523315238314134),(1070,4612122917624323768337),(1071,131951059410991),(1072,14765744330),(1076,1040449725315760270),(1081,1053968771004162154),(1095,563012079787966481),(1099,563003285842886688),(1107,10738679953),(1118,37783396511004687499485216),(1120,15100756113),(1123,119311374598343),(1124,542264285204920222572702072854),(1127,131957301944492),(1129,32438814507037),(1131,1040455773166624934),(1137,120409141239986),(1140,8855446079355061403737),(1159,1040455773099507878),(1162,132506655146153),(1169,539798077934985047591614906426),(1173,120409141239978),(1175,1080990368768385136),(1180,13892796566),(1184,1035945572509343772),(1188,13892706350),(1197,15772287183),(1206,15839617250),(1217,1761440),(1218,136904701657257),(1220,9150512881256066572303),(1234,1117010364996706320),(1239,981886983012835344),(1244,14430101658),(1247,1117015867252736089),(1252,1310873),(1263,495422350444281870),(1276,8634040080387332194393),(1281,120960977207453),(1287,8634098664021563957402),(1299,9150566931049000927325),(1311,1035951073422860384),(1312,136904432885932),(1315,549472143847800858),(1316,128658296397871),(1320,126457662636143),(1322,128655343706227),(1328,128656685785135),(1338,1035947773545898086),(1341,1080966173405634672),(1342,1117019166458437728),(1344,3947959048583220944913),(1355,16644964449),(1356,10335994001),(1361,1080983769819603056),(1362,9150422796068909867040),(1363,136351925100664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x163c06185010569 0xb6416340338032 0xcc02ac1110096 0x15f400cc0190186) (w 0x38c040816c8067 0x642be82cb053e 0x1b412c825280db 0x1b600c89490596)) (q (w 0x204149803302d9 0x7c4188403380da 0x15f43ab40af80ee 0x20401980af0082) (w 0xce03682930032 0xb641a88415058d 0x64088894902f6 0x7e436840198066))) (q (q (w 0x19b402c87f70d7a 0x1cf414685010162 0xce1ea80810006 0x8e1658023053d) (w 0x53401982a10b35 0x252400c80230afe 0x66a011c0190af6 0x6415f80ff0326)) (q (w 0xb5c0c880ea8067 0x1dc2cd83b7017e 0x53401981ef1292 0x6412884250afe) (w 0xce09980238046 0xd4c14e84d70509 0xcc11882ad11ae 0xce01181110032)))) (q (q (q (w 0x4444a4810702f1 0x8c019800d03b2 0x15401140198032 0xa5a00cc0190186) (w 0x9f40b6402380ee 0x1a019c0190102 0x15636b86cf0a2e 0x154273807704b1)) (q (w 0xcc00c8081152e 0x191c0034033809a 0x1c26781fe800f 0x1e00c80810066) (w 0x1e0a019c0710775 0x1dc49c808b03ea 0x190422d8757030a 0x2aa003c019000e))) (q (q (w 0x64003808104fa 0x156045831e800f 0xa944ad87991271 0x91a02cc75700ee) (w 0x34c26186f3022e 0x166003801900b2 0x6402c8a4901a5 0xbdc02780ea80b3)) (q (w 0x22c2bf80bf060a 0x1dc49c804d0622 0x1c02c83d50eae 0x13443480ee800f) (w 0x13e00382a512b6 0x1c02cc077027d 0x35c3c882f880db 0x2ac08f860a8157))))) (q (q (q (q (w 0x13c13a86d90432 0xb0c0a6806d03ce 0x9e42158492809f 0x1b5c185831b045e) (w 0xc0f3804f0d92 0x1c21d814d00da 0x1c0d980cc809f 0x1842027c581009e)) (q (w 0xe8406b85f30152 0x8bc1e586310f4a 0x1b0c00382250032 0x64092814d009e) (w 0x13c00c826f0102 0x2024020406d8102 0x204027801900da 0x1dc0a680a280db))) (q (q (w 0xb7c03788008147 0x1652054c04d0622 0x10ec00c82790856 0x1d1444b8519000e) (w 0xc3d1814d0f3a 0x1c027806d00b2 0x184c026821e809f 0x7fc20b870303a2)) (q (w 0x1b602780810032 0x186430487930bf9 0x13c2bf806c8157 0x1c04180895a80db) (w 0x13c00c8709034e 0x34a057c06d0cf6 0x1b405786fb097e 0x164001406d8032)))) (q (q (q (w 0x2be03680070a32 0x1c040c280590189 0x1b4057867b0afe 0x13e0038019009e) (w 0x1661d082f902d1 0x6840b4807105f9 0x1b606187a50186 0x2be32489230cf9)) (q (w 0x2bc06385370155 0x1e940a6802d004e 0x1c027806d0186 0x1b2411687008157) (w 0xb416e80190156 0x1c027806d029a 0x1e027806d0afe 0x6413f80810395))) (q (q (w 0x185a003c04f000e 0x32c063804705f2 0x30c3d280070c6e 0x13c036857f009e) (w 0x11e1758018800f 0xcc4421820912d9 0x12e40a3404f854a 0x26141d381448157)) (q (w 0x9fc17040af8416 0x32e324853c818b 0x640238023078d 0xdac1c782088047) (w 0x13c11f8021092a 0x1ac49c82a5009a 0x8c00c84e700ee 0xf240a84023800e)))))) (q (q (q (q (q (w 0xc2cd866b0372 0x19f428f804d029a 0x11c01186730cda 0x20c0dc8460809f) (w 0x3c03b859b00d6 0x64003804f009a 0x86403e852e80d7 0x21cc3a187410a3e)) (q (w 0x5340358003125e 0x8e0238023009e 0x256c0a682e305a5 0xc2447440478cfa) (w 0xf242ec822f10be 0x21a420b86c50e06 0x11c152804d029a 0x1c00c8489001e))) (q (q (w 0x28c00140478046 0x2bc01180470a3a 0x314023c023000e 0xe841ec404f8032) (w 0x19f4335880f0792 0x6e43c1406b829a 0x18e41d0877480fb 0x24e4038872f0b46)) (q (w 0x6140a686cb00fa 0x1ac2ec806b0032 0x18a035c019030a 0x176410c86df0a3a) (w 0x1ac33b87030b42 0xc00c8007001e 0x134081804f0912 0x1c00c80470046)))) (q (q (q (w 0x1c2be80070af6 0x642be806c8033 0x6b40df4007800e 0x19cc10e86f500ee) (w 0x55c0ba83df0a36 0x1dc54b8233000e 0x14200cc0770446 0x12dc135815b0026)) (q (w 0x1c00c8713023a 0x1c4c0f0819c8027 0xc28e817504e2 0x4e54b80070026) (w 0xccc03b80990579 0x8e03b80070033 0xab411e854106d5 0x1dc01181110562))) (q (q (w 0x51c0098231152e 0x3c0038013070a 0x44400c4013952e 0x66003807706e6) (w 0x5f4025814902ed 0x252011c7030bb2 0x8c2009c013000e 0x4c08881350516)) (q (w 0x17b2009c0070032 0x17640be818f058a 0x640a340478db2 0x1c009826d0846) (w 0x13605c859a8027 0x132027c00708d1 0x1dc0c280cb0116 0x1c009804d8842))))) (q (q (q (q (w 0x295412682f080a3 0x14740038013036e 0xeea028c0510006 0x1dc01a803f10be) (w 0x10843c6855080c7 0x14400386770026 0x108407886ee80d7 0x14400386770026)) (q (w 0x217c12f870280db 0x19dc04c859b007e 0x541a3805a80fb 0xfc021859b0e8e) (w 0xeea00ac17d10be 0x22e210808383b6 0x22c02187490a05 0x7340808123002a))) (q (q (w 0x1b442c807d00c2 0x19dc009807706e6 0x560358051000e 0x1084001851d00fd) (w 0x1440098015000e 0x108427185ec802b 0x14636981850d32 0x142035c8d30c51)) (q (w 0x19b403b806b0086 0x543698185000e 0x1b4c21180ab0026 0x49a009c013002a) (w 0x1c03240158096 0x1960ef827280a3 0x9cc18a870f056d 0x46c049406b80ee)))) (q (q (q (w 0x8602582b70042 0xb5c405806b0ae5 0x1c0328077000e 0x4c54b800f00ee) (w 0x2a5a035c077002a 0x4a42f8405180a2 0xba42e4888f1282 0x147c3a186730d3a)) (q (w 0x1ac001800700a2 0x1d043c2869c80db 0x1b4028851f0e86 0x1460358003000e) (w 0x2408c88c70219 0x6ac11f82370402 0xa8c09e8a4104ae 0x54487804b053a))) (q (q (w 0x1ac54b80510222 0x192004c013000e 0x1ae003805180ee 0x136003804d0011) (w 0x199a036c007036d 0x1f600480070482 0x19ac047874b0c01 0x14f41e48649098e)) (q (w 0x1fe174867d07e6 0xfa4045c1a70e5d 0xc03e807f00e2 0x153a04ac009009a) (w 0xd401c80bf01ba 0x1fc0c2808b0776 0x1084026800300fa 0xfa404a8009000e))))))) (q (q (q (q (q (q (w 0x8c33b400980fa 0x211c31940238012 0x1c0c229812f0086 0x1dc03286c5051e) (w 0x4c33b814f0d42 0x1c1c28a97001e 0x13600480230dee 0x134c3628a0f04ad)) (q (w 0x1416c813d112e 0x1c0c487804b0546 0x54076807711d2 0x2a5c011804d0222) (w 0x20a011c009000e 0x76c0b5404d90be 0x211c319804310be 0x21436286f7051e))) (q (q (w 0x1a8433b8077052a 0x4c0354065800e 0x19dc42f85d880fb 0x9ca03fc0230012) (w 0x10c3198087075e 0x3c36283c900fe 0x1c54b870300ee 0x10e03e80090cee)) (q (w 0x53a03ec0991531 0x8c21080090086 0x3e54b800f000e 0x8c00384210099) (w 0x13603e80438012 0xee105803f0075 0xa3c42383a10c65 0x134362803b0dee)))) (q (q (q (w 0x1a8433b80130086 0xee0078009000e 0x23a431987af0e05 0x3c032803b00e2) (w 0xe8401180090026 0xec03886130166 0x8c00780650006 0x2600980070012)) (q (w 0x1b6408280470da1 0x1b3c33680030a3e 0x1b4a007c0090da6 0x24336800f0042) (w 0x4e0c28486801f 0x3e00486d3001e 0x44414e817d0b79 0x4c00780090cda))) (q (q (w 0x7a2004c0090da6 0xf5400387130aa2 0x27a007c0090afa 0x2640a94013800e) (w 0x39c13d86748043 0x8e007806b0eae 0x67c0f2807b0fc1 0x62a01dc0410aaa)) (q (w 0xec011404381b6 0x10c01080070e26 0x3c035875701ce 0x1c415e40218012) (w 0x1a40f186130132 0x2401087010086 0x61a010c0090afa 0x8e01080070e26))))) (q (q (q (q (w 0x5dc0e981b503e5 0x2b411f83a50216 0x9cc025828b0292 0xee03b82ab000e) (w 0xadc049888f01d1 0xaac179803b0c8e 0x1d5c320845b00ee 0x2400380230a7e)) (q (w 0x242be8021001e 0x14ec01c8032801f 0x1c4c333822b0bc6 0x86007885f000e) (w 0xfe4010800704c1 0x280a011c009001e 0x215a019c0db07ba 0x7dc10b85df0072))) (q (q (w 0x1c38980410a7a 0xcc0108023001e 0x572011c00907f2 0xfe40198023005e) (w 0x1c4c0ba800f0012 0x137c0244023800e 0x924380402f882e 0xfc1d082f9005e)) (q (w 0x24007802301c2 0x155c3a983ba805f 0x217c3898077082e 0xee010800f000e) (w 0x29d42ab8197135d 0xec00180130fea 0x4e00780070042 0xbc0098aa30081)))) (q (q (q (w 0x5d401180070e26 0x260a009c0070e26 0x1d5c004802181b6 0x7d429e40238026) (w 0x3c320845b0046 0x3e004857d0026 0x452009c04505b1 0x8e004800f05e6)) (q (w 0x1c0400a80710491 0x3c00482f30046 0xbe004857d0047 0xba01dc0df0a6d) (w 0xbd40164043882e 0x11600780090416 0x1c33384e30bc5 0x1142cf4047830a))) (q (q (w 0x112021c04307d6 0x10c036805714f6 0x1454552402f805e 0x1dc2c980468087) (w 0x112023c56d0f66 0x10e01780230086 0x11c2c981a70f39 0x116004802f0046)) (q (w 0x12631887e10be5 0x14f410b8a810bbd 0x840c2804f0092 0x5ac37d40218012) (w 0x16dc4d285190072 0x10c02280210006 0x240038185008e 0x99a010c023005e)))))) (q (q (q (q (q (w 0x164c016885f03b6 0x843c6875d052a 0x3c00480070046 0x242be802f0ada) (w 0x30c01f80588013 0xbe2010c009001f 0x4e406a812f1052 0xb7406180070ac2)) (q (w 0x15a2011c0210012 0xe8417c80550c86 0x1c4c1fc803f1182 0x30c2c78757000e) (w 0x832017c0230012 0x10401e82890a4a 0xb7400382f9006a 0xf6061858f0eae))) (q (q (w 0xf40e28033030d 0x163c3ab80070e26 0x8e011802f0012 0x4a017c9c902d1) (w 0x26a009c1530222 0xb74016803d8a3a 0x84009842107f2 0x10e00380090046)) (q (w 0xc2022c03b0041 0x16dc3ce84a5144e 0xc7c2b480410a32 0x1084021874f008a) (w 0xe8401083f90026 0x8c16e858f000e 0x23c0e040138012 0xb3c25b874b0a32)))) (q (q (q (w 0x1c2b081a10272 0x86009800905ba 0xbcc0e280710029 0xee01d80208087) (w 0x1c210803d05b9 0x2401180210086 0xcc016403d8026 0xce2cb8040805b)) (q (w 0x14644d280cf0c2d 0x714131802d0066 0x10c210803b007a 0x1c01180130042) (w 0x4e00482dd0b1e 0x18cc17c80c70c25 0x8606183a1007e 0x4c01089c90771))) (q (q (w 0x4e2009c0090186 0x3c0d080218856 0x2600480130afa 0x92c528400f8afe) (w 0x26c1e685cd147e 0x1c41ea800707fe 0x8e03882d68027 0x914016c3d50135)) (q (w 0x1c00980231016 0x1b640e8860a8027 0x5ca011c66d0dae 0xf342e68a5103a2) (w 0xfac1ea8041000e 0xeac01640138026 0x1d2a009c013000e 0x1c11c80d1011e))))) (q (q (q (q (w 0xce088828a805b 0xcc11880190269 0x19ea009c013000e 0x58c30c40198472) (w 0x192407b821b03c6 0x1f200cc3a10032 0x1fb4384403380ee 0xcc4df80230032)) (q (w 0x660b183a1004e 0xc6428a85510059 0x131411d86668047 0x640038023004f) (w 0x18ec36c40238026 0x64011866d0bda 0x8e0af80198026 0x1b2431b82650e11))) (q (q (w 0x3d2016c5150cf6 0x11b41408a4702ce 0xb401184c50cce 0x641788013000e) (w 0x1dc07940198742 0x14540fd87871312 0x6400980070046 0x640098007004e)) (q (w 0x22009c0090afe 0x15fc00cc037059a 0x4e2011c0130012 0xe8404c800f0e96) (w 0x15fc1d08020804f 0x1bb2010c0130012 0xb740b182750226 0x148426281690342)))) (q (q (q (w 0x4c2508023000e 0x242bd800f0042 0x2a9c08b847c801f 0x10412a85cc8027) (w 0x4e0098021800e 0x1c00980510ead 0x1dc16b4013801e 0x1bd445e86c08047)) (q (w 0x1954384402d8a2e 0xe8422d802d0bf2 0x11dc01087570046 0xb9c19c40338026) (w 0xb94203889700be 0x1b2425280a10b7e 0xb437387090c6e 0x29f401981f51016))) (q (q (w 0x11dc010853f08b6 0x15fc00780070026 0xf9435840138012 0x167c02580050082) (w 0x26fc004800700ba 0x4c14a808f0e96 0x12b40604005801e 0x119c19582ef04b6)) (q (w 0xb0416880b5062a 0x24001820b0642 0x3c0098295011e 0x1600280070256) (w 0x2a9c07e83a100a5 0x142b3847d0506 0x1c047874b137e 0x1600782950006)))))))) (q (q (q (q (q (q (w 0x5403880eb0315 0x20ca010c0090332 0x82c1908841054e 0x4c0078005005b) (w 0x84003812b0012 0x167a019c013000a 0x3c0028033005a 0x1d9a002c0090026)) (q (w 0x1042c686b1112e 0x17400a8071137e 0x11dc00480070046 0x56002800f0026) (w 0x1a9430281dd0d31 0x10ac0038041098a 0x560028477002a 0x24009800f02e1))) (q (q (w 0x7bc07f4015802a 0x210c4b6859b0952 0x2410580a7122a 0x140c34033801e) (w 0xdc0198a60806f 0x4c0038005002a 0x66439d85f8800b 0x164200ac0090026)) (q (w 0xe842fc82350052 0x23c3a589bf002a 0x86400385b70f46 0x1e743d980030a32) (w 0x4c0078005052a 0x26fc3f640158012 0x164411a89a502c6 0x540108751005a)))) (q (q (q (w 0x1e8c2db879d0a32 0x3c00382950006 0x5600280090026 0x7643ce80b70f65) (w 0x4c007800d0046 0x212006c0050012 0x19543d9402180ee 0x8e3ce89a50f46)) (q (w 0x1a9435382190441 0x178a014c0070cce 0xb6335867d10ba 0xde37e85770bf5) (w 0xee293857708b9 0xec07286550bf1 0xa401680370432 0x17b42bb86d0805b))) (q (q (w 0x84016866d0d32 0x1c1d0800d0046 0x540028013001e 0x19ec072867c801b) (w 0x1b2c2558846801f 0x129401840218c72 0x3c01080e50d92 0x202c01986ad0052)) (q (w 0x1400a800d0c92 0x242bf8013000e 0x5a2006c027000b 0x1400681a102c6) (w 0x602006c0090afe 0xe841678519000e 0x64006847705ba 0x14061802f000a))))) (q (q (q (q (w 0x242bd80090afe 0x12003c18d000b 0x50c00240098352 0x3e0a58004801b) (w 0x12009c09d0009 0x2340024015812e 0x8610880048033 0x12011c2130009)) (q (w 0x24ac0024027835e 0xb641280048053 0x12017c3970009 0x104c00240318732) (w 0xde1d480048067 0x1201dc20f0009 0xe1c002403d885a 0x11612e80048087))) (q (q (w 0x12023c8150009 0x4ec002404980e6 0xae01580048097 0x12026c0c90009) (w 0x19c002404f91c6 0x14e232800480a3 0x1202ac2af0009 0x1e3c00240578b5e)) (q (w 0x17609b800480b3 0x1202fc7a70009 0x9c09040058122 0xb2402040658702) (w 0x1a62c1816880cf 0x142035c12d0005 0x3c24a406d882e 0x29840b74073854e)))) (q (q (q (w 0x840b088ce80f7 0x2c009800f00e6 0x7ac087804a8043 0x43c00680fe8097) (w 0x74c0eb8023005a 0x6ec2538072801b 0x3640f1860500ea 0x13140a0402d8d4a)) (q (w 0xf0c012802280e7 0x1d609682dc8047 0x10417880210701 0x18e031859a80ff) (w 0xf2410a805d0d51 0x1ad40c283f301ea 0x18c35586bb0d2a 0x5403f80510a3a))) (q (q (w 0x1b6040806c80c7 0x24e444b807111d1 0x1b436987030d8a 0x26e4228814d1372) (w 0x10a031c01500c6 0x9fc00a89390056 0x18e02880630842 0x30c05e858f0065)) (q (w 0x22400a806300ea 0xa2031c05100c6 0x14f44ef82150262 0x18e03185808053) (w 0x3ec36b406d8af6 0x2c406881e80eb 0x34004805d054e 0x93400380770176)))))) (q (q (q (q (q (w 0x8540d281d4800f 0x1844218047089a 0x15ec05880770b36 0x37440584048013) (w 0xb6a005c3a1114e 0xc00583d30e96 0x1c031857b0012 0x2e031857b00ea)) (q (w 0x182c07b81e30dad 0xcfc2968000801b 0x3dc24184070862 0x15e43c3400189d2) (w 0x61c0800107c2 0x436b839f0db1 0x3ac15480790af6 0xf1405281a307da))) (q (q (w 0x16410a8315064e 0x7402e83c310c2 0x166c05d807d003e 0xa000c35500ee) (w 0x26fc228800d1192 0x16403780710056 0x17401280c1042a 0x18c00082bb0066)) (q (w 0x1cc2f340018016 0xe041dd81830bf2 0x1b401a8077007e 0x3600580510b36) (w 0x3403681fb00cd 0x1d8a000c00b0002 0x18c007895b054a 0x1dc2bd82428017)))) (q (q (q (w 0x449c800100c6 0xb40044001802a 0x166c01f85e70306 0x2600a857b00a2) (w 0x15ec352800704d1 0x298434c80090d2a 0x426280630756 0x81c34b400780a2)) (q (w 0xde400380130032 0x15ec35280090d2a 0x18c1d58a610d32 0x1e0288001098a) (w 0x127c0aa40098016 0x53435986c30dfa 0x18c4dc80091012 0x1c0288001097e))) (q (q (w 0xfc09c4001802a 0x406180bd0efe 0x1ec0284001802a 0x42bf8020800f) (w 0x15c14d84948013 0x166c0078047003e 0x1ac2bf84208017 0x24005800100a2)) (q (w 0x15fc0fd81b68013 0x1dc02183ef0056 0x402880090b32 0x17c20a895a8013) (w 0x17ea004c0010012 0x2e38e80f7067a 0x1be2006c57d0001 0x15f400583bb03c6))))) (q (q (q (q (w 0x166c2cc8035007e 0x2e530801b00ee 0x1aa2007c3810385 0xe417682870052) (w 0x1a5435a86b30bd2 0xe0442f80410a3a 0x66028857b14c2 0x29841c0800b0385)) (q (w 0x2400588c10032 0x3a005c0510002 0x2400589b9001a 0xc044fc80a8801f) (w 0x12fc13f86b30df6 0x26e400681fb001e 0x402880090016 0x2c0e480008017))) (q (q (w 0x147400480068003 0x30c02f800105ba 0x10a000c0150002 0x16a003c001004e) (w 0xae407c81650022 0x3ac1f68229049e 0x218405e8277014a 0x9400e80170046)) (q (w 0x4c02c804f02b2 0x26000802700a2 0x150a005c00100a9 0x11240fe83230e4e) (w 0x2904025802f01fe 0x10940ac858100a6 0xdc00a8043007a 0x4013800b00a6)))) (q (q (q (w 0x5fc02d40098012 0x93c15c81bd0246 0x2941f680eb0076 0x85413b8861017a) (w 0x8c012801d002e 0x9c0098059009e 0x1bea006c0510002 0xd7c3a285190aa6)) (q (w 0x1bc0e38031062a 0x114026803b0262 0x10640248027007a 0xc000801500a6) (w 0x269402040038016 0xe84098800f846a 0x15ec4df8003000a 0x1c032800b001a))) (q (q (w 0x240288049098a 0x3a001c0690002 0x131401e81311182 0x19402880010092) (w 0x1c005857d002a 0x5402640038006 0x1800100e2 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h32 h69 h79 h91 h95 h96 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1473 u157 157),Z2448,Z3924⟩,⟨Z614,(R u98 Z1828 98),(R Z2722 u181 181),Z4081⟩,⟨(R u82 Z914 82),Z2045,Z2966,Z4163⟩,⟨(R u32 Z1187 32),Z2235,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u32 Z1187 32)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u32 Z1516 32),Z2513,Z3947⟩,⟨(R Z694 u142 142),Z1892,Z2762,Z4110⟩,⟨(R u82 Z998 82),Z2086,(R Z3042 u27 27),(R u82 Z998 82)⟩,⟨(R Z1234 u96 96),Z2267,Z3633,(R Z1234 u96 96)⟩⟩,⟨⟨(R u69 Z329 69),(R u34 (R u1 Z1663 1) 34),(R Z2615 u179 179),Z3995⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1955,(R u63 Z2823 63),Z4127⟩,⟨(R u69 Z1057 69),(R u34 Z2132 34),Z3117,(R u69 Z1057 69)⟩,⟨(R u82 Z1325 82),(R Z2327 u125 125),Z3773,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1763,Z2665,Z4032⟩,⟨(R u79 Z812 79),(R (R Z2010 u111 111) u119 119),Z2916,Z4146⟩,⟨(R u82 Z1120 82),(R Z2195 u171 171),(R (R Z3200 u64 64) u190 190),(R u82 Z1120 82)⟩,⟨(R u32 Z1412 32),Z2364,Z3900,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1490,(R (R Z2460 u64 64) u176 176),Z3930⟩,⟨Z637,(R u98 Z1839 98),Z2733,Z4091⟩,⟨(R Z941 u27 27),Z2052,Z2989,(R Z4167 u126 126)⟩,⟨(R u32 Z1196 32),Z2242,Z3327,(R u32 Z1196 32)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1552 u96 96) u126 126),(R (R Z2539 u81 81) u97 97),Z3952⟩,⟨Z719,Z1905,Z2783,Z4114⟩,⟨(R u82 Z1008 82),Z2093,Z3081,(R u82 Z1008 82)⟩,⟨(R u91 Z1262 91),Z2281,Z3641,(R u91 Z1262 91)⟩⟩,⟨⟨Z336,(R u34 Z1714 34),Z2624,Z4018⟩,⟨Z790,Z1973,Z2859,Z4131⟩,⟨(R u69 Z1065 69),(R u98 Z2152 98),(R u63 Z3127 63),(R u69 Z1065 69)⟩,⟨(R u91 Z1369 91),Z2332,Z3816,(R u91 Z1369 91)⟩⟩,⟨⟨Z460,Z1777,Z2680,Z4054⟩,⟨Z821,Z2019,(R Z2935 u185 185),Z4150⟩,⟨(R Z1151 u151 151),(R (R Z2217 u111 111) u123 123),(R u63 Z3239 63),(R Z1151 u151 151)⟩,⟨(R u91 Z1428 91),(R Z2379 u126 126),Z3907,(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1497 u95 95) u125 125),(R u128 Z2478 128),Z3935⟩,⟨(R u69 Z652 69),(R Z1875 u5 5),(R (R Z2748 u119 119) u125 125),Z4099⟩,⟨(R u91 Z961 91),Z2060,(R Z3016 u126 126),(R u91 Z961 91)⟩,⟨Z1211,Z2253,Z3495,Z1211⟩⟩,⟨⟨(R u69 Z282 69),(R u32 Z1607 32),(R u34 (R u18 Z2561 18) 34),Z3956⟩,⟨(R u79 Z751 79),(R u34 Z1918 34),(R Z2805 u126 126),Z4118⟩,⟨Z1023,(R (R Z2114 u73 73) u97 97),(R (R Z3092 u64 64) u188 188),Z1023⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2300 u173 173),Z3697,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z4024⟩,⟨Z795,(R Z1983 u167 167),Z2901,Z4136⟩,⟨(R u18 Z1088 18),(R u98 Z2163 98),(R u63 Z3137 63),(R u18 Z1088 18)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2341,Z3849,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R u91 (R u79 Z544 79) 91),(R (R Z1794 u67 67) u97 97),Z2697,Z4058⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z2948,Z4155⟩,⟨Z1161,Z2223,(R u63 Z3243 63),Z1161⟩,⟨Z1440,(R u63 Z2388 63),Z3912,Z1440⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u32 Z1504 32),Z2488,(R Z3939 u126 126)⟩,⟨(R u79 (R u69 Z659 69) 79),(R u69 Z1882 69),(R (R Z2752 u119 119) u125 125),Z4105⟩,⟨(R u18 Z973 18),Z2067,(R u63 Z3024 63),(R u18 Z973 18)⟩,⟨Z1218,Z2257,Z3525,Z1218⟩⟩,⟨⟨Z310,(R (R (R u32 Z1629 32) u64 64) u160 160),(R u98 (R u82 Z2587 82) 98),(R Z3960 u126 126)⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1942 98),(R u63 Z2815 63),Z4122⟩,⟨(R Z1048 u5 5),(R u34 Z2119 34),(R u128 Z3108 128),(R Z1048 u5 5)⟩,⟨(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3750,(R u18 Z1303 18)⟩⟩,⟨⟨Z401,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2652,Z4028⟩,⟨(R u79 Z805 79),(R (R Z2005 u111 111) u119 119),(R u128 Z2905 128),(R Z4140 u126 126)⟩,⟨(R u82 Z1107 82),Z2178,Z3184,(R u82 Z1107 82)⟩,⟨Z1394,Z2356,Z3866,Z1394⟩⟩,⟨⟨Z565,(R u34 Z1810 34),Z2707,Z4062⟩,⟨(R u82 Z907 82),Z2041,(R (R Z2961 u123 123) u125 125),Z4159⟩,⟨(R (R Z1180 u95 95) u119 119),Z2229,(R (R (R u63 Z3247 63) u64 64) u191 191),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1464,(R u63 Z2399 63),Z3916,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1478,(R (R Z2456 u64 64) u176 176),Z3926⟩,⟨Z618,(R u98 Z1829 98),(R Z2724 u181 181),Z4083⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2046,Z2971,(R Z4164 u126 126)⟩,⟨(R u32 Z1190 32),Z2236,Z3317,(R u32 Z1190 32)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1532,Z2525,Z3949⟩,⟨(R Z695 u142 142),(R u69 Z1893 69),Z2768,Z4111⟩,⟨(R u82 Z999 82),Z2088,Z3071,(R u82 Z999 82)⟩,⟨Z1235,Z2269,Z3635,Z1235⟩⟩,⟨⟨(R u69 Z330 69),(R u34 (R u1 Z1666 1) 34),(R Z2616 u179 179),Z4005⟩,⟨Z777,Z1958,(R u63 Z2824 63),Z4128⟩,⟨Z1058,(R u98 Z2145 98),(R Z3121 u123 123),Z1058⟩,⟨(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3774,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1764,Z2670,(R Z4033 u126 126)⟩,⟨Z814,Z2011,Z2927,Z4147⟩,⟨(R u82 Z1121 82),(R Z2196 u171 171),(R (R Z3201 u64 64) u190 190),(R u82 Z1121 82)⟩,⟨(R u32 Z1413 32),Z2368,Z3902,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1494 u95 95),(R u128 Z2473 128),Z3931⟩,⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1841 98),Z2736,Z4093⟩,⟨(R u91 Z948 91),Z2053,Z2994,(R u91 Z948 91)⟩,⟨(R u32 Z1197 32),Z2247,Z3328,(R u32 Z1197 32)⟩⟩,⟨⟨(R u69 Z276 69),(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2551 18) 34),Z3953⟩,⟨Z720,(R u34 Z1906 34),Z2789,Z4115⟩,⟨(R u82 Z1009 82),Z2096,Z3085,(R u82 Z1009 82)⟩,⟨(R u91 Z1265 91),Z2287,Z3661,(R u91 Z1265 91)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R u34 Z1715 34),Z2630,Z4020⟩,⟨(R u32 Z791 32),(R Z1979 u167 167),(R u128 Z2896 128),(R Z4132 u126 126)⟩,⟨(R u69 Z1069 69),(R u98 Z2154 98),(R u63 Z3128 63),(R u69 Z1069 69)⟩,⟨(R u91 Z1370 91),Z2333,Z3820,(R u91 Z1370 91)⟩⟩,⟨⟨Z498,Z1778,Z2681,Z4055⟩,⟨(R Z829 u96 96),Z2020,(R Z2938 u185 185),(R Z4152 u126 126)⟩,⟨(R Z1153 u151 151),(R (R Z2219 u111 111) u123 123),(R u63 Z3240 63),(R Z1153 u151 151)⟩,⟨(R u91 Z1429 91),(R Z2380 u126 126),Z3908,(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1499 u95 95) u125 125),(R u128 Z2480 128),Z3936⟩,⟨(R u69 Z653 69),(R Z1877 u5 5),(R Z2749 u119 119),(R Z4101 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),Z2063,(R Z3017 u126 126),(R (R Z966 u67 67) u81 81)⟩,⟨Z1212,Z2254,Z3496,Z1212⟩⟩,⟨⟨Z287,(R u32 Z1618 32),(R u98 (R u82 Z2577 82) 98),Z3957⟩,⟨(R u79 Z752 79),(R u98 Z1932 98),(R u63 Z2808 63),Z4119⟩,⟨Z1025,(R (R Z2115 u73 73) u97 97),(R (R Z3093 u64 64) u188 188),Z1025⟩,⟨Z1288,(R Z2302 u173 173),Z3703,Z1288⟩⟩,⟨⟨Z353,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z4025⟩,⟨(R u32 Z796 32),(R Z1984 u167 167),(R u128 Z2902 128),Z4137⟩,⟨(R u18 Z1089 18),Z2166,(R u63 Z3138 63),(R u18 Z1089 18)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z2343,Z3854,(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z1795 u67 67) u97 97),Z2699,Z4059⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,Z2958,Z4156⟩,⟨(R Z1176 u95 95),Z2224,(R u63 Z3244 63),(R Z1176 u95 95)⟩,⟨(R Z1446 u96 96),(R u63 Z2390 63),Z3913,(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1510,Z2499,Z3941⟩,⟨(R u79 Z660 79),Z1886,Z2753,Z4107⟩,⟨(R u18 Z981 18),Z2076,(R u63 Z3029 63),(R u18 Z981 18)⟩,⟨(R Z1230 u96 96),Z2258,Z3553,(R Z1230 u96 96)⟩⟩,⟨⟨Z319,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2594,Z3981⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1943 98),(R u63 Z2817 63),(R Z4123 u126 126)⟩,⟨Z1051,(R u34 Z2122 34),(R u128 Z3110 128),Z1051⟩,⟨(R u82 Z1316 82),(R Z2324 u111 111),Z3756,(R u82 Z1316 82)⟩⟩,⟨⟨Z402,Z1746,Z2655,Z4029⟩,⟨(R u79 Z807 79),(R Z2006 u111 111),(R Z2908 u119 119),Z4142⟩,⟨(R u82 Z1109 82),(R Z2191 u171 171),Z3187,(R u82 Z1109 82)⟩,⟨(R u32 Z1406 32),Z2357,Z3868,(R u32 Z1406 32)⟩⟩,⟨⟨Z594,(R Z1824 u164 164),Z2712,Z4063⟩,⟨(R u82 Z909 82),Z2042,(R Z2962 u123 123),Z4160⟩,⟨(R (R Z1181 u95 95) u119 119),Z2230,(R u128 (R u127 Z3295 127) 128),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1469 u157 157),(R Z2404 u15 15),(R Z3917 u126 126),(R Z1469 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1479,(R (R Z2458 u64 64) u176 176),Z3928⟩,⟨Z625,(R u98 Z1836 98),(R Z2726 u181 181),Z4085⟩,⟨Z917,Z2047,Z2977,Z4165⟩,⟨(R u32 Z1191 32),Z2240,Z3318,(R u32 Z1191 32)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1534,(R (R Z2537 u81 81) u97 97),Z3950⟩,⟨Z713,(R u69 Z1894 69),Z2776,Z4112⟩,⟨(R u82 Z1000 82),Z2089,Z3074,(R u82 Z1000 82)⟩,⟨Z1242,Z2274,Z3637,Z1242⟩⟩,⟨⟨(R u79 Z334 79),(R u34 (R u1 Z1668 1) 34),(R Z2619 u179 179),Z4011⟩,⟨Z788,Z1959,(R u63 Z2826 63),Z4129⟩,⟨(R u69 Z1063 69),(R u98 Z2148 98),(R u63 Z3125 63),(R u69 Z1063 69)⟩,⟨(R u82 Z1331 82),Z2329,Z3794,(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1765,Z2678,Z4051⟩,⟨Z816,Z2013,(R Z2933 u185 185),Z4148⟩,⟨Z1129,Z2198,(R u63 Z3237 63),Z1129⟩,⟨(R u91 Z1423 91),Z2370,Z3904,(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1495 u95 95) u125 125),(R u128 Z2475 128),Z3933⟩,⟨(R u79 Z647 79),Z1852,Z2745,Z4095⟩,⟨Z950,Z2056,Z2995,Z950⟩,⟨(R u32 Z1200 32),Z2250,Z3388,(R u32 Z1200 32)⟩⟩,⟨⟨(R u69 Z277 69),(R u63 (R u32 Z1562 32) 63),(R u34 (R u18 Z2557 18) 34),Z3954⟩,⟨Z721,(R u34 Z1910 34),(R Z2800 u126 126),Z4116⟩,⟨(R u82 Z1011 82),Z2102,Z3087,(R u82 Z1011 82)⟩,⟨Z1268,(R Z2297 u173 173),Z3663,Z1268⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R u34 (R Z1729 u2 2) 34),Z2636,Z4022⟩,⟨(R u32 Z793 32),(R Z1980 u167 167),(R u128 Z2899 128),Z4134⟩,⟨(R Z1071 u81 81),(R u98 Z2157 98),(R u63 Z3135 63),(R Z1071 u81 81)⟩,⟨(R u91 Z1375 91),Z2337,Z3823,(R u91 Z1375 91)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1780,Z2682,Z4056⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,Z2946,Z4153⟩,⟨(R Z1154 u151 151),(R (R Z2221 u111 111) u123 123),(R u63 Z3241 63),(R Z1154 u151 151)⟩,⟨(R u91 Z1430 91),(R Z2381 u126 126),Z3909,(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1500,(R u128 Z2481 128),Z3937⟩,⟨Z654,Z1880,(R (R Z2750 u119 119) u125 125),Z4103⟩,⟨Z970,Z2064,(R u63 Z3019 63),Z970⟩,⟨Z1214,Z2255,Z3498,Z1214⟩⟩,⟨⟨Z300,(R u32 Z1623 32),(R u98 (R u82 Z2583 82) 98),Z3958⟩,⟨(R u79 Z755 79),(R u98 Z1936 98),(R u63 Z2811 63),Z4120⟩,⟨Z1038,(R (R Z2116 u73 73) u97 97),(R (R Z3094 u64 64) u188 188),Z1038⟩,⟨(R u18 Z1290 18),Z2307,Z3706,(R u18 Z1290 18)⟩⟩,⟨⟨Z399,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z4026⟩,⟨(R u32 Z797 32),Z1985,(R u128 Z2903 128),Z4138⟩,⟨(R u18 Z1094 18),Z2170,(R u63 Z3139 63),(R u18 Z1094 18)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z2344,Z3855,(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z1796 u67 67) u97 97),Z2700,Z4060⟩,⟨(R u18 (R Z900 u2 2) 18),Z2039,(R (R Z2959 u123 123) u125 125),(R Z4157 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2226,(R u63 Z3245 63),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1447,(R u63 Z2394 63),Z3914,Z1447⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1513 32),Z2511,Z3943⟩,⟨(R u69 Z664 69),(R u69 Z1887 69),Z2755,Z4108⟩,⟨(R u18 Z985 18),Z2077,(R u63 Z3030 63),(R u18 Z985 18)⟩,⟨(R Z1232 u96 96),Z2259,Z3613,(R Z1232 u96 96)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R (R (R u32 Z1631 32) u64 64) u160 160),Z2595,Z3985⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1948 98),(R u63 Z2820 63),Z4124⟩,⟨(R u69 Z1052 69),(R u34 Z2128 34),(R u128 Z3114 128),(R u69 Z1052 69)⟩,⟨(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3765,(R u82 Z1319 82)⟩⟩,⟨⟨Z403,Z1751,Z2656,Z4030⟩,⟨(R u79 Z808 79),(R (R Z2008 u111 111) u119 119),Z2912,Z4144⟩,⟨(R u82 Z1113 82),(R Z2192 u171 171),(R (R Z3198 u64 64) u190 190),(R u82 Z1113 82)⟩,⟨(R u32 Z1407 32),Z2359,Z3895,(R u32 Z1407 32)⟩⟩,⟨⟨Z600,(R u98 Z1826 98),Z2719,(R Z4064 u126 126)⟩,⟨(R u82 Z910 82),Z2043,(R (R Z2964 u123 123) u125 125),(R Z4161 u126 126)⟩,⟨Z1182,Z2231,(R u128 (R u127 Z3296 127) 128),Z1182⟩,⟨(R Z1470 u157 157),Z2435,Z3918,(R Z1470 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1481,(R (R Z2459 u64 64) u176 176),Z3929⟩,⟨Z628,(R u98 Z1837 98),Z2732,Z4087⟩,⟨(R Z938 u27 27),Z2051,Z2978,(R Z4166 u126 126)⟩,⟨Z1192,Z2241,Z3325,Z1192⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1548 u96 96) u126 126),(R (R Z2538 u81 81) u97 97),Z3951⟩,⟨Z718,(R u69 Z1898 69),Z2782,(R Z4113 u126 126)⟩,⟨(R u82 Z1007 82),Z2091,Z3075,(R u82 Z1007 82)⟩,⟨(R Z1259 u27 27),Z2276,Z3639,(R Z1259 u27 27)⟩⟩,⟨⟨(R u79 Z335 79),(R u34 (R u1 Z1669 1) 34),(R Z2620 u179 179),Z4013⟩,⟨(R u32 Z789 32),Z1964,Z2829,Z4130⟩,⟨Z1064,(R u98 Z2151 98),(R u63 Z3126 63),Z1064⟩,⟨(R u82 Z1332 82),Z2331,Z3813,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1766,Z2679,Z4053⟩,⟨Z818,Z2016,(R Z2934 u185 185),Z4149⟩,⟨Z1133,Z2211,(R u63 Z3238 63),Z1133⟩,⟨(R u91 Z1424 91),(R Z2376 u126 126),Z3906,(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1496 u95 95) u125 125),(R u128 Z2477 128),Z3934⟩,⟨(R u79 Z648 79),Z1866,(R (R Z2747 u119 119) u125 125),Z4097⟩,⟨(R u91 Z952 91),Z2057,Z3001,(R u91 Z952 91)⟩,⟨(R u32 Z1202 32),Z2252,Z3488,(R u32 Z1202 32)⟩⟩,⟨⟨(R u69 Z281 69),(R u63 Z1568 63),(R u34 (R u18 Z2560 18) 34),Z3955⟩,⟨Z722,(R u34 Z1916 34),(R Z2804 u126 126),Z4117⟩,⟨(R u82 Z1012 82),(R (R Z2112 u73 73) u97 97),Z3091,(R u82 Z1012 82)⟩,⟨(R u91 Z1274 91),(R Z2299 u173 173),Z3665,(R u91 Z1274 91)⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z4023⟩,⟨(R u32 Z794 32),(R Z1982 u167 167),(R u128 Z2900 128),Z4135⟩,⟨Z1076,(R u98 Z2160 98),(R u63 Z3136 63),Z1076⟩,⟨(R u91 Z1381 91),Z2339,Z3848,(R u91 Z1381 91)⟩⟩,⟨⟨Z512,Z1789,Z2696,Z4057⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,Z2947,Z4154⟩,⟨Z1156,(R (R Z2222 u111 111) u123 123),(R u63 Z3242 63),Z1156⟩,⟨Z1436,(R u63 Z2385 63),Z3911,Z1436⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u32 Z1503 32),(R Z2483 u111 111),Z3938⟩,⟨(R u79 (R u69 Z658 69) 79),Z1881,(R Z2751 u125 125),Z4104⟩,⟨(R u18 Z972 18),Z2065,(R u63 Z3023 63),(R u18 Z972 18)⟩,⟨Z1215,Z2256,Z3503,Z1215⟩⟩,⟨⟨Z307,(R (R (R u32 Z1628 32) u64 64) u160 160),(R u98 (R u82 Z2586 82) 98),Z3959⟩,⟨(R u79 Z761 79),(R u98 Z1937 98),(R u63 Z2814 63),Z4121⟩,⟨(R Z1046 u5 5),Z2117,(R (R Z3096 u64 64) u188 188),(R Z1046 u5 5)⟩,⟨(R u18 Z1302 18),Z2309,Z3726,(R u18 Z1302 18)⟩⟩,⟨⟨Z400,(R u98 Z1742 98),Z2647,Z4027⟩,⟨(R u79 Z804 79),Z1988,Z2904,Z4139⟩,⟨(R u82 Z1103 82),Z2173,(R u63 Z3140 63),(R u82 Z1103 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2345,Z3857,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z1799,Z2701,Z4061⟩,⟨(R u82 Z906 82),Z2040,(R (R Z2960 u123 123) u125 125),Z4158⟩,⟨(R (R Z1179 u95 95) u119 119),Z2228,(R u63 Z3246 63),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1456,(R u63 Z2396 63),Z3915,Z1456⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u32 Z1515 32),Z2512,Z3945⟩,⟨Z671,(R u69 Z1888 69),Z2761,Z4109⟩,⟨(R u82 Z997 82),Z2080,(R u63 Z3035 63),(R u82 Z997 82)⟩,⟨(R Z1233 u96 96),Z2262,Z3632,(R Z1233 u96 96)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R (R (R u32 Z1632 32) u64 64) u160 160),Z2609,Z3989⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1950 98),(R u63 Z2821 63),Z4126⟩,⟨Z1053,(R u34 Z2131 34),(R u128 Z3115 128),Z1053⟩,⟨(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3769,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1754,Z2664,Z4031⟩,⟨(R u79 Z810 79),(R (R Z2009 u111 111) u119 119),Z2914,Z4145⟩,⟨(R u82 Z1115 82),(R Z2193 u171 171),(R (R Z3199 u64 64) u190 190),(R u82 Z1115 82)⟩,⟨(R u32 Z1411 32),Z2362,Z3896,(R u32 Z1411 32)⟩⟩,⟨⟨Z610,(R u98 Z1827 98),(R Z2721 u181 181),Z4079⟩,⟨(R u82 Z912 82),Z2044,Z2965,Z4162⟩,⟨(R u32 Z1184 32),Z2233,(R u128 (R u127 Z3298 127) 128),(R u32 Z1184 32)⟩,⟨(R Z1471 u157 157),Z2446,Z3922,(R Z1471 u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
