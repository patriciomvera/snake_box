import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2399753 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128656685744206) (lf 90119) (lf 90119)) (lf 97318524510375) (lf 7852499029) (lf 139104933028021)) (node (lf 9731956871) (lf 31339772813337) (lf 9150593986187708924056) (lf 3449251)) (node (lf 14429642899) (lf 14027399367) (lf 15101305049) (lf 3359067)) (node (lf 56628540153895) (lf 114363102445710) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 48934106488855) (lf 136904835801273)) (node (lf 97316511015053) (lf 1116994424494424216) (lf 14698504347) (lf 3162407)) (node (lf 119309428007061) (lf 58829979607051) (lf 1612345848116297766) (lf 3359079)) (node (lf 1035923583082487942) (lf 132505178595533) (lf 62129722695729) (lf 131951059927056))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 11289920813158069854226) (lf 118761685827734) (lf 68727329235005)) (node (lf 12013707411) (lf 138551150149804) (lf 139103322218715) (lf 3211577)) (node (lf 14698111115) (lf 1053962173398212746) (lf 13282160193960348811304) (lf 3244397)) (node (lf 15637749897) (lf 8855378520966094717072) (lf 1085497268139327664) (lf 1277980))) (node (node (lf 95118293049483) (lf 16443187381) (lf 119311441764505) (lf 8658067577)) (node (lf 954862087519273109) (lf 113812943986823) (lf 9298167940976811278492) (lf 3162443)) (node (lf 1286289) (lf 8707854109071898132620) (lf 1630362445917470762) (lf 3178869)) (node (lf 7315267629) (lf 133605361361107) (lf 1099011914909499570) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 138552290541646) (lf 1204363) (lf 1204363)) (lf 96768768688294) (lf 14295916693) (lf 1135043461982617780)) (node (lf 113811198713999) (lf 66524279136281) (lf 51133398212635) (lf 3383707)) (node (lf 14429905047) (lf 15638077641) (lf 1859683) (lf 3490139)) (node (lf 56628540137479) (lf 44535523155985) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 133055940280416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030800529) (lf 103366625961301253300994070) (lf 1121530463204868280)) (node (lf 14026940559) (lf 172627352502298) (lf 53332555817037) (lf 3440943)) (node (lf 7969822186296669536392) (lf 129206509478091) (lf 127008828350631) (lf 3506535)) (node (lf 7046766631) (lf 114912858284177) (lf 13577312604388730732592) (lf 85772107743256))) (node (node (lf 10403029131) (lf 133602945163411) (lf 53332287348809) (lf 14020102025498824769596)) (node (lf 14161207443) (lf 1745101) (lf 139103053766861) (lf 3440955)) (node (lf 51131384569877) (lf 7315497035) (lf 132506789404841) (lf 3375473)) (node (lf 7181017131) (lf 63227757764691) (lf 63228563054643) (lf 123155772080156))) (node (node (lf 918820095555379338) (lf 1396146674501730326) (lf 136903762043081) (lf 8658034785)) (node (lf 30238247673863) (lf 118211393151111) (lf 6510338127) (lf 3440975)) (node (lf 1843345) (lf 100948774286038799349235726) (lf 130307900334251) (lf 3342709)) (node (lf 15906218155) (lf 120410953375891) (lf 68727329415253) (lf 1687630)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 16443482325) (lf 13872528070710125199448)) (node (lf 11745222791) (lf 101717107974297) (lf 12765570287955624935450) (lf 3522841)) (node (lf 48929945346069) (lf 8560262142083443769480) (lf 133606435250403) (lf 3375457)) (node (lf 127005338443943) (lf 53331750412305) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 1080961228892078224) (lf 12617996332616565440534) (lf 2072811)) (node (lf 14027202705) (lf 4094074909) (lf 68725987057749) (lf 3211569)) (node (lf 6107144219) (lf 129207314800843) (lf 127008761233574) (lf 3342697)) (node (lf 11879653543) (lf 132506252353741) (lf 132507057856689) (lf 117657945423896))) (node (node (lf 11476787339) (lf 7852171315) (lf 66526426882073) (lf 16980484317)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 139103322218701) (lf 3350935)) (node (lf 10537361549) (lf 14027432139) (lf 136905372803241) (lf 3482023)) (node (lf 96218878664843) (lf 50033618214931) (lf 1666395090623021106) (lf 133051376877596))) (node (node (lf 43431850270731) (lf 101717107859607) (lf 123709622493337) (lf 3227907)) (node (lf 118207768879251) (lf 963883583378350214) (lf 1843297) (lf 3162451)) (node (lf 160532187676712) (lf 12322848423038629232654) (lf 15772442795) (lf 3424633)) (node (lf 15906349229) (lf 1089988771796639890) (lf 13724918087124272185396) (lf 1884262)))) (node (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 1761367) (lf 13872528070709319761976)) (node (lf 7600842263877932630150) (lf 136901614297241) (lf 14832853195) (lf 3195173)) (node (lf 10330573028832560971784) (lf 58829979623499) (lf 1892455) (lf 3514795)) (node (lf 127005875364007) (lf 62128917192777) (lf 1135037413930401964) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 131957099724906) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225475784723) (lf 118211661586583) (lf 1925339)) (node (lf 5570256915) (lf 8389107741) (lf 68725718491165) (lf 3424567)) (node (lf 10537361555) (lf 1053962173398221003) (lf 62129454243881) (lf 3457387)) (node (lf 12416589993) (lf 123709085524113) (lf 132506990739632) (lf 131951596797976))) (node (node (lf 13624500363) (lf 12685058227) (lf 53332287234073) (lf 139104664395965)) (node (lf 117110136348821) (lf 12027736546106405347334) (lf 139103053652125) (lf 3260741)) (node (lf 1269903) (lf 14832771277) (lf 1925227) (lf 3424627)) (node (lf 128654538801323) (lf 12470512451469814947858) (lf 134706483585203) (lf 1490998))) (node (node (lf 43433863536651) (lf 101167352135830) (lf 136904298930329) (lf 3293443)) (node (lf 100615582834823) (lf 5436416071) (lf 12987084341976450695256) (lf 3424599)) (node (lf 12081004712) (lf 113813078204559) (lf 68727060930667) (lf 3219847)) (node (lf 1360113478899417126) (lf 6241820755) (lf 136905641320661) (lf 2031736))))) (node (node (node (node (node (lf 141838208024582) (lf 131955220676686) (lf 141838208024582) (lf 141838208024582)) (lf 97318524510351) (lf 14564368595) (lf 136905641074869)) (node (lf 113809185431687) (lf 66524279136309) (lf 1794139) (lf 3482023)) (node (lf 118209782145171) (lf 14564270279) (lf 15101305041) (lf 3391835)) (node (lf 30239724199943) (lf 113813011087502) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 52232641470535) (lf 136905574121688)) (node (lf 9731956873) (lf 4093992987) (lf 990912328639266970) (lf 3326247)) (node (lf 12416393353) (lf 12175256455500821782538) (lf 1612345848116068390) (lf 3408231)) (node (lf 1035927981128999046) (lf 114912858316945) (lf 62129454063665) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 100617462112403) (lf 118211594469526) (lf 68726792364093)) (node (lf 14161191059) (lf 178126521466952) (lf 123709890977949) (lf 3277113)) (node (lf 981870491076804746) (lf 1679437) (lf 13282196226605859799080) (lf 3309933)) (node (lf 8560118009301034123400) (lf 8855446076609772716176) (lf 1990771) (lf 113260167282716))) (node (node (lf 112711552868493) (lf 1499191) (lf 123709622509769) (lf 8658067569)) (node (lf 1237015) (lf 127008023060679) (lf 9298154428528259072156) (lf 3244363)) (node (lf 1843357) (lf 1695823) (lf 1630362445917274154) (lf 3228021)) (node (lf 7315365933) (lf 120410819158163) (lf 2007157) (lf 133053121708086)))) (node (node (node (node (lf 9799024774) (lf 119861129461846) (lf 9799024774) (lf 9799024774)) (lf 96768768688270) (lf 14832836821) (lf 2039929)) (node (lf 11745222795) (lf 66524279119897) (lf 50033349713947) (lf 3375377)) (node (lf 118209782145159) (lf 14027399305) (lf 63229100089443) (lf 3539291)) (node (lf 10846928735012546469894) (lf 53331750412361) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 13745036271623) (lf 136354475212896) (lf 13745036271623) (lf 13745036271623)) (lf 797232803100295312) (lf 12617996333166656897046) (lf 136904768684216)) (node (lf 11879456909) (lf 172627352436762) (lf 68725987057755) (lf 3457327)) (node (lf 1269787) (lf 113813212455051) (lf 127558852821190) (lf 3539303)) (node (lf 3825606697) (lf 132506252353743) (lf 13577380161132188794928) (lf 100065759117336))) (node (node (lf 11476770955) (lf 100067639189650) (lf 66526963769431) (lf 14020102025498287898684)) (node (lf 12013756563) (lf 14228750536) (lf 121510733389981) (lf 3473723)) (node (lf 51131384569869) (lf 6241787981) (lf 136904835915977) (lf 3408241)) (node (lf 3154468875) (lf 63228026200147) (lf 1666395641519816786) (lf 126454307012636))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 119311441666201) (lf 8657969249)) (node (lf 47830433718279) (lf 127007486173319) (lf 6376087639) (lf 3457359)) (node (lf 15100780697) (lf 12322785372643846045710) (lf 15906726091) (lf 3252619)) (node (lf 12685025453) (lf 133605092909203) (lf 68727329415221) (lf 1753174)))) (node (node (node (node (lf 4764852231) (lf 138552827412566) (lf 4764852231) (lf 4764852231)) (lf 62125695688749) (lf 14832803989) (lf 13872528070710125199416)) (node (lf 13892706439) (lf 136901614297269) (lf 12765570287405265141786) (lf 3162395)) (node (lf 48932092846103) (lf 1663051) (lf 15705358563) (lf 3408225)) (node (lf 100616656707719) (lf 62127843434513) (lf 132507057627309) (lf 85771570872336))) (node (node (node (lf 756688309946753158) (lf 133056342933606) (lf 756688309946753158) (lf 756688309946753158)) (lf 1466419) (lf 119311441748167) (lf 2072795)) (node (lf 7674638247921714299016) (lf 8389107765) (lf 68725987057741) (lf 3326259)) (node (lf 6107127827) (lf 120410416439435) (lf 1908841) (lf 3359083)) (node (lf 12416524455) (lf 123709085556881) (lf 132507057660081) (lf 119856968712216))) (node (node (lf 13624270987) (lf 4094107701) (lf 66526963769429) (lf 16980484285)) (node (lf 15944596496403) (lf 56630687948871) (lf 123709890863261) (lf 3547567)) (node (lf 14832345243) (lf 14832738507) (lf 1080992019110232232) (lf 3506545)) (node (lf 129204361732267) (lf 63227757748243) (lf 16443662563) (lf 136349911810076))) (node (node (lf 25839664226311) (lf 100617327796375) (lf 136903762026649) (lf 3252619)) (node (lf 10268893319) (lf 1035941177416278150) (lf 53332555800657) (lf 3277139)) (node (lf 1417385) (lf 114912858300615) (lf 15772246187) (lf 3449251)) (node (lf 8707709976289488486540) (lf 1089990970819895442) (lf 13724936101522781667380) (lf 1917034)))) (node (node (node (node (lf 9597689991) (lf 131956025983066) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126824) (lf 52232775721043) (lf 136905641238745)) (node (lf 44533509398543) (lf 136901614280857) (lf 14698569931) (lf 3260709)) (node (lf 101715094462613) (lf 58829979639883) (lf 57731273482279) (lf 3539297)) (node (lf 127005338427527) (lf 62127843385361) (lf 1135039063399170220) (lf 123154966773776))) (node (node (node (lf 900812294652559497) (lf 133056611369066) (lf 900812294652559497) (lf 900812294652559497)) (lf 3691405331) (lf 118761685926086) (lf 138554707362010)) (node (lf 82814444134824463330082835) (lf 139100905971869) (lf 105181121517887267174711324) (lf 3473719)) (node (lf 10537361547) (lf 981897982156300426) (lf 66527500755017) (lf 3506539)) (node (lf 11879653513) (lf 132505178546321) (lf 1085497268139327664) (lf 136349643374616))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 66526963769369) (lf 1139544861982818492)) (node (lf 810733705035423890) (lf 12027736550504451858438) (lf 9298167940976811344076) (lf 3293509)) (node (lf 1237135) (lf 15906513101) (lf 59930565173291) (lf 3473779)) (node (lf 128654404575370) (lf 120410953392339) (lf 16309313747) (lf 113261912113206))) (node (node (lf 43433863536647) (lf 101167352037526) (lf 136903761928345) (lf 3326211)) (node (lf 118207768879239) (lf 5973286983) (lf 12987084341976450695248) (lf 3473751)) (node (lf 1368103) (lf 114363102478534) (lf 62129722712141) (lf 3375485)) (node (lf 1360113478899417102) (lf 7852433491) (lf 136905641320629) (lf 2064508))))) (node (node (node (node (node (lf 1138823) (lf 133054732320846) (lf 1138823) (lf 1138823)) (lf 97318524477583) (lf 14832804051) (lf 1117027414004367540)) (node (lf 11745239183) (lf 31339772715033) (lf 52233044189267) (lf 3514795)) (node (lf 12282159239) (lf 15638012103) (lf 15101272273) (lf 3440987)) (node (lf 56628540203047) (lf 1712209) (lf 13429734148749316948012) (lf 3383707))) (node (node (node (lf 13355901063) (lf 128657893703776) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 52232641470487) (lf 136905574121656)) (node (lf 114908697059465) (lf 3422904347) (lf 1810525) (lf 3359023)) (node (lf 14563877001) (lf 12175328513094859710474) (lf 1612345298024710182) (lf 3424615)) (node (lf 1035927981531652230) (lf 123709085573321) (lf 13577380161132188991568) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 138554572243056) (lf 5033385995) (lf 5033385995)) (lf 133602945179827) (lf 1777753) (lf 14020102025498824900700)) (node (lf 10403111059) (lf 1679561) (lf 139103053766869) (lf 3359035)) (node (lf 1286173) (lf 5436448843) (lf 136905372803303) (lf 3342701)) (node (lf 1400875) (lf 1728595) (lf 64329148555315) (lf 117658213859356))) (node (node (lf 112711552966797) (lf 1396146674501828646) (lf 136904298930391) (lf 8658067553)) (node (lf 30238247673875) (lf 118210990497927) (lf 6510338139) (lf 3359055)) (node (lf 1253521) (lf 52232104534087) (lf 1630361895557480490) (lf 3277173)) (node (lf 11879686315) (lf 133604958691475) (lf 68727597867123) (lf 136351656640566)))) (node (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 96768768655502) (lf 16443449557) (lf 66528306077785)) (node (lf 13892706443) (lf 11511025036863824265240) (lf 12765570287955625001034) (lf 3522833)) (node (lf 7896026202252887867526) (lf 15638143177) (lf 194620672491619) (lf 3244381)) (node (lf 10847144912192706764806) (lf 44535523123217) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 138553498501216) (lf 22541666230281) (lf 22541666230281)) (lf 1080961229026328720) (lf 12617969311018801217558) (lf 1121530463204868280)) (node (lf 14026940557) (lf 172626681348122) (lf 53332555816989) (lf 3506479)) (node (lf 1946378259) (lf 129207314784459) (lf 127558852821158) (lf 3211625)) (node (lf 7046832169) (lf 123709085573265) (lf 13577380161131920359472) (lf 1245208))) (node (node (lf 13624254603) (lf 133052988022930) (lf 53332287348761) (lf 16980549869)) (node (lf 14161240211) (lf 1630279) (lf 139103322218709) (lf 3506491)) (node (lf 10478164998020038606868) (lf 7315529805) (lf 136904835915945) (lf 3441009)) (node (lf 7181033515) (lf 63227623530515) (lf 1666395641519816754) (lf 128653330300956))) (node (node (lf 1171471) (lf 101717107957927) (lf 136903762043033) (lf 3162371)) (node (lf 47832447000599) (lf 127008023044231) (lf 6376087631) (lf 3490127)) (node (lf 15100780689) (lf 12322848423588720623630) (lf 15906726059) (lf 3375481)) (node (lf 11879686285) (lf 1089990970954121427) (lf 68727597867093) (lf 1785946)))) (node (node (node (node (lf 2617434119) (lf 123159932829786) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 16443416725) (lf 13872528070710125068344)) (node (lf 113811198697607) (lf 101717107875993) (lf 14832853203) (lf 3522845)) (node (lf 10330573028832560988180) (lf 50033081294923) (lf 16242229475) (lf 3440993)) (node (lf 127005875314855) (lf 62128917192781) (lf 1135039063399415980) (lf 1179664))) (node (node (node (lf 900803498022609030) (lf 136354877866086) (lf 900803498022609030) (lf 900803498022609030)) (lf 3691421747) (lf 119311441748119) (lf 1990891)) (node (lf 1204243) (lf 4094009373) (lf 68725987057693) (lf 3359031)) (node (lf 6107127819) (lf 129206509461643) (lf 66528037642343) (lf 3391851)) (node (lf 11342766217) (lf 132505178579089) (lf 132506789224625) (lf 123155503644696))) (node (node (lf 11476885643) (lf 7852204085) (lf 53332287332377) (lf 16980353213)) (node (lf 46731190542357) (lf 56630151012359) (lf 139103322218653) (lf 3178821)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 1117020816129196200) (lf 3359091)) (node (lf 129204361715851) (lf 63228026183699) (lf 16443662547) (lf 138548935098396))) (node (node (lf 43431850270727) (lf 828762948696850582) (lf 136904298930377) (lf 3260675)) (node (lf 12282175639) (lf 1035945575462789254) (lf 70925010313297) (lf 3359063)) (node (lf 1482921) (lf 114912858300559) (lf 1062978719843958954) (lf 3539321)) (node (lf 1433647) (lf 1089990970954113170) (lf 13724936103172250435636) (lf 1966192)))) (node (node (node (node (lf 10134610055) (lf 133055537627226) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 48934106587159) (lf 136905641238713)) (node (lf 10035244958226898321416) (lf 833265998702641304) (lf 120410684874907) (lf 3309861)) (node (lf 12416393367) (lf 50033081278475) (lf 57731273252903) (lf 3260771)) (node (lf 127005875298439) (lf 62128917192721) (lf 1974385) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 7717969971) (lf 972895731106496662) (lf 2072701)) (node (lf 10134659219) (lf 139100905906333) (lf 123709890978005) (lf 3506487)) (node (lf 14698127515) (lf 1053955576194228362) (lf 66527500754985) (lf 3539307)) (node (lf 15637815465) (lf 132506252353681) (lf 132506990543024) (lf 138548666662936))) (node (node (lf 1155085) (lf 12685090997) (lf 123709622509781) (lf 1056863)) (node (lf 954862087250813074) (lf 118211393167559) (lf 8265136760400524181660) (lf 3342661)) (node (lf 10335993998) (lf 14027432077) (lf 59930564976683) (lf 3506547)) (node (lf 1417261) (lf 133605092925651) (lf 16309313715) (lf 119858981978166))) (node (node (lf 96216999387275) (lf 100617260679318) (lf 8265118743802991411352) (lf 3350935)) (node (lf 118209782161559) (lf 7047028807) (lf 12987084341976450662480) (lf 3490135)) (node (lf 30239724216359) (lf 936862535504150670) (lf 62129722712109) (lf 3391869)) (node (lf 1360113478899384334) (lf 6241853525) (lf 134706483601589) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 136353267253326) (lf 1204359) (lf 1204359)) (lf 96218744414351) (lf 16443416787) (lf 1135041812513849524)) (node (lf 13892722831) (lf 66524279136297) (lf 51133398278171) (lf 3547567)) (node (lf 14429642887) (lf 14564335817) (lf 123709823844560) (lf 3473755)) (node (lf 56628003266567) (lf 53331750412365) (lf 13429788193594314162220) (lf 3408255))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 12617996333166656897094) (lf 136905573990584)) (node (lf 11879456911) (lf 172627352502314) (lf 53332555817045) (lf 3408175)) (node (lf 14564139161) (lf 120410416455883) (lf 128108608413863) (lf 3457383)) (node (lf 3825541159) (lf 132505178595529) (lf 13577380161132188991536) (lf 138548129792016))) (node (node (node (lf 9597722763) (lf 138555109113976) (lf 9597722763) (lf 9597722763)) (lf 133602810945683) (lf 53332287348821) (lf 14020102025498824900668)) (node (lf 12013723795) (lf 1745097) (lf 121510733455517) (lf 3391803)) (node (lf 51131384569883) (lf 6241755211) (lf 132506789404873) (lf 3285391)) (node (lf 3154485291) (lf 50033618231379) (lf 64329148424243) (lf 119857237147676))) (node (node (lf 774704907479523466) (lf 1396146674501828630) (lf 123709622509721) (lf 8658034801)) (node (lf 47830433718291) (lf 127008023109831) (lf 6510338135) (lf 3408207)) (node (lf 1843353) (lf 12322848423588720623686) (lf 15906726115) (lf 3309941)) (node (lf 12684992683) (lf 133605361377491) (lf 66528306159669) (lf 138550679928886)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 14564368533) (lf 66528305946681)) (node (lf 113811198697611) (lf 11511308765289616048152) (lf 12765570287955625000986) (lf 3522835)) (node (lf 1253401) (lf 15638012041) (lf 194621209362531) (lf 3318163)) (node (lf 100617059377319) (lf 62128917192783) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 128658296356966) (lf 40133852274697) (lf 40133852274697)) (lf 1080961229026295952) (lf 12617996333166656798742) (lf 2072819)) (node (lf 11879456905) (lf 1548349) (lf 68725718605853) (lf 3522863)) (node (lf 1946378251) (lf 120410282221707) (lf 127558852591782) (lf 3309929)) (node (lf 7046897705) (lf 132505178595473) (lf 132507057856721) (lf 113259898847256))) (node (node (lf 10403045515) (lf 1482805) (lf 48934106505241) (lf 16980549853)) (node (lf 14161436819) (lf 56630151028807) (lf 123709890928797) (lf 3522875)) (node (lf 10478164998020038606860) (lf 7315628109) (lf 136905372803273) (lf 3457393)) (node (lf 7181000715) (lf 63228026216531) (lf 1666395641519685682) (lf 131951865233436))) (node (node (lf 25839664226315) (lf 101717107957911) (lf 136904298930389) (lf 3187075)) (node (lf 47832446984211) (lf 1035945575865450695) (lf 6376054863) (lf 3539279)) (node (lf 123155772539024) (lf 12322848423588720590862) (lf 130307900137643) (lf 3408249)) (node (lf 15906250925) (lf 981902380739747986) (lf 68727597867061) (lf 1835104)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 9003002018649834406036) (lf 13872496542763149099064)) (node (lf 13892968591) (lf 136901614297257) (lf 121510733439131) (lf 3178789)) (node (lf 10330573028832560988168) (lf 58829174317131) (lf 16242262243) (lf 3490145)) (node (lf 100617059360903) (lf 62127843418129) (lf 1080994218401956012) (lf 113259361976336))) (node (node (node (lf 900812294115631238) (lf 138553901154406) (lf 900812294115631238) (lf 900812294115631238)) (lf 7717953587) (lf 119311441649815) (lf 1990875)) (node (lf 5570224147) (lf 8389107757) (lf 68725718556701) (lf 3408183)) (node (lf 10404368996933625331722) (lf 129207314768011) (lf 62129454243913) (lf 3441003)) (node (lf 15637749927) (lf 132506252353737) (lf 132506990739664) (lf 128653061865496))) (node (node (lf 13624369291) (lf 12416622771) (lf 66526963769417) (lf 139104664527069)) (node (lf 117110136316053) (lf 56630687883271) (lf 139103053717661) (lf 3227973)) (node (lf 1269911) (lf 13758980237) (lf 1117024664621220008) (lf 3391859)) (node (lf 95669055742090) (lf 12470404365078758055954) (lf 134706483716307) (lf 1425454))) (node (node (lf 43433863553039) (lf 101167352135846) (lf 123709622395033) (lf 3285391)) (node (lf 14429659287) (lf 1646665) (lf 12986944728738600517712) (lf 3408215)) (node (lf 1482925) (lf 114912858267791) (lf 1941613) (lf 3187075)) (node (lf 26941189316623) (lf 1744981) (lf 139104933028083) (lf 1982578)))) (node (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 52232775720983) (lf 136905641107641)) (node (lf 10035389090457605750792) (lf 1116994424628740264) (lf 14698569883) (lf 3326245)) (node (lf 12416393365) (lf 58829174300683) (lf 1612345848116297798) (lf 3342691)) (node (lf 819750800968704134) (lf 123709085573325) (lf 70926084186217) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 138554169589866) (lf 1812062219) (lf 1812062219)) (lf 7717937171) (lf 118761685926038) (lf 68727329366077)) (node (lf 10403094675) (lf 103915929829532) (lf 123709890977997) (lf 3522871)) (node (lf 14698111123) (lf 1053962173263995018) (lf 66528037642281) (lf 3178861)) (node (lf 15637881001) (lf 8265082710607389065360) (lf 132506722107568) (lf 100066027552796))) (node (node (lf 112709673787531) (lf 12416622741) (lf 136903762043093) (lf 25636634718)) (node (lf 954862087519248530) (lf 127007486189767) (lf 9298167940976811344028) (lf 3162439)) (node (lf 1286297) (lf 15906611405) (lf 1630362445917470794) (lf 3539315)) (node (lf 7315234859) (lf 118211795902611) (lf 16309182643) (lf 123157516910646))) (node (node (lf 113809185431691) (lf 1515577) (lf 9150562459341049888920) (lf 3416479)) (node (lf 12282159251) (lf 7047094345) (lf 12987084341976316444752) (lf 3539287)) (node (lf 56628003282983) (lf 114363102478478) (lf 68726792478765) (lf 3416479)) (node (lf 1360112928808026126) (lf 7852466261) (lf 139104933028053) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21263ca82170fad 0xdfa425c3070595 0x16b2426c3830602 0x1dcc354484f9092) (w 0x20aa429c72510a3 0x1ee242ac8230a6a 0x1ee6421882708b6 0xb2a421c7730ee1)) (q (w 0x1e14352446b88d6 0x1c563b9871490af 0x14d430848598ee2 0x1a243c1865e90b7) (w 0x217e3c2876c90bb 0x218634087710c29 0x1c44431c7850f05 0x219e27e88658cbe))) (q (q (w 0x1a72434c7850d89 0xb0c0b886db0e1e 0x21b6341872690d7 0x218c3b6486f8a4a) (w 0x21c642d865f10c7 0x9e2439c85f0d69 0x6dc2ab487584fe 0x21e600e838090ef)) (q (w 0xe0443dc3511095 0xb2c195800a90fb 0x1d2243fc2dd05d2 0x220e3c188818f0a) (w 0xe8e1d183a90595 0x9ea442c18503f1 0x215c3a44887832e 0x206c25687ce9113)))) (q (q (q (w 0x22363c6865e9117 0x13f2447c2cd0701 0x21f41c14891873a 0x213e29a884e90fb) (w 0x572449c1cd03f5 0x98430448958212 0x17bc15986468c13 0xd6c2dc48978cc2)) (q (w 0x14fc2d348998b7e 0xc1c220453f842a 0xb8c0d0489b8602 0x2204390489d804e) (w 0x228612b824a913f 0x1fb43f784c10ff5 0x22962c485b69147 0x21ea453c5450b71))) (q (q (w 0x66429648a98806 0x1f643f885451157 0x22b63fc87f50fae 0x1c5a457c6890ef5) (w 0x1d4437548b18e32 0x1bb638c86ec8dd7 0x1a0435c48b38d5a 0x1c063c28700916b)) (q (w 0x1a1436648b78e22 0x22ee3bf86c69173 0x1dea45cc8b90e11 0xe9416548bd8e02) (w 0x2306173837a917f 0x197a45fc4bf117d 0x133416547898f12 0xccc3f448c389a2))))) (q (q (q (q (w 0x11ae230846a918b 0x1faa463c6830d55 0xb2a464c7ef09ce 0x23363f488cb873e) (w 0x233e09f81410015 0x234627684ef1016 0x1af2469c87304d1 0x1dcc37c46858d0a)) (q (w 0x235e3c286f491ab 0x197c35587510f15 0x1abe34386ae8d57 0x235437448d983fa) (w 0x23760cc827c91b7 0x1c42264c4c90595 0x1dfc3be48df91ae 0x238e236862691c3))) (q (q (w 0x5c436087790d31 0x239625e82ca8d83 0xb0a473c0970415 0x19f434f48e98daa) (w 0x17dc313467d82e2 0x23ae2d687f48d3f 0x10fa476c4390705 0x23400548ef87d2)) (q (w 0x1fb43f483e911e3 0x23d6045815c91e7 0x57247bc8f10fd1 0x22ec35b48f9812e) (w 0x23f613582a911f7 0x1c0a47fc7850dc9 0x240637b87038efe 0x19843fc4903891e)))) (q (q (q (w 0xb2c1d88506920b 0x241e2ff854f1186 0x188a484c6270c56 0x199c3fc45f78bee) (w 0x1fbc33487f89217 0x148c43686fa921b 0x214642886b8921f 0xdba488c7730dd1)) (q (w 0xe7c1bf491391b6 0x2c165808f0656 0x245e0cc852e922b 0x205a48cc199041d) (w 0x1fda48dc833079e 0x18d448ec7ed079e 0x14d4291491f8c72 0x4fc27587ec9243))) (q (q (w 0x234646888f70fd6 0x1fac3f48913085d 0x248e28588249227 0x249626c82bd02a9) (w 0x10fa493c5930b6d 0x1186230892987be 0x16f42dc83090aa9 0x1e3638c878c9257)) (q (w 0x24b6183830d0b7d 0x20523a7c6830e9d 0x1f263e4882d095e 0xf0a2cdc35b0b35) (w 0x1852497c2c70592 0x1e1439949318bca 0x24d617583809267 0x24de15c81cd0555)))))) (q (q (q (q (q (w 0x169a49cc6c7054d 0x1dcc3ac493b9112 0x1d5249fc6c9127b 0x15dc2dc49418f0a) (w 0x2516343875e9287 0x1d224a3c1b90455 0x22bc3aa49499282 0x8f415c85cd0c92)) (q (w 0x216427f48af8cba 0x21663b6861889ff 0x252e08381010015 0xae44a6c23d11f9) (w 0x7fc4288264929f 0x254e42881fe92a3 0x254611e81cd12a1 0x108e2e884230a49))) (q (q (w 0x1a5c4aac7770cd9 0x18524abc1710006 0x1dfc3ab495988b6 0x185420f826692b7) (w 0x1a2433f876d0d6e 0x107e32e87550eae 0x106c13388730c29 0x197420f85cf084a)) (q (w 0x107e10885bc8837 0x1c8a212c1cd03fd 0x9d2439c7570efe 0x19b400142758466) (w 0xc0417a466d8cde 0x257e07f800a92bb 0x21843c04961820a 0x2186470874a8f03)))) (q (q (q (w 0x106a4b1c0250701 0x173a20dc5e50512 0x25741bf49658bca 0x7940ed495d8706) (w 0x25a63bf86a692cf 0x259c106496b8d8e 0xe9c165496d841e 0x25c611e82ac92df)) (q (w 0x1b3a4b9c18503fd 0xae432446878d0e 0x13fc14489588d9f 0x38c0ae44ff88b6) (w 0x25d60c2852492b3 0x1aea4bbc8690ef5 0xcc41c149798d06 0x222644481fc92f7))) (q (q (w 0x25f61ce82170b59 0x1b924bfc5350c31 0x23ec13248819102 0x131626284c891f7) (w 0x1812264c93b03f5 0x6144a84981881a 0x26163a887389307 0x25c64b885650d96)) (q (w 0x261e0f381eb0415 0x1c9a4c4c1b10415 0x8f4154497992f2 0x26360e685629317) (w 0x1adc4c7c77f0e69 0x264e1d7816e9323 0x1cda4cac5b30b2d 0x157c4cbc7590ee6))))) (q (q (q (q (w 0x1a9c4b949998b96 0x265c2b2499b8cfe 0x267634382a6932f 0x1cd24cfc5470b6d) (w 0x1ddc378496992d2 0x1c9421149a18daa 0x1aa433f86810eae 0x147a211c1ff0d4e)) (q (w 0x1ddc37049a38a66 0x22fe25e88be934b 0x1f5a4d3c3ab0a0d 0x19744bf49a9812e) (w 0x26ae2bc864a92ff 0x13ac4d6c6390fd9 0x14cc31149af8fd6 0x213c2d687f91363))) (q (q (w 0x12f41f184a29367 0x23dc1d2839f0596 0xe0c1bd809311a2 0x1fb427787e91192) (w 0x1d22468c7eb09d6 0x11442d5842d11ae 0x188c0cc87f91092 0xf8c20387ad021a)) (q (w 0x59c28280e3078a 0xb3432e815d0946 0x9c16382f50a4e 0x23441bb83ad070a) (w 0x1fa41d587f50af2 0x26bc3f988c909de 0x13ac3f686330ff6 0x100c28349b58fd6)))) (q (q (q (w 0x233c25188c9136a 0x13ac3f688d1004e 0x16dc3fa49b58fd6 0xc8c2b185770af2) (w 0xc33886730dc6 0xaac216812f01d6 0x149c36387350df2 0xbd433f86810686)) (q (w 0xae435386a90596 0x1f040ff84450606 0x58c0e685070f5a 0x1b44d4837702ce) (w 0xfc405a80c902ba 0x5ec25183c5136a 0x1fcc27787e91192 0x9c46782cd135e))) (q (q (w 0x18cc3fd863711a2 0x19c63f584eb0fda 0x108c0d9823304f1 0x142c0d281a1039a) (w 0x1b404b89a902b6 0xe9416f837f0fe2 0x19c425e84bf0596 0x23240bd86370fee)) (q (w 0x13ac3f684ef0fd2 0x9c4d787f30fd6 0xa243fc442391a2 0x1eb420d87f88ce3) (w 0x141c165847108de 0x1fb4193837305be 0x106e27787e909d6 0x19ce049802302b9))))))) (q (q (q (q (q (q (w 0x67c20d81b70a55 0x145c24c88c9034a 0x19cc31987fb135e 0x13bc3f484230942) (w 0x18dc3fb87d9047a 0x1b8e3f584eb0fda 0x14cc2da838511d5 0x68c20d852b0702)) (q (w 0x71410582110362 0x19fc3a486c7054e 0x1ad435b82b90d12 0x38c0b1826b0f82) (w 0x8f4371809702ba 0x23240bd865d0fb2 0x18dc28b87f70932 0x19cc31987fb135e))) (q (q (w 0x108c27587ed0942 0x1b8e3f584ef0fd2 0x34412f840f01c1 0x1b1c153823304f2) (w 0x7fc15c86a70cfe 0x58c0e685070f82 0x1b44d4837502ce 0x2c37180ff02ba)) (q (w 0x128424c87fb0ce6 0x108c199849b0c66 0x1fa43f689af0fe6 0x1fac46484ef09d6) (w 0xfac31d442382f6 0xb2c22183270652 0x2c22e84630206 0xdd41bc80530a0e)))) (q (q (q (w 0xb7422e82ca8dc7 0x18ea468c443087e 0x128419485130bc2 0x119422e86090596) (w 0x110c21f82e705ba 0x57402b800b019a 0x108c08486e304f2 0x26be18182f28dc7)) (q (w 0x26de22189b5887e 0x2c04c83e90332 0x233c0ae805302d2 0x1fa427687ed0212) (w 0xde422149b98846 0x26f61f489bb82ba 0x26ee06580cf1375 0x2c47b805702b9))) (q (q (w 0xd8c08486e31376 0x2a371c4231372 0xccc08488cf137a 0x139427487ed0fd2) (w 0x118c16e8440937b 0x141c1b98440937f 0x23441658403080a 0x98432d49c1937e)) (q (w 0x9e40d982a104ba 0x2c23384651376 0xd5419585070dc6 0x4244e0839f06a6) (w 0x108c4de87ef1372 0x26e624e815c8dc7 0x1fa24dec4ed0fda 0x100c43d89bd0702))))) (q (q (q (q (w 0x8c01384410886 0x1b8e21186e3003e 0x26f6013801f0706 0x1c942b283650a49) (w 0x1aa433f86810e6a 0x142c0e681ff0d4e 0x1fb424f815c86cb 0x110c4de87e909da)) (q (w 0x108c00f8023004e 0x270e2bc85aa937b 0xe141d887f51092 0x125444e85070596) (w 0x197421f844107b6 0x227631987fb0846 0x111423289310ff1 0x8cc13c827f113a))) (q (q (w 0x18cc3fd82b9054e 0x1b1c1b287f1032a 0x1a2433f87490eda 0x7340ff86a50d4e) (w 0x1b40bd865d0fae 0x58c3e0816902ba 0x1fbc08486390fe6 0x233c31b87f709d2)) (q (w 0x108c27687ed137a 0x1a96280843e86cb 0x22c1b2489d8946 0x57444e83e90016) (w 0x1fbc3f68109119e 0x1b8c21184e909da 0x1dcc3924365937a 0x7fc42985248ee7)))) (q (q (q (w 0x1fcc3f881cd0a16 0x110c31c82cd05ce 0x25c47987f70fae 0x233c0ae863700da) (w 0x1fa44de817b0906 0x214e211810906ca 0x14d42bb893b03f9 0x19c3fa83611092)) (q (w 0x5cc0d881b71132 0x58c28087d70342 0x1b40468097010e 0x1b8c0bd865d02ba) (w 0x1fc4468839f137a 0xd943f4844305ce 0x42421f84650ff2 0x1fb427287ef0846))) (q (q (w 0x6cc13c489d90a6 0x25c06588f38342 0xdfc08487e911ee 0x2344173839f113a) (w 0x1fa44de86e30886 0x1fbc211810906ca 0x227642987ed09ca 0x9341ee88cd06fd)) (q (w 0x6840ba81b304f2 0x23dc3f489bf0dc6 0xd944de889d019a 0x13943f784230212) (w 0x9e2498c8530fda 0x5dc150893b849a 0xeac2a982310c46 0xdfc22e83dd080e)))))) (q (q (q (q (q (w 0x24c40c789150416 0x1543f489bf0dc6 0x23dc0b381690016 0xd944de889d019a) (w 0x13943f784230212 0xe0a48ac8530fda 0x23dc48a893185ce 0x26f43718423019a)) (q (w 0x245644e83650fd2 0x9e40d988c10341 0x25c1ef80cf119a 0x227448a815d11ee) (w 0x1fb427287ef137e 0x1b8c211810910a6 0xd961b287e9137a 0x1b8e3f483a51199))) (q (q (w 0x10cc16584bf0a0d 0x214e1bd83db05ba 0x214a44ec04f06fd 0x12fc16548538dc6) (w 0x245615c87c0919b 0xa2429a88d30c25 0x18ac20b87f90bc6 0x5d40d981b701b6)) (q (w 0xb9c3d687f10346 0x59c0b180e30202 0x5ec32e88d10876 0x108c22e83650fb2) (w 0x26f602a898891a7 0xeac3fa850311a5 0x234e1cf83630dc6 0x234c01180270879)))) (q (q (q (w 0xd8c21186e308ba 0x8c013844291a7 0x271e20582ca938b 0x27261ac889b087e) (w 0x1c9c3f8850b0a49 0xe0c34182cd05ce 0x40413588f70d76 0x1fcc11e89c901c6)) (q (w 0x18dc25187f70c72 0x13943f689c5119e 0x108c0bd88d30fde 0x234e1b183650fb2) (w 0xdec04b82e70349 0xd9421189c506fe 0x25c1bf48d391a6 0x1aec285886e9393))) (q (q (w 0xb34171826b0fe2 0x118c21f843b01c6 0xd943ec842302f6 0x12fc3f9823d11ca) (w 0x18dc25187f70c72 0x1fbc3f689c5119e 0x234c3f484e909da 0x234e1b287d90846)) (q (w 0x142c35f89450ba1 0x14ac07187f104d6 0x5ec18083091136 0x23961b287d90846) (w 0x13b406489bf0fd1 0x23924a2c7ed07e6 0x251424a8507047a 0xd943ec87f70a2e))))) (q (q (q (q (w 0x1fcc2118463078a 0x1b8c16e837a91cb 0x18e447249458fd2 0x251427687ed07ce) (w 0x1f5a472c8d30846 0xa2400589510116 0x1eb43fc806d003e 0x10d4233846502ba)) (q (w 0xd943ec842302f6 0xa2431587f8928b 0x1f5c0cf89510366 0xbcc00585270116) (w 0x574220806d0042 0xd943ec842302f6 0x71433f893892a3 0x56c135805b0d6e))) (q (q (w 0xae44a880e31296 0x59c0b187ad0f82 0xd8c4a2850706ba 0xfa447282cb02f6) (w 0x18cc3fd8495093e 0x1f6411e86390fe6 0x234c1f387f706ca 0x214c3f448e58846)) (q (w 0x214e469842311ca 0x23044e480930349 0x13b43f486e306fe 0xd9421188530fda) (w 0x1fa404988f690a7 0x68c4de815c91cb 0xb9c21c800b034a 0x1fa44728383004e)))) (q (q (q (w 0xf6c1ef87ed09da 0x234c1b2842310a6 0x1fa4013838290a7 0x1fb427483e911ca) (w 0x234c42987ef09ca 0x10e40ae48f78846 0x239447b88cf0706 0x13a43f687e907d2)) (q (w 0x234c42987ef09ca 0x1640ed48538846 0x6c4429820b0ae6 0xb9c0d281a302e6) (w 0x234e01383650846 0x9c47bc8cf02b9 0x6944c481a29273 0x179431187f8928b))) (q (q (w 0xf5c2e789518bc6 0xc33a86770de6 0x1d5c374836b00ea 0x23f433f8681025a) (w 0x9ac15c86b70d72 0xe1411e87c10f2a 0x1fdc3fd816302d2 0x12f431b86330a0e)) (q (w 0xb8c29382cb07ee 0xf402c832f128a 0x24e4071894b086e 0x13a427687ef0fda) (w 0x10640bd88d30fd2 0xc4c1b287d90846 0x19d601382cd10a6 0x26d233bc303087d)))))))) (q (q (q (q (q (q (q (w 0x14c00583e906f2 0x217c37246f3804e 0xe4c2f2836b0c2a 0x1fd43fb87fb0f2a) (w 0x16dc31b863302d2 0x21ec165828906aa 0x119422e87ad0ff2 0x149c21f844508ce)) (q (w 0x252c1f486f305c6 0x13a427687ef0fda 0xde402987e90016 0xb34013867500da) (w 0xd943ec84230cba 0x110a33ac8530626 0x108c379c3e90202 0x145c295485f8cea))) (q (q (w 0xfac1ef82cb0652 0x252c0cf8443036e 0x1fb427687e9012e 0x2c33a836510be) (w 0x21ee211885300a6 0xcec3f7894b137d 0x214c211848309ca 0x1bcc3f648d3858a)) (q (w 0x19d4211887b11a6 0x1bce42980530016 0x1fa4276885f0fd9 0x2c37981a5012e) (w 0x696429836500a6 0x1b8c1ef845d0879 0x13943f487ef0702 0x252c42f87ed09da)))) (q (q (q (w 0x2c0d286750846 0x118c24d843a887b 0x13a427687ef0fda 0x1bce21188530cea) (w 0xe943f684e50fdd 0x1bcc3f483810666 0x10f40d2867510a6 0x13a446287ec8de7)) (q (w 0x5dc118485f89ca 0x189c105829d10f7 0x14ac0db8557033e 0x3dc1ee84070a2e) (w 0x11744a2815d0876 0xcd437183ab075a 0xd9421183630702 0x15c02c81a50cea))) (q (q (w 0x10f442f87ef0de6 0x117421d41a590a6 0x1fb419782cb07b6 0x1bcc33a842309da) (w 0x214c21e885f0fde 0xd940d287e886cb 0xd964548440834b 0x19d44298423138a)) (q (w 0x169a21ec1a50046 0x156e0fc85210ab6 0x7c33a843d0701 0x26e44e2443d834a) (w 0x8c00f88530846 0x1fa427687ed034a 0x83c3eb41a5887a 0x16f40de85548847))))) (q (q (q (q (w 0x15e43fa843d8b6e 0x1a0c39c85630aee 0x19d615c82ab0d96 0x1faa379c4a1067d) (w 0x50c27580cd0886 0x15c25088538fda 0x231602b86f29153 0x1f643fb850b12e1)) (q (w 0xb9c3f8827d0c5e 0x50c27580cb0fd6 0xc4c0d283270fda 0xd02469c0570256) (w 0x231446983418942 0x22a602b87f31152 0xcb43f484ed0fd9 0x118c165432d8652))) (q (q (w 0x1fac21f88c588ba 0x13a4277849d0fde 0x127602b87e90676 0x13943f589c10fdd) (w 0x127419887ed09d6 0x734211432d865a 0x694454849d838a 0x1f62454c32d0fe6)) (q (w 0x234e13f828904f6 0xd0619680570681 0xb9c232849d0ce9 0x3343f587ef087e) (w 0x50c42984eb09ca 0xd441a083270fda 0x4ac18981a5058a 0x1f0419687f300ae)))) (q (q (q (w 0x15c37988a90ff6 0xba4221432d865a 0x13940b187ee8683 0x574196813d0fda) (w 0x1fd41d585bc865b 0x7e42bb8211042e 0x1a0439a86a90ac6 0x19d635b86b90cfe)) (q (w 0x1fc2379c4750595 0x145c3ec85311306 0x234c1f5827d0fee 0x1eb43fc84431376) (w 0x141c3f9816708ca 0x1b40d283530652 0x13ac3f5837506f2 0x25c3eb836311ca))) (q (q (w 0x13ac3f589c1065a 0x15dc20f48538fda 0x1f64119827c883f 0x1a9c3658973054e) (w 0x1cd439c867f0d06 0xae43f8850b0aca 0x1fdc28b87fb0a62 0xc4c0d286370c66)) (q (w 0x1fcc196837900da 0x58c3e089a90662 0x26a40e6832d10a6 0xcb442983310fe6) (w 0x1fb41f488e490a7 0x1fbc22188a989ca 0xd8c1bc88531192 0x126c2214853865a)))))) (q (q (q (q (q (w 0x13bc3f584ed0fda 0x1f6247ec8530fd2 0x24e6119823d04fa 0x1bc41eb89458b9e) (w 0x12dc16186d50cde 0x1df41b58649071a 0x1a2433f86e50eaa 0xae430a876d0ede)) (q (w 0x1e543fb87fb0bca 0x18dc31987c111a6 0x1eb43fc816302d2 0x231423384650686) (w 0x2d41f4843f088a 0x23f416680210016 0x1b418981a50cba 0x13a43f7832d00a6))) (q (q (w 0x13bc3f584ed0fda 0x1102196c8530fd2 0x1d542e543d7918a 0x1fc43b6850b0d12) (w 0x145c2f285310c2a 0x18cc31c87fb0fe6 0x1fdc0d2865d11a6 0x1fe43d68445078a)) (q (w 0xf9c220846708ca 0x24c1c146e58886 0x2392378c4a3119e 0xdec1c186e307c6) (w 0x1fa437888538fd2 0xcb437287eb09de 0x1fa447283828dcb 0x1fbc22184e907d2)))) (q (q (q (w 0x1b9619686e51192 0xf7c47ec6e306f5 0x13943f7838311ca 0x1fa419684eb0fd6) (w 0x110c37287ed09da 0x1b943f684eb0fd6 0x25c620282ca8dcb 0x1b941ac84431136)) (q (w 0x25ce19687e906f6 0x1fbc3f684bf07ad 0x1b944b984e909da 0x1fb425e88fc87af) (w 0x232427784eb0fd2 0xcb437283d70fd6 0x18ac130860687af 0x146c2b046e58c46))) (q (q (w 0x1a9c39c85a703f2 0x1a2433f86830e92 0xaac36286c70d96 0x73432e82b90af2) (w 0xdfc01088ce91fb 0x25ce3f683d7065a 0x1a2436289390551 0x179415c86150eda)) (q (w 0x1fe446987f70ff6 0x119431b86330f5a 0x197421f844508ce 0x10cc2834467834a) (w 0x4f43e0812b08ce 0x13bc3f583d70fda 0x233249cc9730fd2 0xb9449c88cd897a))))) (q (q (q (q (w 0x1fa427787eb119e 0xb963f683d712e6 0x1dec34487551289 0x69432e82b90c92) (w 0xc0c24a843e8eab 0x12f425f82cb07ae 0x234c22887809273 0x1b944a887f90c92)) (q (w 0x59c3d686370fee 0x130425281a50cba 0x1fac1eb83050606 0x12fc16582b91272) (w 0x228c26187c1097a 0x1bda3c0c7ed09e2 0xa9c21686c70efe 0x1f640e6823d01da))) (q (q (w 0x1eb413e89a90572 0x59c06787e90f82 0xfc4277816302ba 0x111420184330fd6) (w 0x141c3fb87fb0fe6 0x18dc3198639078a 0x1fb417287810946 0xf5c166832d034a)) (q (w 0x19fc3be86ce85cb 0x1f0432e86150ede 0x266c3ec46cf8ff2 0x178415582490d8e) (w 0x144c09882b9039a 0x17943fb86350fe6 0x1f5c25786cf0bc6 0x1fa446087f11392)))) (q (q (q (w 0x1f0427587eb09da 0x1db44bf46cf8ff2 0x1b142df86890fea 0xa8415681b9037e) (w 0x9f413d82430466 0x4c40e689830fb2 0x18bc31887f70fe6 0x1b447286cf0ff6)) (q (w 0x23043f889c90fae 0x13ac3f584ed0fd2 0x1fe446987c1065a 0x11941bf81a50f5a) (w 0x58c0b384450866 0x13b43f483d70a0e 0xcb417284eb0fd6 0x85c2de87f48d8b))) (q (q (w 0x25443aa46cf8422 0x1a0439285230a66 0xd7c36781fd0d52 0x10141f582cb0fee) (w 0x58c21f87c1078a 0x27243eb82cd0a02 0x129419688c10fe2 0x1b44df88c30ff6)) (q (w 0x1b1447280870f2a 0x13b43f484eb0fd6 0x1a92367c3d705ca 0x6143ec827d019e) (w 0x1f5c0d288e50d9e 0x1fa446087f11392 0xb9427587eb09da 0x23f2352c6c5065a))))))) (q (q (q (q (q (q (w 0x1a941bf46c59092 0xcb417284ed0fd2 0x1794228861485cb 0x1b1636287d68d4b) (w 0x8b611781730459 0x8be424865d1365 0x148c13f85330385 0x1f6411e818504ca)) (q (w 0x6940ba824d04fa 0x70e3fb83d7059a 0x1fcc367c6310ff5 0x147c309850b0bca) (w 0x188c3fc853511a6 0x1c843b881c30aa6 0x1d3434486810d6a 0x1eb401a822f0e92))) (q (q (w 0xe14166865d02ce 0x1fdc3f887f50602 0x154107822d0fae 0x6941eb83770016) (w 0x57417283ab075a 0x23441ef83dd080e 0x1b8c17382e908ba 0x1fa41cf83d706ee)) (q (w 0x25b4362403585ca 0x6943f882f5000a 0xbac46741c38fe6 0x18cc31c87fb0386) (w 0x574095813d0f82 0xd43f584eb0fda 0xddc1d683ab0fea 0xf5c17283010fd2)))) (q (q (q (w 0x1f0424f8466806b 0x13b43f6812b027a 0x70e01a84ef0fd6 0x14cc2bc81cd0991) (w 0x14b43fa87d71092 0xbcc05483b10116 0x1fcc28b82cb0016 0xfa403680210ff6)) (q (w 0x18dc319863907b6 0x1fac0e184a302ba 0xd8c27684ef0fda 0xcb40d2865d006a) (w 0x140c1eb82e50602 0xddc0ae403585ca 0x1f642f288ae8153 0x49c236827b0ff2))) (q (q (w 0xb2c26587c102de 0x129426287fb0816 0x10fc04382dd034a 0x22a431c87f30a16) (w 0x18dc3fb80a906fe 0x1fb419682e9119e 0x1fa417387f109ca 0x23241eb87ef09d2)) (q (w 0xdfc45484a3006a 0x1fa417488cf0152 0x1fbc27284e90fda 0xcb41eb80351192) (w 0x23447684a2806b 0x762054c94b0282 0x83402d855302e6 0x2c405683af12a2))))) (q (q (q (q (w 0x142c3e0816f115e 0xb9c16587f1098e 0x1fcc1808359086e 0x18e41bf83830ff6) (w 0x1fdc05484a50c66 0x23442f81410c6e 0x4244a580f70fb2 0x6943f784e90fd2)) (q (w 0x142c3f940a9806a 0x142c45740ad8fe2 0x1fdc4a886390fe6 0x13c424188a3094a) (w 0x1fc431b84c30f82 0x125421d830505c6 0xb2c46281090fb2 0x2a401a84bd097e))) (q (q (w 0x8be4a580348387 0xdac363877f0dcd 0x8f415c8077054e 0x5a43ec87c10f2a) (w 0xb340e6810902c6 0x141c21d87d7070a 0x231410787f30ff6 0x14c19b86330fd2)) (q (w 0xc4c199832f00b2 0x2a401a81a50946 0x8bc31b87f70386 0x108a0e1c22f0282) (w 0x9ac1538185038a 0x1a0435b86c9045f 0x17443ab87590cfe 0x1f643e0823d0572)))) (q (q (q (w 0x142c084816302b6 0x1fcc28b85310fe2 0x69431986390ff6 0x18dc3fb80a901c6) (w 0x70c01a8439078a 0x172c4a485aa8153 0x70e32e89510af2 0x1fba172c1b90539)) (q (w 0x19d2196c4e50a0e 0x38c1448269039a 0x9a219bc185006a 0x9fc1b5c52312f2) (w 0x1fe431186270a66 0x10443eb8185066e 0xcd443f820f0fe6 0x6941bf831300b2))) (q (q (w 0x1eb408487d901c6 0x23940b4879501ee 0xb3401a894b0202 0x13b43f482e70fe2) (w 0x1fb419684e50fde 0x178c311432d8152 0x169c3228533066f 0xf5e32e87490ef6)) (q (w 0x148c13f85330c55 0x1a2435a872104d2 0x1c9c2ad43d787ae 0x1a0434187490d52) (w 0x1ad435c86bb0d12 0x1974144853504d2 0xcb41c04467830a 0x40427688e50fd2)))))) (q (q (q (q (q (w 0xcb601a80a90fda 0x10dc462832b06f9 0x13943f787e9065a 0x40427688e51296) (w 0xcb601a80a90fda 0x188c31381bf0aa5 0x1fc423387f9097f 0x145c3eb88490a62)) (q (w 0x16419a820f0fe6 0xe9401a80e3034a 0xe0c1d587f5075a 0x252c21d83dd080e) (w 0x4243ec810111ca 0x117401a80f70f5a 0x13b43f4832d0dc6 0x2a43f684e50fde))) (q (q (w 0x16b444f85228987 0x12140e144c58cba 0x1fec285857907ae 0x188c2fc85ff0fee) (w 0xd407184c50a66 0x6e40de862a8387 0x83410781d10462 0x21240c281c287af)) (q (w 0x1fd40d283d70fae 0x119e10b84668387 0x105c3b885e30c25 0x140c0b180db0d02) (w 0x8c42d681750e9a 0x83410781d10422 0xa2429a84670fae 0x69432e81c30ff2)))) (q (q (q (w 0x1eb4472803501c6 0xeb43ca86e3070a 0x13b43f483ab0fea 0x83a0e1c4e50fde) (w 0x4c44a7446783aa 0x1fdc3fd81630f82 0x1fe431185f90bfe 0x61426285330a6a)) (q (w 0x1fcc23387d71092 0x10e417387f10386 0x11743fa84c3059a 0xe1437183ad0756) (w 0x3dc47287d9065a 0x1fbc084894b0202 0x1fb427684e50fd2 0xd407181a50152))) (q (q (w 0x70e4c285628153 0x23240d2841b0a61 0x1fec19885170932 0x18dc3fb823d0c66) (w 0x1fa419989610fb2 0x1fac27587ed09de 0x8ba196c0a9006a 0x19fc34186b70d96)) (q (w 0x38c0d287350e72 0x12742b2422f806a 0xcb43f8850b045e 0x58c0ad87c10572) (w 0x18cc3fb87fb047a 0xc4c46481a50c6e 0x25843ec83310fe6 0x1fb427787e90666))))) (q (q (q (q (w 0x2a401a87eb09d6 0x1b841918562845f 0x1b543eb866f039a 0x12e43fc82c307ae) (w 0x10b43258451089e 0x19fc37a87330efa 0x16943a4874b0d12 0x1fd415c85330af2)) (q (w 0x1f043d6852d007a 0xbd400583850756 0xdfc0b1816902ce 0xfdc20182cd004a) (w 0xfc442988e5058e 0x69432e83c50192 0x1fa4464803501c6 0x18dc28b822f09de))) (q (q (w 0x18e43f986330ff6 0x2a43f584eb0fda 0x1bc401288ce834b 0x56c1bf43238946) (w 0x69419184bd0dc6 0x13ac3f487ed045e 0x2a43f588c909de 0xe944654035806a)) (q (w 0x69604b83828153 0x9f2117c3ab06f5 0x255436a432391e6 0xac196c2c30006) (w 0x45c06a80d3005e 0x8ec4ab40d5822a 0xedc1654115846a 0x8ee33287fa822f)))) (q (q (q (w 0x138220dc30305e1 0x1d4a216c4df0592 0x6fc31344858e32 0x19dc221449d8c46) (w 0x131629485148987 0x1852264c24304f1 0x179426fc65f10c6 0x14a643284f889c3)) (q (w 0x12342adc7030f0d 0x1994255865d8cbe 0xc74196466f89ca 0xc042974315862a) (w 0x119421f431d8612 0x19de1af85988ceb 0x19fe2b282a50ba1 0x1a0621c8437082d))) (q (q (w 0x16fa341c5790abd 0x237c27e46898a8a 0xf1c19646a9885e 0x11c416543c787a2) (w 0x14cc2df43d188ee 0x1ad623786f288ef 0x19da08bc3b1022d 0x1ae62df85b703de)) (q (w 0x123439c87510e0d 0x1b2618d86c58aca 0x64400581d102f1 0x164c16546d58336) (w 0x110a370c92d0b72 0x12ac24846f185ce 0x1bd64c4820e8de7 0x13e2390c0571139))))))))) (q (q (q (q (q (q (q (q (w 0x1c643ae4727916e 0x1c5a399c7090b96 0xe642d24485890a 0x1a1437e47178a6e) (w 0x13e239ac2670d0b 0x169237cc6f90e2a 0xe2c27e4715871e 0x1d2e0d881a08e73)) (q (w 0x1d3632f878d0df9 0x14a23a8c7870cbd 0xa5413d4753896a 0x12ac29447558326) (w 0x1df43bf87868eaf 0x1dbe32287598cbe 0x188a36ec6dd0585 0x1c4427d47718b5e))) (q (q (w 0x197c3c187850efb 0x1bf638c86fc8f03 0x1e3a3c1c1670219 0x1e1632f82ad0d0e) (w 0x1afa3c3c4a50a51 0x99c3c786bf8da6 0x3b4144878d8cbe 0x10ec012843e90a7)) (q (w 0xdfc010837a90bf 0x219615c82a890c7 0x9aa43fc3ab10c5 0xbcc21d489d8d7e) (w 0xe3c27d489f90be 0xdec43182f49153 0x22de23284be915f 0x682464c4650a0d)))) (q (q (q (w 0x232e13b82790046 0x23b61af835b0a0d 0x147a441c8830cbd 0x6e413d48f38a6a) (w 0x24e6064827891fb 0x153429681b30c55 0x25260ca852c928b 0x1b5c161494f8a9a)) (q (w 0x1c9e393848c8daf 0x14ac296802705e1 0x14ac43b853092a3 0x1b1c3bf875090ef) (w 0x188a3bfc2ab0d8f 0x7c1c049558a8a 0x2a419488ae92e7 0x6dc2a9497f8596))) (q (q (w 0x1b6e36d82c29307 0x147c29281a90a85 0x266e232889e9313 0x1c224d0c9a10585) (w 0x1ac0aa47098e32 0x1b1e36382a88e33 0x123a392c9110e49 0xd9a2adc65f0ab6)) (q (w 0xb9c21d491185a6 0x26d62a285b69367 0x216a4dcc2cd06dd 0x3c4230485b8cce) (w 0x196032892488c3 0x1d52233c08b08cd 0x1394379475581f2 0x224633588908de7))))) (q (q (q (q (w 0x13fa29fc6670a7d 0x139c35444ff8cd2 0x1d5e27287568d53 0xf5a489c0351225) (w 0x19e400143d78116 0xe33d80028cf3 0x5c205dc68f0175 0x1a640b8467b8d2e)) (q (w 0x1a5e34d81708d1f 0xb0a0b8c69d02e1 0x1e3c32f42c38db2 0x197e3c5865e8d33) (w 0x1a42346c6d30d19 0x1b4c34a46918da6 0x2ee36980ba8d2b 0x1a4a34dc7770dbd))) (q (q (w 0x1ddc35046938eee 0x1a3e3bc868e8d3b 0x1b5a350c76b0ec5 0x1d1c38e46d38ed6) (w 0x1a5e3a386968daf 0x19e2161c7470585 0x1c3c36d46798e1e 0x1a8e36886a28db3)) (q (w 0xa359c6d10d65 0xd6c4ca40038da2 0x1b6e333884e8da3 0x1d4236fc6650ead) (w 0xc6c488470f8e06 0x1d1e38186e68e3b 0x7bc0b985550b7d 0x4c443247578b32)))) (q (q (q (w 0x1dae13788a08ec7 0x19723bbc01f04f9 0xd7c2de465d8636 0x14ec29e886a8ef3) (w 0x1c06483228f17 0x16ae44185aa8f1f 0x22ba151c2a30ac5 0x236c1b8484f864e)) (q (w 0x24462c7843c90cb 0xcfa492c9010925 0xe041bd899580a6 0x16fc0f785989377) (w 0x1c3c24849bd8b6e 0x22f424849bf8262 0xae425781310c96 0x27362fc89549397))) (q (q (w 0xfba4e7c8830b49 0x5ec29749d18192 0x50a4e9c2cd0a66 0x3fc13c49d5800e) (w 0x151435c49d78492 0x276e119887493b3 0x16aa4eec98f0abd 0x42c00545ab8af2)) (q (w 0x27860d8827693bf 0x1ba24f1c46f1399 0xdba4f2c5cb127a 0xc524f3c07505aa) (w 0x22f424749e987aa 0x12343848728917b 0x27ae18d82d30a3e 0xae409888bd0c91)))))) (q (q (q (q (q (w 0x1417a8380917b 0x27be19f89ed80a6 0x171c24749f1915e 0x10aa2e3c6490ec6) (w 0x7c00549f381da 0x1cbe36c872e93eb 0x1d0a4fbc0030e61 0x16160f185850db2)) (q (w 0x1d0e347872d0a81 0x109c2af89850df5 0xf3c18d82d30a16 0x27ee029800a93f3) (w 0x22f24fec0370251 0x15e42d248bd895e 0x28062a2895093ff 0x189a501c3c5087d))) (q (q (w 0x171a502c27f0bc6 0x1e3a2e3c4af0262 0x281e1f9878f819e 0x1232504c93d0e09) (w 0x14cc2db47338e66 0xf664d083d89417 0x150216dc01305b5 0x3dc21f4541835e)) (q (w 0x135c26c82ca9343 0x283e28485d0941b 0x10ea3a2c67d0e89 0x284624682cd078a) (w 0x110421d80c907e5 0x151e2a3852a9427 0x38c21f4a1585c6 0x2866171852a942f)))) (q (q (q (w 0x286e18283010b6d 0xb6e1b682db06cd 0x184430c82550be5 0xd2c1a383668be7) (w 0x10400780028c33 0xcf2007c36f06ce 0x150430a4a1d86aa 0x1c3425d45418c22)) (q (w 0xe3c43344bb8da6 0x1c361c784fc8c2b 0x157a50fc2cd0881 0x14b21a3c34f068e) (w 0x147a510c531060a 0xbb42204a239416 0xc1c18688a4944b 0x28a60658278944f))) (q (q (w 0x1692515c2d3084d 0xc0450945818b02 0xb8c5094a2d858e 0xc6c4df4a2f858e) (w 0x132c26382ca9463 0x28ce0838a24898f 0x14b42958027033d 0x9ec12b824c946b)) (q (w 0x4140ce8a3784fa 0xb8c23484409473 0x28f622286269477 0x1b44dc4a3f84fe) (w 0xb2a4dcc15d0882 0x117c1654a418a9e 0x152c2954a4388d2 0x28662a58a18948b))))) (q (q (q (q (w 0x291e295830312a1 0x11ee23d84730595 0x2554524c4110dc9 0xd644254a4b8a8a) (w 0x153c372484b8816 0x162c2db4a4d858e 0x29460dc8178949f 0x189213ac27f04e9)) (q (w 0x1b92529c6010526 0x172a52ac2c70612 0x14aa52bc789127a 0xa4c3134a598a66) (w 0x297614b862a94b7 0x15442dc81b90c55 0xd4c4644a5f8b12 0xe142834a6186a2))) (q (q (w 0x27a61e589e894c7 0x28aa532c4450dbd 0x45c5274a2b879e 0x1d363a68a2a949f) (w 0x296a533c3850b79 0x251451a4a5b8bf6 0x29ae458873a94d3 0x27fa536c2990c4d)) (q (w 0x144450c49ff871e 0x171e15c85c694df 0x14aa538c58b0595 0xc0c4574a7385ce) (w 0x142c28f4a7586f6 0x180c3134a77859a 0xba443c844094f3 0xb1c2ff84be90f3)))) (q (q (q (w 0x29f620382ca94f7 0xc9647489a50649 0x26962a885450341 0x172c2e882510be9) (w 0x2a062ff82ca94ff 0xe024f9c44d13e5 0xb9c460887913f6 0x109c00b82d893f7)) (q (w 0x32422042d98856 0x27ee4d982e713f6 0x2a0e16382dd1425 0x1922542c1030de1) (w 0xb1c26e4a878bca 0x14f40c0852089bb 0x271e1a989c68a7b 0xdfa544c5330a5d))) (q (q (w 0x40c21f4a8b866a 0x16da547c3eb151b 0x15144608a9186aa 0xca41bd4a938742) (w 0x25be1d0896e952b 0xb2c1d3854f1379 0x2a661f5843e952f 0x16fa54dc637067d)) (q (w 0x26541c04a9d8372 0x26ea4cac2e71182 0xd543ab4a9f85ba 0x2a4654889bc8eaf) (w 0x26f23abc7570879 0x18dc31a89bb060a 0x25c2550c3a7058a 0x152c311497186a6))))))) (q (q (q (q (q (q (w 0x2a9636c87669547 0x128a553c44b09f9 0x1592554c44306f2 0x21c1c04aab839e) (w 0x2abe20183f2955b 0xb9c22080c91365 0x2ace318833e9563 0x2ad6295830d10ed)) (q (w 0x291255bc08706fd 0x6c40cf4a4585be 0x2aee1ad82ca9573 0x18920c5c5390315) (w 0x16b229cc54d052e 0x12161ce8891090a 0x109a55ec3cf0855 0x14d42d64abf879e))) (q (q (w 0x123448084309583 0x2b1645c82aa9587 0x128a563c1b10455 0x170c5264ac987e2) (w 0xc0c51389ba9597 0x4c42474a27858a 0x2b3e3008626959b 0x188a568c4110595)) (q (w 0x1bb439d4ad38cae 0xb2c1af85b695ab 0x25e64bc851e95af 0x1ad256cc5450a55) (w 0x186c2db4adb873e 0x2b7e206860695bb 0x1aa570c2b90c95 0x324005406b86ae)))) (q (q (q (w 0x1b7a571c02306af 0x100c43e4ae588b6 0xd04174844115cf 0x2bae047837e95d3) (w 0x133e26984cf0595 0x81455c44d38a0e 0x8941054ab9803e 0x2bbe2d9820a95db)) (q (w 0x82a578c5b50419 0x23c1c14af3843e 0x2bde20183ee95eb 0x2be637a81a3041d) (w 0x240e55f83cf1205 0x1ad257dc1db0411 0x14b257ec46f149e 0x25c1c04aff8322))) (q (q (w 0x274620189d09603 0x28aa581c351067d 0x28aa432c2d310ca 0x109a492c3cf124a) (w 0x17ca480c4931202 0x6dc0d145f3954a 0x2c1618b8562954b 0x16f2583c1910411)) (q (w 0x4c449b4b0983d6 0x2c360bd820e9617 0xae449b89771355 0x288e4368a22926f) (w 0x2c3e39b87730a41 0x188a588c1ed00cd 0x21cc2e54a499492 0x10ec571844090e7))))) (q (q (q (q (w 0x2c5611e82669627 0x2c5e0b9821f1255 0x2c3a58cc5b50415 0x4fc0ae4b0f82f6) (w 0x2abc2204b1b8202 0x2a58ec2e90682 0x5cc0ed4b1f818e 0x2c864b68af90346)) (q (w 0x2c8e01384a10349 0x2c8657c80551641 0x694581cb030701 0x35c1488128964b) (w 0x83c02a896c81af 0xd961b28380964f 0xba61748341034a 0x26da1a0c57f0c8d))) (q (q (w 0xcf42514b2987d2 0x2cae0cc827a867b 0xba604b810705d1 0x2be2596c1e90b71) (w 0xe041bf82e700b2 0x2cc62da8622965f 0x14ac29881b7033d 0x25ae4b582aa833f)) (q (w 0xaa2599c5090ac9 0x25a42b148fb91f6 0x2cd6173853092d3 0x24ea59bc2e7033d) (w 0x28dc0d081750366 0x61c0bf89569277 0x2ce611e85ce82ff 0x2cee31a85150ae9)))) (q (q (q (w 0x173a59ec3590785 0x1abc0fc4b3f92b6 0x2d0e11e82649683 0xb9c49883650de1) (w 0x100c219887c86cb 0x2d1618985648867 0x2d1e18683050881 0x189c24e825d0539)) (q (w 0x99c50285ce9693 0x10fc01089ae84cf 0x7c51b49af8886 0x111450f4a059276) (w 0x7c0108530943f 0xb1444d8a9e9697 0x4fc064815c953f 0x14004810c969b))) (q (q (w 0x2d464b0815c969f 0x9ec13b8105163d 0x26f4182838096a7 0x15142964b55874e) (w 0x11de1c2847696af 0x8d611a82b3054d 0x230a5acc1630285 0x24b45384b5b85be)) (q (w 0x2d761a9833e94e3 0xbd25afc30505e9 0x142c2e64b618606 0x2d962a785b696c7) (w 0x16b25b3c2d306dd 0x1b7c3f64b698726 0x1c36335870c96d7 0x54e283815309c5)))))) (q (q (q (q (q (w 0x16945b6c38f0fd1 0x1c56335871496df 0xdb24cec99d0d31 0x13c4fa47478e8e) (w 0xfca4fac20b0412 0x27d224bc497080a 0x2440054b71843e 0x16fc1ad859896e7)) (q (w 0xc6c3f64b758b72 0x2de60458b7296ef 0x82410681d116e5 0xbac0144b73843e) (w 0x2df651082f096f7 0x14c25bfc15f0f81 0xb4c3f545118a22 0x6cc1044b818fe2))) (q (q (w 0x10141f74b838372 0x83c0e9896c970b 0x2c5e2c88b16970f 0x200a5c4c09102b9) (w 0x1f52401c391073a 0x2623eac4ab095a 0xc6c4e54b8b8332 0x207c22d87b29397)) (q (w 0x2e3e08b85be971b 0x9f25c8c6310fe5 0x16242dc4b9384ae 0x2440d981a2972b) (w 0x3525cbc20b0412 0x1c7c28740d581d2 0xc6c1b340e98cfa 0x2e260838b889733)))) (q (q (q (w 0x5ba5cdc49d0539 0x840ae4b9d82aa 0x2e8604c815c973f 0x20825cfc107173d) (w 0x1f563ea87c7096a 0x138a37cc6f91579 0x1f225d1c2c5058e 0xee416547c98faa)) (q (w 0x8c10643b38766 0xb241df43b9803a 0x83402881da974b 0x6e40d981731706) (w 0x2ea629a85a6974f 0x2eae21388db06cd 0x141a5d6c5511539 0x9743124baf822e))) (q (q (w 0x1bfa5d8c6010cb6 0xc6c2484bb38d5e 0xeee1dd82ca976b 0x147a5dbc7250a3d) (w 0x1c179487390e6 0x273a5dcc3f31426 0x155a4e7c6630af2 0x2eee31081bf061a)) (q (w 0x14b25dec1cd0ac1 0x2241bf4bbf8a9a 0xd4c4dd4bc1875a 0x1fba5e1c8af05ea) (w 0xaf432d4bc58476 0x21bc32f4bc7941a 0xf3c561486f8a16 0x2f2618485569587))))) (q (q (q (q (w 0x24408281970051 0x112c22887b49797 0x1eec226882a979b 0x116c3d847bb979a) (w 0x33c12647b1901a 0x154a2ecc25b0bb2 0xf0258cc3091632 0x20425e6c2c70592)) (q (w 0x9da3d8c7bb0f62 0xc1444f47bb84b6 0x14410448118876 0x9dc063824c979f) (w 0x165c32d4bd184f6 0x2cba5e9c2c9099a 0x2f3c1064b2f811e 0x18942068a70979f))) (q (q (w 0x832538c62b16ea 0xe025eac1bd036e 0x2d525ebcb5f1632 0xcfc4264b55858a) (w 0x15445ba4bd9858a 0x111431587b097b7 0xb14164847c97bb 0x1b460f786d097bf)) (q (w 0x125a4e8c43513a1 0x1340354497819a 0x270e33189c280d7 0x2a1a5f0c3a716c9) (w 0x198c4d54a878cc2 0x2af62758abc9357 0x1c725f1c1d315e5 0xc1c516471d89da)))) (q (q (q (w 0x28ae2768a2a945b 0x22a2513c307144d 0x1c51c48a98cd6 0x27fe33589fe9473) (w 0x2cba3a6c4ed0e99 0x198c49b4b2f800a 0x2f6e0b98bda926f 0x1382438c66710e1)) (q (w 0x13b436444e18cc2 0x213e162884e8d93 0x2402492c4ed1249 0x19ac5b7490189d6) (w 0x2eae2778baa96df 0x1c324f5c4ef13d5 0x19ac38b470d89d2 0x27ce27389f28e2f))) (q (q (w 0x2a0a55fc4eb157d 0x13a44544be588d2 0x1976276865c9153 0x2192481c4eb1205) (w 0x25c592486589de 0x2b0e2758ac2964b 0x2f5a4fcc4ef13f1 0x7a42cb4bd78dea)) (q (w 0x2f9e0cb8a368b2f 0x27525f4c50b0a41 0x149c55249d5800a 0xe443d34beb804e) (w 0xe443e14bed9012 0x7a40ed4bef8f26 0x2fce2b7805917e3 0x2fc61048bcf17e1)))))))) (q (q (q (q (q (q (q (w 0x148a5fac6330fd9 0x3fc2644bf785a6 0x1b40bd820c8993 0x2fee2998b7497f3) (w 0x6825fec3c5136d 0x2ffe5e8824d000e 0x1102600c6530b71 0x63c4954c0385e6)) (q (w 0x7413d4c058332 0x30260b187c0980f 0x302e07f824904f9 0x2f6417a4c0d96f2) (w 0x2572608cb25181f 0x15cc19f4c1380b2 0x27d602a89f4982b 0x155e2968a210aad))) (q (q (w 0x288629982cd122d 0x1e6260bc4c902f1 0x1d404f4c19895a 0x3076166852e9837) (w 0xf1a60fc5450c49 0x65c00542d185a2 0x308e60b8c2196a6 0x9da612c1690fdd)) (q (w 0x96c13c4c278486 0xae45434c298c4a 0x2df65be85309857 0x2572514c0ff1451) (w 0x23e2616c005066a 0x28a661089611452 0x2032617c0ff02b9 0x20364148815157a)))) (q (q (q (w 0x1aa2618c31b0925 0x2722354c7ef059a 0x30ce2968b7d0b6a 0x178261ac31b0ac9) (w 0x12ac3fd45fd8bfa 0x30e6203843e986f 0x9e2059c0890165 0x6642ab4c3b81fa)) (q (w 0x30fe2038606987b 0x1e8e3d183931009 0x270a620c50514e9 0x9ea430c9ab10c2) (w 0x102c3134c43804a 0x7c6034c458bfe 0x311e0818278980f 0xdfa624c19904ed))) (q (q (w 0x2a1a625c05100b2 0x18aa3acc6610eb2 0x4245954a8795be 0x25b402c8c3295bf) (w 0x2df404b8919041a 0x30ce28b8a390332 0x3136149829702f1 0x18ea558cab10015)) (q (w 0x56c2204c4f8b86 0xb742318c518702 0x25a44494c539186 0x151451a4969839a) (w 0x315e357889298ab 0x6145de899104c9 0x1cba4c8c23d0a16 0x6b42a1834907f6))))) (q (q (q (q (w 0x15942e885cd05fa 0x26440fc85210a4a 0x21b4463850b039a 0x1adc4ad86bb130a) (w 0x1cbe0c2823d04ca 0x264600581a3179d 0x1e021b5c18506d5 0x19a44334c598cd2)) (q (w 0x7e44288b4298b7 0x209441181cd030a 0xdb2428c8290fbe 0x1a6262ec1fb1166) (w 0x198c32f4b419682 0x1826206860898bf 0x31865e286011219 0x1da259cc3cf1671))) (q (q (w 0x94412085f10d66 0x9462f18a3c8483 0x29618580a5006d 0xdb4169831b105d) (w 0x21243fa430b86de 0x1f840c2882e8d67 0x2ef251ec1fd1126 0x2145764c638af2)) (q (w 0x198c1c985aa98cb 0x2b16562849098cf 0x160236cc4b10db1 0x12c436e4395872a) (w 0x115c39c44b18966 0x1b6625986d88b03 0x63239cc5c317a1 0x6360fc81fb0022)))) (q (q (q (w 0x31a614382830cf9 0x1a740c64c6b8b06 0x20c49a418d8cf6 0x31b64c285608d3b) (w 0x82a637c4ab09f5 0x2544b64c71811e 0x2540cb820c98e7 0x2b8e1998ae298eb)) (q (w 0x2efa63bc33306fd 0x7a45ba41918322 0x31b462f4bbf914e 0x14cc4a14c798af2) (w 0x31ee35f8b429287 0x2c9263ec12b11f1 0x83c57c8005004e 0x31fe095815c964b))) (q (q (w 0x1242640c17b04d5 0x45a2aec64b0aba 0xe7c427464b93c6 0x198c1ce8c6e909f) (w 0x320e00f8aa498df 0x2b32642c0a90a0d 0xfec2fa4c87895a 0x322e2a78b8e9913)) (q (w 0xdfa646c2b50cf5 0x2e9a59ec84d167a 0x1e025cac1bf172a 0x11144aa4c8f895a) (w 0xbf42a14c918bc6 0xb2a2a1c5210a4a 0x5f4132435f86be 0x7344ce4265850e)))))) (q (q (q (q (q (w 0x324e2c782ca933b 0x174264ac5ff12dd 0x2562644c5cd1912 0x8440fe49598256) (w 0x32662c485bc992f 0x16f42df85931481 0xed61da83ba9483 0x73415343bb9482)) (q (w 0x2f3c1dc8b1e9937 0xee60cc8b2b04ee 0x17425cac2231729 0x2f3c57d4c9d8a16) (w 0x1294157865a95f7 0x32863178516993f 0x18042a9830d0c4d 0x6fc4a44ca394a6))) (q (q (w 0x1d163a285869293 0x142c3a8898f0ac9 0x96412e8276994b 0x263618d898c994f) (w 0x224a654c18f17a1 0x16e24b5c1cd12d6 0x2dac3fd4a7194e2 0x112c1c8880696d7)) (q (w 0x1f5a655c4f909f6 0x5ec0fb8cad841a 0x25d20fbc21100da 0x7ac4534caf85a6) (w 0x25410741f183e2 0x13e422587a49963 0x2fbc5534cab9956 0x2fb45534cb38fa6)))) (q (q (q (w 0x32ac65984b5108e 0x32ae1878036954f 0x200c3cb838f0f41 0x1e8622687ac8f2f) (w 0x12ac401c3910ff9 0x16fa659c4f909fa 0x32d61d785510452 0x1eb265bc21d0415)) (q (w 0x5ec60e46718ce2 0x8840c7820c9973 0x32f60d88a349977 0x15be02c856f1439) (w 0x28763f480770f29 0x1c743f84cbf83fa 0x33063f487ed0fe6 0x1e9e3d384ab0f31))) (q (q (w 0x1cfa661c359077d 0x4c43e14cc58cda 0x6545e84cc78ffa 0x332e2a2862a9993) (w 0x1914324834d0b09 0x191628b852c8b0b 0x3e4041819d16f5 0x17fc31340318062)) (q (w 0x2dee00282f281f3 0x333614882451875 0x1b1a4a9c95304d5 0x6145fb46c7847a) (w 0x268e4d1862a97ef 0x333e11e83cf0ba1 0x334609981350cf1 0x1c561668a590e29))))) (q (q (q (q (w 0x2d12147c6c1051d 0xf2419646c1839a 0x10ac168842e865b 0x174449f82ac85a3) (w 0x296625687c0927f 0x5e25a2c58f1369 0x6145f44cd383ca 0x137e22584de99ab)) (q (w 0x2ef266bc1cd1071 0x116c4034cd98a16 0x116c3c847af8f5e 0x13ec3d783910f4a) (w 0xa4c5674cdb89f2 0x33760b08794959f 0x211e3de845b108d 0x13f427c84ab17d9))) (q (q (w 0x336c255884699bf 0x1ef4226881299c3 0x204e6708cde8f7b 0x13ec3d7838f0f71) (w 0x17ca3d7c4f109f2 0xe641a588430802 0x14a43c4853510e2 0x2e3465945f398b6)) (q (w 0x336c40987a71042 0x9c421c85308f4f 0x204e55a84408f73 0x552421c35909b5) (w 0xdcc251406180c2 0x204e1738812971b 0x26cc5178ae31181 0x29cc55a88771792)))) (q (q (q (w 0x24ea571c55705ce 0x32ce3c78a37004e 0x1102664c1751991 0x217442c4cdb85ce) (w 0x110c181848090b3 0x14d442c4303887e 0x337e173887c8903 0x30e64c08c390c09)) (q (w 0x106e01284370835 0x220e10b888316d1 0x6824bec53512f9 0x160c38b4ce1804e) (w 0xa3436186970586 0x216c42c85ed0bde 0x1d2429a83950eda 0x2ffc465428d90ba))) (q (q (w 0x121610b84848587 0x14b22c1c5790edd 0x4a22f6c195037a 0x12d45f745ef8812) (w 0x14a443386c397da 0x1e4c1ce87ce8edf 0x1ea422687c48f27 0x216e2f288708f9f)) (q (w 0x572438c08d06c9 0x6c0524bff811a 0x2a863178aa0814b 0x2d9a359c1f50d65) (w 0x13b45cc44ef89de 0x2e662728c8696cf 0xe52614c2931851 0x13a42c043958cc6))))))) (q (q (q (q (q (q (w 0x16063338ba889d3 0x25f25d4c4e518dd 0xb1c645497d8cce 0xc2e275830a98df) (w 0x2642272c4e50df1 0x139c55346f982e6 0xb4627582d089cf 0x2ed2274c66909d1)) (q (w 0xc1c52a44eb89da 0x16ae33185aa89db 0x2e921ddc2270775 0x7a40bc4991858e) (w 0x1e4c1ce8c1894ab 0x1e4e29488671116 0x1f32387c70f1731 0x14cc2e0488b8262))) (q (q (w 0x298a553c211070a 0x85c3cf4a63894a 0x160210bc1cd19ae 0x100c25145818e9e) (w 0x20b43e48758974b 0x3a2414c82b1052 0x15e4631853f112e 0x14fe1c984ee81d3)) (q (w 0x205a44bc131126d 0x30b25dac7cb0262 0x177413b4c19811e 0x18dc40d42778332) (w 0x17cc41b4c878dbe 0x2cec101837e906f 0x335e18985749917 0x2b8a654c1751951)))) (q (q (q (w 0x29cc59a8813036e 0x204e2228a02836f 0x2a12571c4af1855 0x7343c24a8587d6) (w 0x27864f088ca9857 0x2482671c4ad103d 0x2fa2672c2cd02f6 0x1641054ce782f6)) (q (w 0x33ae0c78bce99d3 0x23ba676c249188d 0xe3c27748ef8206 0x1fec42d87f699df) (w 0x166a42dc7f10fea 0x82c59d837f03de 0x33c60ea8335011e 0x216c679c45b0f59))) (q (q (w 0x1fb4255883699eb 0x170c29487f50c6e 0x9d241bccf319ea 0x17942e7861302f6) (w 0x1fec3fb85351242 0x33c51b42758fe2 0x1dcc13a4cf384fa 0x1d443c4876d12b6)) (q (w 0x110416683c510ba 0x1fac07e8445087e 0x1fd442d88370896 0x216e31a87f284eb) (w 0x317c2bc81ab0b01 0x1fec3f9828d0902 0x43c13186350fe2 0x2112146c83704ea))))) (q (q (q (q (w 0xa3613a828d190e 0x23a40c381330cd9 0x1c241ca8921091e 0x12ac446874f10da) (w 0x1fb429a8c5f007a 0x1f5c3f887fb0016 0xf14547845708a6 0x10fc1f38441059a)) (q (w 0x111422587eb01fa 0xe5641b8275051a 0xc4c3f4838515d5 0x12ac337865d139e) (w 0x1fec3f687f30a6a 0xe5431a800b0fe2 0x10fc1f383c5151e 0x111422587eb01fa))) (q (q (w 0x1fd441b8275051a 0x13940b08a5884eb 0xa3607181090fd6 0x17ca1cac08502dd) (w 0x14d42428795051a 0x18f45fa87d70fe2 0x9d427881090f62 0x18bc49d428d81ea)) (q (w 0x121603f8a8a87cf 0x2413a828d07cd 0x21c52c87ae851b 0x25f43ca816502c2) (w 0x57442e87110e92 0x2c3eb8bf501fe 0xa3614682750fe2 0x12141be8a770fe5)))) (q (q (q (w 0x17cc30a83850fd2 0x1e243b9853518b6 0x1eb407e83e6890b 0x1214225845b0fd6) (w 0x21743a4897d0f2a 0x243f887d70c7a 0x1f021f3c057009e 0x14a45fa84ad0272)) (q (w 0x112c21f87ea89cb 0x3342728581888a 0xa341f3800b018a 0x314005428d84ea) (w 0xa3614687f487cf 0xb342f98b010ffd 0x1bf41c2842f157a 0x2fd44468c5b0c2a))) (q (q (w 0x3d43d887eb0c7a 0x22c0ae889501c6 0x1396146827509e2 0x12163f884850f25) (w 0xf143e0870f0fd9 0x112c3f581090b02 0x15c09d8141090a 0x139413a863d009e)) (q (w 0x2e1c613817884eb 0xe04166892102f6 0x1fa43ca80891976 0x1854448827f070a) (w 0x2174388848118b6 0x33ca242c7890ee6 0x2a3c2c0844119ca 0x111422587eb0206)))))) (q (q (q (q (q (w 0x1e243b9800b090a 0x9d613a828d0fe2 0x14a4146ca590fd9 0x1fb461887e8890b) (w 0x9d43fa44e58fe6 0x10e425142758ff2 0x1c3e04588948be7 0x123a3c9c0ff11f1)) (q (w 0x223438485291026 0x97c09082a08f5f 0x2a3c13e80d1031e 0x40c12483eb19da) (w 0x1ffe2228a168243 0x18262f0862f0c11 0x1f0c55f808d111d 0x316c3a686fd070a))) (q (q (w 0x1f143e8844b111a 0x300a3e1c4ad0f96 0x1f161f982c70806 0x3272409c07d15d9) (w 0x16143c04837879e 0x21bc3f948458956 0x1fea447c7f10fee 0x42449d4a178dbe)) (q (w 0xb5c17c83c694b3 0x2af4419842f0856 0x38c004893a94ef 0x316c37e84a914ee) (w 0x112c01e888d0a52 0x1f144db4aeb8fd6 0x29660048a588f8b 0x38c47a4aeb95d6)))) (q (q (q (w 0x316c37e84a914ee 0x112c01e888d0a52 0x29de575870f0fd6 0x4a4575c29102f1) (w 0x204c1058037043e 0xdfc57785749807 0x2bbe0ea8335011e 0x30c636f862f0ff5)) (q (w 0xc8a643c7eb0896 0x321c08485810bbe 0x327653b8c3114ee 0x285a672c9110595) (w 0x1c3c3f54cf58896 0x29dc64e862f19ea 0x29de1118cea8e1f 0x19b40e683211949))) (q (q (w 0x5c17c88e90fe6 0x2d43fb8abd157e 0x223437e895f1276 0x13f427c84a9094e) (w 0x1fac3eb885d0e22 0xc7c2494c9d8e1e 0x1a6c33682d9026a 0x2afc00b82f911d2)) (q (w 0x246c41780b5157a 0x1fac64e800b1066 0x1c3c44687090dfa 0x13e425484a709fa) (w 0x339200bc85d0e22 0x194c38c446188c2 0x5bc164843d0b22 0x2d4404384610606))))) (q (q (q (w 0x26dc0608a270206 0x40c3c78323087e 0x1c3c27880170016 0x13e42528275142e) (w 0x217438884fd070a 0x11046598580802f 0x112c181c7eb0212 0x321c00bc017088a)) (q (w 0x1e3c3048a8e88c3 0x1c660058ced0492 0x5c289870f08c2 0x18c467a8302802f) (w 0x5c3188a17088a 0x1fa200bc0170c6a 0xd5421e43038f26 0x11864dd837b058a))) (q (q (w 0x1fdc3f8874d0605 0x5c3f5844b0016 0x19fc27243038e1e 0x26dc3f483c50636) (w 0x40c3f9850b0f26 0x1e2449e888d0e12 0x1fc43fb8751131e 0xc0c0058a170c62)) (w 0x3a6c70f002e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224851335921670),(7,1012735900909727103666564030482),(11,2765605500620539529882923422434996714669326427),(24,8523328107792261324935),(26,95),(48,66497856833785376934101131),(50,9334975834338937225364),(53,111611974123661),(82,114910240563337),(84,123709286916303),(86,128658296430691),(89,62871780364736984255660168),(93,130869245464505973024653331),(106,46524764892700989860755427303318700039),(107,65289853396423623583121544),(116,517290349550174368700421426915617246928940),(124,1139547609419653304),(138,2029371555880986820614),(139,132506252378321),(144,74962366902101368617779347),(169,623989789920938291659305222299),(184,222104838832168),(191,31131758528153741401669642),(197,727942899128487870845396770822),(198,6125540256393235927987932551790632),(200,1121523315976298665),(207,8523413684433464967302),(210,113813011087535),(219,74962330121229603585056975),(225,1914089222441615402),(248,1121528813870096557),(251,3288653839),(267,8855491076861515391019),(278,131953275027600),(279,1085491219147604166),(282,1414199006162493482),(285,16912490593),(288,36272091640008663909163026),(296,136901546647641),(306,11437526291494759424041),(307,7505259151439076775040469900345366),(314,614090803521052000414520320094),(315,8966158076143683952815),(326,119857237205085),(327,4427475311459307946008),(337,13355929156954310025243),(353,73148498417721920294600872),(360,6936839127603273488371326264623110),(364,6937391252185562137352696987500616),(365,6775131975356348764950071230414920),(370,833265998702715032),(372,118211392954503),(385,22655974081894020808594553857278923843610079903835),(389,827014676888993628745944915982),(394,27506161805062804009533446),(398,127007620407462),(401,8486326530506415587462),(402,32039633624114613744893962),(406,284752506234715910802440798214),(411,136904768684149),(414,579422437386256546727319519370),(416,114852675792886373519163437),(419,1630361895557636173),(427,116008611299462),(431,130306960687304),(434,1040449725315334286),(437,31435871654542306642878486),(458,1008902534268649615),(465,116562259992721),(473,123709286916241),(474,132505379938449),(476,1040432681274704047),(477,1121528812594897041),(483,27506272503542194532073478),(488,123709622419609),(491,75264487681039784630943883),(492,34457559077345613054541842),(499,85222285721734),(525,119310837670039),(527,132505110683697),(529,93469629595694),(530,1360145914492403726),(534,1135030266232520860),(537,977399330801049742),(542,9150670557827942711496),(560,614091105900292572028834799814),(563,129204361674891),(565,119311441690777),(571,132502963167313),(573,136903761952921),(576,38690090848697360352739384),(578,8043483048054488809560),(587,133055739748507),(590,136905573990569),(600,1837537373954220104),(605,37480131907821365445066780),(607,9187577558973267247304),(609,118211594494102),(610,133056142303399),(611,121510733349021),(612,101167352160403),(615,123709890822301),(617,1013428677374443677),(622,8265136760399987286172),(623,38690090862204860699959352),(624,4612231017210527285304),(626,104580717454789894455574554),(627,7140032177226189398194074076061783),(628,1585333595798102089),(629,12765628834750780792858),(630,1135044011537080521),(631,12322888959833724805134),(639,36574286124867379909812249),(648,1094503917571063974),(660,576514084926357592),(668,1121530463137489065),(670,13208413748962376736809),(671,100949475365900790123339790),(672,7627077366491404415415201427030088),(673,891425031574052344718489354278),(675,1085494518957547718),(683,9150666051479267508390),(685,4722789871818260496410),(686,517286689427102108695301729244003095109658),(695,130305953980587),(704,945838393240854617),(705,38690238436166247341867100),(706,63140926257732844179407098236942032968),(715,1080994218401956011),(717,1135039063399211180),(725,4612194984015461744688),(739,7708172398800220013494627191185437),(748,16443400371),(758,1040455771018895529),(759,65289853522526062416937096),(761,66499000721093873307435159),(763,1139547611231748312),(766,8966135550450710519986),(772,74962366951659658565591218),(778,4722875442960160981071),(780,12322848430735546228806),(802,1089999768255258790),(805,9187573055923462873297),(814,4722848418613416312911),(815,28455207006),(822,213856219643910),(823,563003285842837578),(824,136349642858551),(825,113810661916807),(826,1121520016703504534),(827,1135037413930541228),(828,222652312666118),(829,213308745809960),(830,224853617901608),(831,916185041101089603360561643547),(832,73752592532275843088703636),(833,13356005721448725102666),(834,2810167),(835,3547451),(836,1121528813870252208),(838,3547409),(839,216057524879400),(840,3547417),(841,3186971),(842,3547421),(843,220455571390504),(844,28992077918),(845,3187015),(846,1040445877024596103),(847,1139547611231617208),(848,3252597),(849,3350823),(850,930969599781064652067789275161),(852,67707188279069706839261206),(853,20335034462),(855,3547439),(857,131951059410991),(858,136904298930380),(860,9298244509318241820880),(863,3547447),(864,1630414672719790127),(865,76169927396920719559073873),(866,264948790558054204299589271594),(867,4722884448507866308634),(868,32342381650910976496230442),(871,1925244),(872,130307833077937),(873,218258695880776),(874,8523206506205483950226),(875,3285347),(876,1824026575072108616),(877,111227595520068409375907920),(878,224306009833544),(879,68725987041368),(880,8892375597952793968813),(881,123709286916174),(882,9298280542513307254996),(885,3481935),(886,3514703),(888,1040449725517127830),(889,12765709902292852490266),(890,96218677321870),(892,69519950035413761118060678),(894,3514711),(896,3383643),(897,3416411),(900,3514715),(902,1585329197751664719),(903,38219016941101346818104707396223615067),(906,911193692718559914615343013959),(907,13577312604388663763017),(908,5030639290086280484489550432911494),(910,100949254004974105169363023),(912,114363102093451),(914,2941263),(915,316941969976585272188461531210),(919,297140370178357800864238198831),(921,287236849347507371761057022026),(922,1544765462205054998),(924,828762948831068275),(929,33853797224871843798024232),(930,37480832969660159670714408),(931,12802463769505168965646),(933,1035925232752582790),(934,22655974081894020179768049576948098104879020204120),(935,3481969),(936,27918336094),(937,4722929486155689426973),(938,100616656593031),(939,623996742093032377856596467912),(940,4612231017210527318076),(945,1414199008578387997),(949,101716839293074),(951,623984045235574551670631940184),(952,9187577559523492823249),(953,3449191),(955,824256598411174023),(956,1085489020191482032),(958,15200693630821596889168),(959,576512433376804890),(960,576514084926357584),(961,8301998703555248275590),(962,576512432705716250),(963,995365892903387224),(964,28186771550),(965,36573880323514957748928556),(966,4722789852024635015190),(967,1035943925054292115),(969,932345739924947091),(971,1080977169931051089),(976,83569393999959),(977,8929151952371149840465),(979,58491143595840572172175143684769849438),(983,532359556333752450517396316186),(984,1117015867252736089),(988,69823804979456082334638231),(989,1103483076057931942),(990,9298122867041077305433),(993,329431550825169183452502256897535991586907),(994,599232500292500697545736077446),(996,1135030266030686301),(999,7895909108658951888924),(1002,1135026963334570077),(1023,118211593576471),(1025,8043708210992957235217),(1030,846824135148410040490903928854),(1032,8597218685024632193230),(1033,1085463728873414795),(1044,5111781311527983705351631355494460),(1051,111829881547431942942285874),(1057,9298167940976811344081),(1058,517250467903347459517702971280525500252232),(1059,9298275989428407902297),(1060,95667176218673),(1061,14832836817),(1062,113813011112078),(1063,8486515704233438339277),(1064,4908922549543589389457999524134959),(1065,38690090763120168722120729),(1066,9150621011627119288416),(1067,3383599),(1068,4722911475605470642232),(1069,1990762),(1070,27717009502),(1071,118761685926023),(1072,37783101309053563100954672),(1073,114363102478471),(1074,284757342233196325944452268046),(1075,576514084926324816),(1076,3383611),(1077,3099395317540793450536),(1078,3481959),(1079,38689869460746878073749542),(1080,1040449725315334283),(1081,35063091988392191936053318),(1082,100617260548153),(1083,9150666051479267770566),(1084,972895730972352647),(1085,1080963428250878096),(1086,977397681265098894),(1087,1085491219147604103),(1088,3023183),(1089,38689795660254835544285201),(1090,11142297321521979711530),(1091,828762948495392903),(1092,1661854653933207566),(1093,1053928081825947675),(1094,28723642462),(1095,73148646198809850488078374),(1096,12987016787982040104977),(1097,1360145914559586318),(1098,118209782169742),(1099,37783101309053563839045661),(1100,132506722082992),(1101,118211527385238),(1102,1950088878576943126),(1103,8486475169637500305608),(1104,101717040849042),(1105,121504357154906),(1106,1139543212648366288),(1107,1121528814205984944),(1108,1585329197751697487),(1109,1044962122311065775),(1110,8338468814851498491950),(1111,8486466158589753508040),(1112,3514721),(1113,2744623),(1114,3449143),(1115,75264635363109005894017224),(1116,2842939),(1117,3416379),(1118,38690238436155800907563037),(1119,1013431426891784399),(1120,1040449725382910154),(1121,139103322218696),(1122,123709622509772),(1123,3481903),(1124,1121520017039089872),(1125,8486331036855090659496),(1126,123709890977992),(1127,14698111110),(1128,8302003222551797006486),(1129,747680009636225049),(1130,3449175),(1131,3383639),(1132,1950085030084919310),(1133,2810191),(1134,1040432131183337622),(1135,2892119),(1136,3416445),(1137,1121530462063755417),(1138,9799065678),(1139,113811266068650),(1140,213310893555784),(1141,13577884572536523063344),(1142,130307229155533),(1143,986407080079843475),(1144,113809252540550),(1145,13208413754460270772294),(1146,96217603424395),(1147,120406590734470),(1148,113811198787734),(1149,2213861520664204460058),(1150,824256049930616982),(1151,3383631),(1152,27506309415048039130251290),(1153,34760011924706101771681818),(1154,16644055165),(1155,76473745672688418151997656),(1156,9335174030110500782264),(1157,16644055153),(1158,16644833409),(1159,1544791853705510950),(1160,76473708761179823231574216),(1161,64685131804301781553561614),(1162,10470006845),(1163,1044962120432017583),(1164,1040432130981970062),(1165,8929260079443331440723),(1166,133055537406035),(1167,15771295827),(1168,13208413754460270542886),(1169,8634085096041432768608),(1170,284757342233196325944452268058),(1171,1085495067505434797),(1172,972895731307430035),(1173,9150670557827942449320),(1174,132505715417264),(1175,1080987070167130256),(1176,1040449725315760270),(1177,3383659),(1178,1040445877024571527),(1179,37783101309053560886108186),(1180,950360688727310483),(1181,73148498413213370851410054),(1182,3449203),(1183,4243192534800011706394),(1184,3383667),(1185,132502963200105),(1186,1121523315976634537),(1187,833263249520951440),(1188,1040455771153162409),(1189,14429642890),(1190,4243021383169959215126),(1191,1121523315976364201),(1192,8560329705974331457736),(1193,16624574905800796888285198),(1194,1121530463808970968),(1195,1918659564040838266886),(1196,9529679895),(1197,3416435),(1198,8486466158039661658246),(1199,100615448510598),(1200,12282159242),(1201,936862532081139847),(1202,13651153631026661179442),(1203,128654740119690),(1204,3984978645766543630350),(1205,3947873474142919671822),(1206,1053938531213361290),(1207,132505379938511),(1208,121510196502728),(1209,936862535235461255),(1210,13208332681418425950255),(1211,3121467),(1212,1400676665629884486),(1213,1058466322848465038),(1214,111225640025575111036100625),(1215,71032878418060948539039944),(1216,1117027414004408500),(1217,1080992019110232231),(1218,3481963),(1219,103915594293390),(1220,891425031574052344718489616454),(1221,1414193508939915290),(1222,13355929156955451023407),(1223,3416427),(1224,1008923428546789520),(1225,8892339564757392785560),(1226,70730683825120790760251596),(1227,1670894292203814954),(1228,35063092006408789468790858),(1229,75264118786712700272099528),(1230,4722848419710847303727),(1231,1085497268072218825),(1232,118761685926041),(1233,108208048306936699987705926),(1234,9187564044322335940742),(1235,1085491220020134095),(1236,13892706350),(1237,14020088508102268911676),(1238,1925210),(1239,8486470663288824971407),(1240,136905573990505),(1241,1040450275608510671),(1242,1121528814205984976),(1243,8486470663288824971398),(1244,827009236169686802115452338255),(1245,8634058125577939419334),(1246,9298244509318241714380),(1247,4722789871818260430877),(1248,8302003220902328230038),(1249,13577366650333239574576),(1250,118211594215559),(1251,121510599155912),(1252,114363102478511),(1253,316950432973898964300431220765),(1254,9187573055923462799573),(1255,4612194984016132948048),(1256,119861331779735),(1257,127000640020519),(1258,119857237680263),(1259,133603012305043),(1260,76171514199766513923891408),(1261,100615380738099),(1262,1878060425422848074),(1263,968374535333232778),(1264,8486331036855090684078),(1265,9187573055923462873301),(1266,1508769654561849426),(1267,100949106390483070995275783),(1268,34759974995184208725999622),(1269,2170475350252355925755882562535503),(1270,69521130771167260804972683),(1271,4746653365566915466453483746058440),(1272,579425459663930110651060027592),(1273,12618009843415447429145),(1274,792729752087707787),(1275,198463056855046),(1276,284758853980834210783664201807),(1277,1040450275608494287),(1278,4381495706021261461097490666356870),(1279,111225787599529900205940815),(1280,75264524642109967228846280),(1281,118761685434451),(1282,73148498413213370851410063),(1283,73148498570860252624249006),(1284,3039579),(1285,132506990542953),(1286,139103053611165),(1287,1666456664415027250),(1288,856719797112265680849350508615),(1289,8929206035155875692742),(1290,1085494518957662409),(1292,1121523315976626377),(1293,132506990485703),(1294,113259361722383),(1295,118207567044679),(1296,1040432130981437511),(1297,128457260727661745998151750),(1298,1040450275608019079),(1299,9335137988668561154249),(1300,932346290217803914),(1301,103367400792108542938767439),(1302,1089990971021205705),(1303,8929264583050610270409),(1304,38689574254288856049901597),(1305,127008090284167),(1306,8560329705972183711912),(1307,1089971726278901906),(1308,133056410607751),(1309,1121523315238314134),(1310,91282533493058971835424782),(1311,136905572950073),(1312,9187564032779745624237),(1313,136903762043084),(1314,1121523315976560841),(1315,8560329705974532849870),(1316,9298280542513307295960),(1317,76171514204273961841959128),(1318,9298280542513911234761),(1319,8892389116998885998797),(1320,101716906614956),(1321,1139547610493149365),(1322,130304208887976),(1323,4722888963654916227154),(1324,73148498557333508340146310),(1325,1121529912375042229),(1326,1121523865061089449),(1327,9335174030111171870889),(1328,1121520016703463627),(1329,123709554401361),(1330,119305401016411),(1331,132506990280785),(1332,75264192600716640590938286),(1333,2974049),(1334,1121530462130856089),(1335,9187573052624927908041),(1336,76171514199765411257778348),(1337,1044962122311327951),(1338,8486479672687237652682),(1339,1085468127255666827),(1340,1121515068766748853),(1341,9335174029561080512725),(1342,134704336044232),(1343,921139219441970303187357958226),(1344,1139547611365736648),(1345,8929206035155875651785),(1346,8966158069548157690003),(1347,76171514217785310546690228),(1348,127006881923177),(1349,1058460275534053515),(1350,972895731106373779),(1351,1094493471136735379),(1352,9298244509318241714379),(1353,9187564043225576104141),(1354,1058460275534569670),(1355,76171514199766512648708300),(1356,1094493471136465043),(1357,1094503366003351690),(1358,1085495067505270953),(1359,8634058129426230091926),(1360,133606837706953),(1361,1121530463137759433),(1362,1049465169229701254),(1363,1085497259615461425),(1364,544759813907237043329574289551),(1365,1630361895557480459),(1366,114363102445713),(1367,1089990971155439762),(1368,8523368657784717525126),(1369,1139530566184034442),(1370,9150666051479267909830),(1371,114363102478481),(1372,100067437764751),(1373,130306356682952),(1374,12618090910408166268950),(1375,12618090910408166268998),(1376,111225898316026437949849648),(1377,34760011924705551143452694),(1378,28413151371721600210911258),(1379,797232803100287120),(1380,599229478014840648822615654546),(1381,9298280541962477576307),(1382,12765570287955625000989),(1383,1139547609419407541),(1384,134705007132872),(1385,9335174027911947329752),(1386,2974031),(1387,8892375600151817486536),(1388,1121528813870399686),(1389,1121520016837714127),(1390,9187582063123053093072),(1391,1040449723772100783),(1392,14020102025498287898653),(1393,14020088512500852285469),(1394,563016480385097753),(1395,977397131509285006),(1396,968387729405624455),(1397,833266547921584281),(1398,1085463728873414798),(1399,8892389113699142852747),(1400,8892380097151891718286),(1401,1085463729074946190),(1402,932356186829086859),(1403,981904030141407378),(1404,8486322025257252274310),(1405,1053939081573400742),(1406,9187564045425740357849),(1407,1044962122311000233),(1408,114363102445743),(1409,70730204160228680669446282),(1410,13355929156954645700650),(1411,1040428282691272873),(1412,1085497266528559277),(1413,11585118287072999104541),(1414,96218677100583),(1415,1634898480936575074),(1416,797222905616375946),(1417,972895730300936330),(1418,1396179110161997846),(1419,9335169526511208620205),(1420,70428415436174596618125454),(1421,120410952851598),(1422,73148055835488931839885447),(1423,98416425255046),(1424,70730646769481062965952646),(1425,8080606245626125181063),(1426,579425459663898571157869510798),(1427,1053938531213467790),(1428,69521315270132641979064454),(1429,1040432681274695830),(1430,1085495065357689003),(1431,7933036814229268979851),(1432,9187577559522083479729),(1433,1630427866859126826),(1434,1040455773166624934),(1435,69823804979453883109982342),(1436,13651113095329869389879),(1437,1062978720112394410),(1438,72543814313632103021019278),(1439,1878064824006098994),(1440,4722789847626051567654),(1441,1396179110161997862),(1442,9335174030110903369933),(1443,128107534688406),(1444,9187577545776375971992),(1445,127008760782983),(1446,120410684416142),(1447,963870386017198219),(1448,100615649869962),(1449,101167352037514),(1450,9298244509316563935374),(1451,1121528813870399654),(1452,1013429773328859274),(1453,9335092956520846581959),(1454,1053963823470960778),(1455,1049465171377447046),(1456,1035947225669755014),(1457,13651113095330943262770),(1458,1121528814205796553),(1459,12322906976431257542726),(1460,111225898279992691517685777),(1461,138553095626840),(1462,113257281757265),(1463,13577731441903123890273),(1464,8892118868581959295122),(1465,1085463729074913426),(1466,9298244509318241452204),(1467,119853948723275),(1468,11745247375),(1469,1035941177416278155),(1470,8523413693231168536710),(1471,1253404),(1472,126458199138375),(1473,101716571013289),(1474,995415378779332754),(1475,788225053686874250),(1476,118209245298823),(1477,571990564581816351695794421894),(1478,66499000698579723998519450),(1479,1085495068646342832),(1480,2072682),(1481,833266548525547670),(1482,1139543209292456105),(1483,8486335539904828006570),(1484,1558298803491717149),(1485,75264635254997872939532440),(1486,554663635456598577389639958668),(1487,118210855911559),(1488,62266099870727869073277062),(1489,1135028616763613340),(1490,8117553800061904306330),(1491,128655277023401),(1492,12987070839973862924305),(1493,26599578134329822517215302),(1494,1121528812326559913),(1495,1085491220020134100),(1496,9335174027362191507637),(1497,2810159),(1498,1035947771532460059),(1499,1508763056686776390),(1500,4908912642396202648349303235002568),(1501,131957033476281),(1502,1630362445917470767),(1503,623997044324487282614945054891),(1504,1013423729169260689),(1505,4746653366473757432139193024839814),(1506,16913268865),(1507,9335151509361906786461),(1508,1117024664621293736),(1509,891813343278465159),(1510,1080981022584717456),(1511,96768768655499),(1512,1089972277175812262),(1513,626471413208890032881357258924),(1514,128104850071694),(1515,576949579437753854169768378502),(1516,8634058125027780444298),(1517,9298280541963685331113),(1518,8560298174177856389209),(1519,1008925627905581208),(1520,1121528814205788361),(1521,1085496714558021774),(1522,9187568539678377894089),(1523,8929048386624566739079),(1524,13208386729564038815782),(1525,128106460790951),(1526,9298086833846011830353),(1527,7600761199081552486428),(1528,1067481766359851174),(1529,15906463915),(1530,2072666),(1531,108202698242195238399959087),(1532,96768767614991),(1533,9298244509314483322985),(1534,8486470661086043488339),(1535,113809789468811),(1536,1139543212446687408),(1537,22016277165034469689739270404583976145061246230662),(1538,74962293209700666021634215),(1539,101167351849095),(1540,1843228),(1541,133602945056915),(1542,1094475326510383247),(1543,4746653365566915461945481910894726),(1544,4746653365566915461932287771361414),(1545,69521130766643865874161798),(1546,981896882577301642),(1547,828762948294213779),(1548,8671005660219421614219),(1549,82209907568657337390530567),(1550,127558852329543),(1551,1121530463808970936),(1552,828762948495360138),(1553,6789226074075735326858),(1554,1187936),(1555,828762948898177171),(1556,1121523862846480534),(1557,4722848419710176190490),(1558,8671005660219421343883),(1559,100615649910926),(1560,133597173080152),(1561,73148904471297913834102959),(1562,13355924648408021327914),(1563,138544975421531),(1564,9150688575523980214422),(1565,968375087236792473),(1566,74962256293718160435437736),(1567,1135041812513841332),(1568,8486515703133926711498),(1569,896317493198766215),(1570,1139547609755197624),(1571,968375087236792467),(1572,1040432681274720431),(1573,114363102224523),(1574,136901614297260),(1575,138554170359923),(1576,972895730972352710),(1577,9335065932723656458447),(1578,75264524642109965081100456),(1579,1950117465745121294),(1580,544988887534764112),(1581,544988887534731344),(1582,232756908816962640674497576974),(1583,233104854622302),(1584,134705208270977),(1585,13356005721448725102639),(1586,132502896590993),(1587,37783101309054662545375249),(1588,1842038771873669164),(1589,123617277286611945135743031),(1590,1914089222441812010),(1591,1121528813467541680),(1592,932341891634380939),(1593,8634008567837344481415),(1594,932345739992227975),(1595,986402681496125579),(1596,4612194984015730294826),(1597,1950121864328568870),(1598,113811198754843),(1599,10067492891),(1600,1396207697397170198),(1601,1049465169229701263),(1602,1013430876934668495),(1604,921139219441970303187357696050),(1605,584378731421040985658298343599),(1606,1747430194014388253),(1607,4722803383716654219293),(1608,1121528813869506649),(1609,1139543212782420168),(1610,9335174032310597722319),(1611,1360184397399375886),(1612,1139543212648169648),(1613,1414189110893363247),(1615,1139544861981777981),(1616,16980459747),(1617,626472924366146514227314466984),(1618,38689869460746878073782314),(1619,103916131229862),(1620,1089972277175771305),(1621,1049431081818857606),(1622,96768164479022),(1623,108202661326189092844003375),(1624,932341341542989959),(1625,73148498539327906527953046),(1626,1121528812259319953),(1627,788225053955334286),(1628,127558851551271),(1629,824254950418817166),(1630,70126220951324129169359015),(1631,11142761241211866308646),(1632,100953940049995807045902416),(1633,8265136755452319170704),(1634,200662080110598),(1635,981897978934050843),(1636,1089998115766198441),(1637,1121528813870317752),(1638,1094492919233421465),(1639,13651108582384393183287),(1640,222657211752454),(1641,98967926169768),(1642,108203104088588605979025455),(1643,1062978719843696715),(1644,13355960682703672369199),(1645,1040450275608486038),(1646,1286160),(1647,8523373161384681005198),(1648,1035937327380496551),(1649,9150566911255912357917),(1650,76473708761179823500034248),(1651,13208620921142909927527),(1652,914327493124669579),(1654,1094492919300546707),(1655,100949475365906288218857486),(1656,76171182131349388753494155),(1657,1089987120582672534),(1658,1134973633061150807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399753,get4 s2399753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285e16483a119c9 0x1fec42e877b1089 0x115c22985230c1a 0x15643f887890ee6) (w 0x1104166859d111e 0x183613a8103088a 0x5ec3068631111d 0x16042208cf3059a)) (q (w 0x2c081874d088a 0x30c4181c70f0606 0x486090800a8c1b 0x4843f5844b0c19) (w 0x5e38780170606 0x93412d82590cb5 0x5e00b87ec8243 0x1fc43f9850b14ad))) (q (q (w 0x14cc54884a28607 0xe1452b8611078a 0x219c285876d094a 0x18e43f9885d0a52) (w 0x18363fd85e50fe2 0x16041e286390605 0x116c3f587ad01fa 0x1fec2f2860d0896)) (q (w 0x33c49c43038fee 0x9d418180168c1b 0x1c3e3c7893a8607 0xc0e00b86330605) (w 0xc0a3a6cb810fd1 0x1f1200bc0170c6e 0x12d43e043038212 0xe1439048458ff6)))) (q (q (q (w 0x18ea3b7c8670ede 0x1fb231dc017119e 0x296449cc7eb19ea 0x295c577830294af) (w 0x18ec13a80091272 0x4e43e443038a2a 0xc0c00584f10a52 0x3340054939802e)) (q (w 0xc0c49c83e70b02 0xc0e31d8639002e 0x5c0a187c30fd9 0x42439087c487cf) (w 0x14a4433838507ce 0x2a1f3c0170286 0xf9e00b83e70276 0x204c2048c0302dd))) (q (q (w 0x4ec1f9818f109a 0x24ec02b804f00aa 0x2c2c08a370f8a 0x1fac22284f10212) (w 0x9d400b83e70896 0x1026401879887cf 0x3342c081390909 0xf9e00b83e7018a)) (q (w 0x13e02b804f12b9 0x1fcc3f88cd90fed 0xc0c31983e6890b 0x2c09d87d48607) (w 0x160661587cc87cf 0x112c294862f07cd 0x21d426f43e78fd6 0x31406685e10bc6))))) (q (q (q (q (w 0x1fac28983e70196 0x16021f3c303002e 0x1c64191813b0466 0x1f5c289812b0212) (w 0x4ac08487af095a 0xc0c3f683e7002e 0x160609d876e89bf 0x18ee0bc8ccd108d)) (q (w 0x4243f684ab0f5d 0x204c5b885810c76 0x4ac005805514ee 0x137c31783e7002e) (w 0x311a26fc2750606 0x33454785818c12 0x5c1f384df0196 0xc0c31b85130606))) (q (q (w 0x30d200bc3030c6a 0x1fe2181c7e90a16 0xf4c19643e7802e 0x137e19386b4865b) (w 0x2f9a304c19718e5 0x127c44a463b800e 0x145c2984719938a 0x1ebe0038b1c8edf)) (q (w 0x17f23e1c14117fd 0x230c28345fd848a 0x200e06e81548fab 0xe7c05483dd11a1) (w 0xdfc2b981da9027 0x21d63278622908f 0x2a2a468c1031651 0x2e2c13e4939811a)))) (q (q (q (w 0x149c13e49c5912a 0x149e21f84410bbe 0x189a52bcbbb1655 0x1ee64d981b70f72) (w 0x332252cc6310a2d 0x31419e4a8b9292 0xca446240c58012 0x10f42c588c4867b)) (q (w 0x269c231833d1182 0x23041a98994867b 0x2c7616e88c295df 0x352024c04900cd) (w 0x1b451e40018002 0x40454c40d586fe 0x2ca6002833e9533 0x16fc18881bb0065))) (q (q (w 0x189c45085e08377 0x21d2450c5f907ba 0x291a5b8ca13060a 0x6c45ed4b8b8a8a) (w 0x2f6e62a85450a5a 0x266a5f3c17b1685 0x300e23289cd07ba 0x1514301829d0c55)) (q (w 0x196a615c955128a 0x24c0ae4c318ee2 0x1972643c10718e7 0x1fa43fd87f90cc2) (w 0x18bc25287ed0fe6 0x327621f83c50c6a 0x1fcc3fd89370fe9 0x2fac1eb87d70f82)))))) (q (q (q (q (q (w 0x32744aa86230a4e 0x17540a1800505e6 0x2e8c21f844107d6 0x12940b1816902ae) (w 0x149e09586350c5e 0x2a49bc6710fb1 0x11040ae83eb0042 0x3276293894b087e)) (q (w 0x28c2664c3530671 0x1fcc3f487fb0cc2 0xd43fc87ed0f82 0x28c631a862f094a) (w 0x1a5402d805d029d 0x13ac562870b038a 0x1fec09882b90636 0x1fb43e087f30fd2))) (q (q (w 0x18d4664862f094a 0x17601a8c9d0a4e 0x1fcc3fd88970fe9 0xbcc4aa87ed0f82) (w 0x10fc22087d70baa 0x129402e815b0116 0x18bc5d180050c6a 0x1760b18c9d1462)) (q (w 0x11020a7cbeb1625 0x272a010c021003a 0x1fa43fd85790cc6 0x1fd43e087ed0fe6) (w 0x2b943f74527806a 0x17563f687f90f5a 0x2254220802105e5 0x19743f940218212)))) (q (q (q (w 0x153c44f83c50fda 0x129435c85d513b2 0x57c3f48bc50c6a 0x1756317805d085a) (w 0x5842ea89911085 0x1756317805d085a 0x23fc3808a1116cd 0x13ea32ec0350636)) (q (w 0x19743888035178a 0x20fc41684a517da 0x17540b088211012 0x18bc02e842d0c6a) (w 0x202601a888c8bab 0x1fbc3cb865d0ef9 0x5843f687f3006a 0x18d42528bc50fd2))) (q (q (w 0x17431785d5085a 0x10b63f7850100bb 0xd409882b91589 0x1e1a32ec31b0bab) (w 0x17401a823b088a 0x317202ec62f085a 0xa8c275423b80ee 0xa8e49987010636)) (q (w 0x3372216c15f0f59 0x1aac0ff477d8722 0x1de2355c035030a 0x154452e435986b2) (w 0x1e1e5d487948ef3 0x30ea3b5c0c70ed5 0x198c3fa47978532 0x1e0601a87809043))))) (q (q (q (q (w 0x1fd2294c0350a51 0x1e343ec482d9216 0x1102421c035126e 0x84084814316f6) (w 0x137616284dc8043 0x13e2446c66b0fe9 0x24143fd44f9806a 0xc6c03b8370912f)) (q (w 0xd43f487f30f2a 0xc6c1c9823a920b 0x1acc3f987f50f2a 0x20843fd423b806a) (w 0x1014205889e9043 0x1f9c36f87de9217 0x156e01a855a8fcf 0x16da1cac39502b9))) (q (q (w 0x1d1c24649338aa2 0x9e23a3c0350636 0x242c5dc49cb93a2 0x1d8a485c05d113e) (w 0x109a4bbcae312ee 0xd427e4427806a 0x224601a889089fb 0x123a248c0350921)) (q (w 0xd4246448f806a 0x13ee01a84fa891b 0x10ba27bc03509ed 0xd4218442f806a) (w 0x10ae01a842a8863 0x10a2249c0350925 0xd41b64429806a 0xdbe01a836e86db)))) (q (q (q (w 0xd9a1b4c03506d1 0xd41b84367806a 0x138601a84e086e3 0x214a3c6c0350f19) (w 0xd442e4853806a 0x22f601a88bc90bb 0x1e2234cc0350d31 0xd43a84789806a)) (q (w 0x197e01a865e8ea3 0xb6a399c0350e65 0xd400742db806a 0x1e1601a8784801f) (w 0x279a2e3c0350b8d 0xd430c49d1806a 0x26e601a89b88c33 0xb62362c0350d89))) (q (q (w 0xd443342d9806a 0x26fe01a89be90cf 0x273a4f3c0351599 0xd443749cf806a) (w 0x284601a8c5c90df 0x319a3acc0350eb1 0xd462d4a31806a 0x2b1601a8c5894bb)) (q (w 0x31e2566c03518bd 0xd42ae4ae5806a 0x267601a899c8abb 0x323a2d5c0350b55) (w 0xd46524b13806a 0x2d0601a8b4096f7 0x1b1a3bfc0350efd 0xd424046c7806a))))))) (q (q (q (q (q (q (w 0x160e01a85828903 0x20a2441c0351105 0xd43d34829806a 0x216601a88588f4f) (w 0x5a3a9c0350ea5 0xd44474017806a 0x139601a84e4911f 0x185213ac03504e9)) (q (w 0xd43934615806a 0xd601a83e68e4f 0x307c2a28591150d 0x4ac24943e7914e) (w 0x2fb63848808950f 0xe240388075078d 0xb4c18d871d06e2 0x22bc1aa89ee8713))) (q (q (w 0x242a1e3c3ab0b7a 0x82c3eb490b919a 0x10ba61dc06d00ee 0x3b43948c598dfa) (w 0x1eb43ec87f10a3e 0x137c53a4c5b8e9a 0x12262ec4650756 0xd8405581ed02a2)) (q (w 0x1cd421540498b7a 0x54407687ac82a3 0x109a0a8c7eb0fb2 0x272c2f04735921e) (w 0x1bec15281c2921f 0xf14213890102a2 0x5e412b82930bc2 0x16dc0f781b90aee)))) (q (q (q (w 0x111413f8621171e 0x45c23287eb08f2 0x175625785d482a3 0x83c0b181c50f82) (w 0x148c03687d702f6 0x1bac436837117ee 0x272e076842f0df6 0x241403b8c570ddd)) (q (w 0x1e54108821f0fae 0x9140bc83bb1482 0x15444e587d9121e 0xc6c0a886250a66) (w 0x1fac22287e90e9a 0x1eb408b87ed08ca 0x1fc428987f308f2 0xe040138c4282a3))) (q (q (w 0x243c124800b180e 0x272e0e68884920b 0x32c437f87d70d5e 0xb3417a8027085e) (w 0x92c0bb822a980f 0x254a04ac007012a 0x87c3eb81cd030a 0x254005824702f2)) (q (w 0x25603687d90466 0x1bfc3578a3d1351 0x2542f083c50856 0x301c1c0806d014e) (w 0x188448287d901da 0x2a4410889670aa2 0x54453a83c713da 0x11d422285130fe2))))) (q (q (q (q (w 0x1eb408b84650fd6 0x8aa04ac7f308f2 0x5461bf80a71392 0x23541348cb9085d) (w 0x157c39e87370d7e 0x1fa45c5831b0a12 0xa4c3ec80ed02a2 0x6e42bb859302f2)) (q (w 0x26d45c78a9104fe 0x1fcc04a8545183e 0x18d423c84450f5a 0x18dc3f684650fd6) (w 0x18bc3fd86b5022e 0xc6c03b8968812b 0x1e5453a85770fd2 0x8a454885b70fae))) (q (q (w 0x1fcc0bc81170446 0x8a65ba82110fda 0x91e08b89270d69 0x8a429681b102f1) (w 0x18d42e9824716ea 0x17ec31784650c6e 0xdc204ac0950c36 0x2eba114c2d3176e)) (q (w 0x11bc2834095812a 0x30406d4247812a 0x1fca125c4170bc2 0xd9a482c6eb0e3a) (w 0x148c39486ed062a 0x39c227827d02f6 0x10c421380e301d6 0xf142ef89050df6)))) (q (q (q (w 0x296c31a85130496 0x17e4311853307ee 0x1eb40b187f105a6 0x1bea073c46f02ce) (w 0xf1431a8431120a 0xa74076825f082e 0x59c3d680e70fb2 0xb4c1c28627093a)) (q (w 0x1fac3f489e30fe2 0x269c60185f9048e 0x1fdc04a846f058e 0x25431b87ec812b) (w 0x17e41af40958fee 0x1702073c6230b6e 0xae464d424785ca 0x92e3fd87f30f82))) (q (q (w 0x197418988af0fd1 0x145ae42e58baa 0x2c321afcbc3115e 0x21b41b8852300da) (w 0xc6c27587070dd6 0x7140e687d70e9a 0x1fcc3e0813105ca 0xd7c3f487f10ff6)) (q (w 0x18d407389d90a66 0x25425287f7099e 0x18d435c42e58fda 0x2543fb82e50a9e) (w 0x6ea172c0950a02 0x5b40b5854f05ba 0x10ea0ddc465099e 0x228216ec22f12e2)))))) (q (q (q (q (q (w 0x2a6447245d58a26 0x17522efc36306fe 0x138c54c81090c6a 0x15142ef8a611382) (w 0x21e40dd8ba301ce 0x1fdc172846500ba 0x39e04a8503012a 0x2d940dc81ef02f1)) (q (w 0x18ac2fd83b718de 0x233423a854f0c46 0x25604a87f701ce 0x68a073c7f70c5e) (w 0x233428341bb803e 0x175645c89e685cb 0x177e1048c830415 0x205c4058bf70fb9))) (q (q (w 0x2ebc1ac84e28cbb 0x332c1308c3e89c7 0x116436e480b92aa 0x98414e445588aa) (w 0xc6c0e68a1088b3 0x145c2b388a69143 0x22e614e8c2b0372 0x281a482c3b11689)) (q (w 0x10fc4b884051392 0x1eec31349278212 0x90c62349538526 0x24a6081892892cf) (w 0x18ac313854f14f9 0x281e21b862a92d3 0x32a2508cb470aa5 0x1eec60f4a7d8372)))) (q (q (q (w 0xfa43784a998526 0x2c262c88b08961b 0x1a225a2c5ff12a9 0x26da5a3c9b503de) (w 0x229a5aec0070f1e 0x22c5794b8f8b1a 0x2fde4708750976f 0x1e124fac00913e9)) (q (w 0x5a43d14c03839a 0xb2c20686248f47 0x15342968a450366 0x30ae0b387ac980f) (w 0x1f02621c1650f59 0x1ddc1914c4782c2 0x315e55e87ec8eef 0x317e37387030925))) (q (q (w 0x124a581cb030705 0x319e2e88a099412 0x3022637c5e50ff5 0x31e625587ef095e) (w 0x236e27788db1455 0x1fea641c1990a61 0xeac5a34c8f98f2 0x329605883c2993b)) (q (w 0x124a2adc3cf0ab5 0x142c4f54cd9879e 0x151457e895499d7 0x1fb41e7873499eb) (w 0xfc410784a302f6 0x8ac004808b0096 0x15440f680ab00ce 0x1242de83610a66))))) (q (q (q (q (w 0x111404a85c30b6e 0xec423287eb08de 0x2f1441088970d6a 0x19e66285868093) (w 0x1c0c63c89e71811 0x25fc3f48a2b0dee 0x1fb42a283cf0fe2 0x111404a863915fa)) (q (w 0x11943f5846f08ea 0x1fec5e28821112e 0x1a24563852c8157 0x31044e48545193a) (w 0x1194189831b0fd2 0x26945a9497f82d2 0x2a4419580930c42 0xec4580822f0702))) (q (q (w 0x26945c5874c934b 0x2af416680ed0fb2 0x1eb435a8445084e 0x170c055851708f2) (w 0x25423287eb079e 0x26965e288971042 0x1bdc381897f0919 0x1ad41d88c79134a)) (q (w 0x2ac28b87fb0fe6 0x11943f583cf0b86 0x2f1444b8821012a 0x26965a683f092ff) (w 0x65c3ec80ed1299 0x4fc4b6800b02f6 0xae4251812b0282 0x87c6118c5a929b)))) (q (q (q (w 0x16f429986210aa2 0x25341aa832f1522 0x1b450e87d7134a 0x1fac23784450b86) (w 0x5a423c87ad08ca 0x1fb446681630f82 0x1ad41d8847512fe 0x2ac3f987f10a16)) (q (w 0x225c41080950ff6 0x282c114432f978a 0x2fea114c31306aa 0x1dcc449851f0422) (w 0x121439e87370d5e 0x1fcc3f8850b0b86 0x225c41080950156 0x30a43ec494d978a))) (q (q (w 0x1a3a4d2c0e301da 0xbfc4c4872d0352 0x15840e4851f0a4a 0x244c37d886d130a) (w 0x5e412789a5085e 0x182c2ce88990446 0x15dc2c9894d0fae 0x1fcc28582290092)) (q (w 0x58c3f487f1012a 0x11e43d683b10156 0x208422286b50fd6 0x11d44bf87ed119a) (w 0x225c232874d065e 0x233c5644913978a 0x316c01d8bcb182e 0x244c29986210aa2)))))))) (q (q (q (q (q (q (q (w 0x15dc2c9894d0fae 0x142c19782290092 0x170c3f8874d05de 0x1fac2378445012a) (w 0x2ac3f9847908ca 0x1fb4466816302d2 0x1ad41d8847512fe 0x1fa45e28821112e)) (q (w 0x2ac28b84651716 0x225c41080950b86 0x6c40a84049978a 0x151464e86890a5a) (w 0x1fb4024832718ba 0xec4055851712fe 0x208404a85c30d6a 0x269a024cbc5112e))) (q (q (w 0x2542e180491492 0x2ae5e288971042 0x1eb40768a370fb1 0x1c013802502ce) (w 0x12941668b5f1586 0x22bc46683130fda 0x2542e189a71496 0x153c5e283ab0092)) (q (w 0x208444b87eb0156 0x1fec3b187c082a3 0x24c00580d10466 0x5441c0815902b6) (w 0x104c4f6897109a6 0x1c2c34383530596 0xeac4578313091a 0xf3c25285c31496)))) (q (q (q (w 0x153c46687ed012a 0x269c44b87eb0156 0x2ae0248821178a 0x30aa0a8c3530675) (w 0x1f02114cbc501da 0x1c0c247832f8262 0x1f6411484310dee 0x5e40eb820112a6)) (q (w 0xd644998b3b03ca 0x141c52584a511da 0x1fb41e785c30092 0x2f1444b8821012a) (w 0x1f6453687ac83af 0x5344c584310222 0x1c1434a868711aa 0x279c15c89030e16))) (q (q (w 0x1243fd87c10262 0x225c4108095079e 0x1044088c7ed178a 0x12940a881d70596) (w 0x170c52587f105a6 0x141c5d180ab0fd2 0x208404a87eb0092 0x2ce20a6cbc5112e)) (q (w 0x1bdc4ad81110bc6 0x1fb41e782290862 0x2f1444b8821012a 0x2cec0ea89e082a3) (w 0x23b41ac835304b6 0x104430e82cb0c0e 0x5443ec8a490222 0xb4c2528ba3029a))))) (q (q (q (q (w 0x170c2838a4b0fe2 0x20840248bc5012a 0x1fac05587e9112e 0x44452688cc8223) (w 0x2f1404a85c30a0e 0x44644b88210092 0x141c0888a4d099d 0x1245e280950b86)) (q (w 0x1fca088c8971042 0x23343f683cf19d6 0x1fac35c85330a9e 0x1fc425280ab0fd2) (w 0x2542e185071496 0x225c4108049178a 0x140c5e241118222 0x2f2c045800a829b))) (q (q (w 0x564119877701a2 0x178c61f84150b9e 0x18ac31180a50526 0x38c11487d90ef2) (w 0x1ba44ad88d50862 0xbbc16984ef0dce 0x225c04a85c30fe2 0xe1405587e90fd6)) (q (w 0x1b44108117076e 0x1f5a052cbc50092 0x84410f815183fa 0x6cc0bc858d0b72) (w 0xdbc166852f02f6 0x1d7c3ad86af0dd6 0x18ac4a885090b96 0x2944aa85e30c06)))) (q (q (q (w 0x1fa40248897012a 0x45c1db83850156 0x1b45e288210222 0x2941e789ac814b) (w 0x2f1444b8821012a 0x30420b40a58fd6 0x33cc51b827d0c3a 0x140c11487d904f6)) (q (w 0x12444b80950b86 0x38c5e28821022e 0x18e43f683cf0862 0x23543b9852302f6) (w 0x1fc416984ef0dd2 0x1b405285330a8a 0x1fa43f58897012a 0x208408883850156))) (q (q (w 0x256421840a5978a 0x1ba438188d5091e 0x256c13341d78dce 0x10c437f86f70d7e) (w 0x208404a8229047a 0x8a60248bc5112e 0xb0c12dcbe302f1 0x1de466586270c06)) (q (w 0xdbc64781d684cf 0xa4c12d87d7143a 0x8a43ec877904ce 0xe1405587e90b86) (w 0x29408883bd022e 0x18e43f683cf0092 0x225c41080950fd6 0x287446c41d7978a)))))) (q (q (q (q (q (w 0x16e43eb875f0422 0x5ec0d9825b0b96 0x178c30185090ace 0x25544a88ccb0a5e) (w 0xb3416987f10a8a 0x18e43f683cf03ae 0x12444b8095014a 0xef405587e90fd6)) (q (w 0x20840888117076e 0x2b643f840a5978a 0x20840ebc2cd05a6 0x2ac3f487eb112e) (w 0x55c36084a28453 0xf3c11987ed04fa 0x178c20385cb0b9a 0x1f640bd814d0c46))) (q (q (w 0x147c65785250a66 0x45c3f580490a16 0x1b9c4ad898f0fe6 0x8a41b786e90ee6) (w 0x2542e180a50a2e 0xef450e87e9112e 0xe140558bc51042 0x2dcc0bc414d8222)) (q (w 0x5ec3ec827d018a 0x17342928233047a 0x1b9c374895b0ee6 0x1fcc28582290762) (w 0x101c30185e31492 0x2e9c08b80490c46 0x28043f8814d0fae 0x2542e180a50a2e)))) (q (q (q (w 0x2ac5e28111076e 0x2bca062c821112e 0x1b40bc821f165a 0x1fa45d380c506de) (w 0x5343eb8229070a 0x29428b8a010fe2 0x2ac1db80950b86 0x225c02486230c06)) (q (w 0x2f144108111022e 0xf3c4f28b66818b 0x188c2f180c50fda 0xe143f487eb0092) (w 0x28043f8850b0452 0x4441db85c30a2e 0x25405287f30156 0x3165e288971042))) (q (q (w 0x1f640cb827111ed 0x1b4106817b1686 0x1bb45b3836f0fda 0x147c39587290d7e) (w 0x1f5c06285330b6a 0xe143f4827f029a 0x28043f8850b0452 0x4441db85c30a2e)) (q (w 0x25405287f30156 0x3165e288971042 0x74409f8c210fb1 0x1f5c0bc84a3047a) (w 0x173450e8c3b0626 0x256c3f6836f06ce 0x1ca439183cf0dda 0x1044301851f10e6))))) (q (q (q (q (w 0x14cc2a885b50bc6 0x31431589690c4e 0x8a450087f10a16 0x2ac3f487eb0092) (w 0x45c1db83b1070a 0x145c08883bd0f2a 0x225c41080950b86 0x29605287f3178a)) (q (w 0x45c1ed8c4f0129 0x208444b80a5178a 0x256c33f84928157 0x142c3738703131e) (w 0x156405540c58636 0x2542e18a4d1336 0x2945e288210756 0x53a055c049112e))) (q (q (w 0x8340b1814316a2 0x287461d87d703aa 0x1fa41de879500da 0xf6c31185b507be) (w 0xeac08b899b080e 0x29404a85c3149a 0x2f1441088970092 0x832088c0ab0fe6)) (q (w 0x2e5c5bc81d5029e 0xdb40e28cd68287 0x1aec46386eb03fe 0x50c3eb81851686) (w 0xe140b180210fb2 0x9fc1ef87f10fd2 0xf6c31185b512d2 0x45c4cd84070ee2)))) (q (q (q (w 0x29341d585150762 0x12405280950b86 0x1fcc5e28821112e 0x22e2055c1110156) (w 0x180c21f811d0212 0x2ac4aa880b1996 0x12405280950b86 0x2f144108117112e)) (q (w 0x44659787d68157 0x4043ec836b0016 0x14cc3f888cd124e 0xb7416688791492) (w 0x170c5268a4b1216 0x10fc0718821012a 0x1044313827f080a 0x2945e280ab0a0e))) (q (q (w 0x251a0a1c049112e 0x5360538177012e 0x5340a7c1670539 0x5dc04b822a829b) (w 0x8a605386270c0e 0xdfc11489270299 0x50c27182cb14c2 0x292c48584d3119a)) (q (w 0x2ac2838a490aa2 0x2542e180a5149a 0x208444b8049178a 0x37a04ac64f0093) (w 0x268407b81290186 0x30c21f40a582de 0x4e40bc810100ca 0x55c03281788157))))))) (q (q (q (q (q (q (w 0x37431983f3087e 0x124052815f0156 0x21e4165803718c2 0x189c4b7854f0aa2) (w 0x124484869f0c56 0xeac62989a6814b 0x37e024890d0157 0x16443118c6102f1)) (q (w 0x1245f0854f0287 0x8a604b896c829b 0x18c40d18267965e 0x21e44a381790526) (w 0x6e40a682cb1526 0x2944b780490156 0x1c0c5cc42dd81be 0x268435383c50f82))) (q (q (w 0x249c14e8851147a 0xd4c3f6837f00da 0x196c3eb86310c66 0x5dc5e38b09043e) (w 0x2a4c13f821105ba 0xb2c2c785b70c3a 0x12405581b9029a 0x18bc06f80a512de)) (q (w 0x153c64940a58092 0x25bc05285bf0b7a 0x1fba052c04901be 0x2a462840ab911a) (w 0x2a42838b1d0156 0x29602480a50156 0xa745a4817717a5 0x127428b87b905bb)))) (q (q (q (w 0x189c08e89b307ba 0x29ec66d80ab0bfe 0x124318882d0092 0xd4e31880488677) (w 0x36a1acc6550091 0x10fc20b811b017a 0x1fdc39787d88237 0x32cc1b5c7f10fe6)) (q (w 0xddc10587d70872 0xef61b587d68763 0x9fc14e80fb0df2 0xec4220810902f2) (w 0x79c1ac811b07be 0x16445e38b0903d6 0x1674163825d02f2 0x189c13f849d0c16))) (q (q (w 0x2d141a9862f0bfe 0x124052833b01be 0x68c5e783bc81f7 0x5e443c82930016) (w 0x196c2c885b10b5e 0x182c2ce83df080a 0x189c13f849d0c46 0x2d141a9862f0bfe)) (q (w 0x46e024833b01be 0x1f6428589791629 0x14cc3f887f30fee 0x38c313827f0c46) (w 0x10fc21d82cd0212 0xd4c31780fb0236 0xcec06f85ff168a 0x5e2052c049014a))))) (q (q (q (q (w 0x12432d8b0912ce 0x2c2411540df8156 0x136406f812081f7 0x18842a8827902de) (w 0x290c4b785b70c36 0x18bc084846d08be 0x37e23280ab0092 0x25c590843702b9)) (q (w 0x5ba090c2e91602 0x37c090822b178e 0x16f42db861b0aa2 0x290c4b7858f1526) (w 0x11a4236845f0092 0x18c405284650156 0x18bc3b740df8092 0x260432d4121840a))) (q (q (w 0x8ac31781771612 0x16dc2a4812105d3 0x337c19e858f0b7a 0x339446182cb05ce) (w 0x20b41d5845d08c6 0x12405280df121a 0x267c3188460814b 0x13041d588c31436)) (q (w 0x124486882d134e 0x243402489a70ca2 0x17fc31140df905a 0xcf62da896f0677) (w 0x7941accc4b03b5 0xcf619e80488763 0x6e431685ff0dc5 0x8b4118820317aa)))) (q (q (q (w 0x7941d8833d0156 0xcf606f83630092 0x5e21d8c6e30155 0x189c12e849d03ce) (w 0x17fc26685970cb6 0x124055839f0762 0xa643d0441186c6 0x8f438887d909ee)) (q (w 0xf3c4f3893f0e02 0x1f043fb850b0262 0x31143f787f30fe2 0x129402481c50c5e) (w 0x140478c128827 0x104a047c1d903b6 0x1fac1d38385141a 0x25bc5a287ed014a))) (q (q (w 0x37c20880490756 0x16440f3865a8827 0x2d14209808f099f 0x124208896f0bfe) (w 0x22ba208c0df014a 0x312c2c7854f067e 0x104e34485bd0b7e 0x228a269c62301bd)) (q (w 0x12431e87eb079e 0x544fb44e3911a 0x1bf429289890862 0x1d6c3ae832110da) (w 0x20c428585cb0d8a 0xc86407881b1072 0x21cc3ad859f18d9 0x1fcc3f8850b0b96)))))) (q (q (q (q (q (w 0x134c2f184e30642 0xbdc05a85f70fee 0x218c4578b5f0016 0x312c4dd833f059a) (w 0x134425281c50c16 0x104420980ab0a0e 0x12405280df067a 0x134e5ad89ba8643)) (q (w 0x2ac28384d10642 0x12419e84110826 0x12431880df014a 0x5ec10487d68643) (w 0x21b41558521039a 0x2e6438587070d0e 0x1f041e7850b0262 0x2f1c19ec7ef0fee))) (q (q (w 0x18bc313825d02f2 0xc842dc85330aa2 0x1fc43f680a50fd6 0xb2c2ff8b31168a) (w 0x37c1d380490742 0x1dc415783ab0fe6 0xe9c1d082cb0bfe 0x13da208c04901be)) (q (w 0x1eb4380844d0e22 0x1f0414c83cf13ce 0x1f5c1b587ef0fee 0x196c2528a0d11ce) (w 0x189c13f87710c5e 0xc843058b310822 0x2943f583850b3a 0xb2c5a285ff0fda)))) (q (q (q (w 0x37c1d583a70742 0xe9e02486310092 0x16fc2c7854f13e1 0x104664c85bd0d12) (w 0x124584825d02f1 0x196c318835e8827 0x153c2a285b10c3a 0x50c2db435f8822)) (q (w 0x124052841306be 0x50e06f83a7175a 0x269c461865117c1 0x50e02480df0286) (w 0x333a271c5b10c55 0x1fdc3ec850b132e 0x87c3eb82c3039a 0x1fc4313860102f2))) (q (q (w 0x18c43f587ed0fe6 0x16dc45785510626 0x1a7c2718be1136a 0x1241d384110286) (w 0x26ea0a1c0df014a 0x141c2688623060a 0x193c02486310156 0x50c05585071186)) (q (w 0x1fda1d3c0df0092 0xb7431344e38c5e 0x17fc0558631093a 0x58c05542dd8092) (w 0x1b44b544f78286 0x14963eb884902ba 0x36c47380ff017e 0x1fd4190811f1692))))) (q (q (q (q (w 0xafc0f582af0fe6 0x17fc313835304ba 0xe9c1b183b101be 0x47e27b80490286) (w 0xc8667981990a49 0xb76055816705b9 0x215c2bb87490b51 0xabc0bd81fd0cb6)) (q (w 0x33cc03687d71092 0x3240ae87930642 0x29402483f5019a 0x1b444485a88643) (w 0x5740bd87d71092 0x2fc2bb827d11f2 0x36c32d80bd0182 0xa641908417023e))) (q (q (w 0xd4c3f982dd0526 0x1fd426683850c5e 0x188c299862709ee 0x37c02485ff14f6) (w 0x2ac1d383630762 0x13dc3e081310286 0x2e9c1de40bd8fda 0x18cc05e40bf84fe)) (q (w 0x11d405540bd8092 0x18cc02440df905a 0x24345d68412823f 0x37c08f8a268287) (w 0x16f206fc0bd0092 0x163c1b0816b1622 0xb7646182cb08fe 0x4c40e682330559)))) (q (q (q (w 0x1a1c3e087d701a2 0x58c0ac809702b6 0x103c3fb8abf0dfe 0x111400482dd0806) (w 0xb3408f87ed017a 0xeac06f837f045e 0x1fcc05287eb121a 0x23c402486310c5e)) (q (w 0x24341d5887f06fe 0x22bc48282ca845f 0x191216ec3ab08de 0x307c4a3862f040a) (w 0x2d1c2c782cb081a 0x10442a28631136a 0x8bc08f88af06fe 0x12405280bd01be))) (q (q (w 0x1514650852a8643 0xef63178048874f 0x31545a181f51159 0x1464305859d0526) (w 0x7c432d44f784fe 0x1afc27b81790b22 0x14b455f817b0dfe 0xef428b87f7180e)) (q (w 0x151460f83a7059a 0x1fb405287eb088a 0xe84318884b023e 0x2f44b7840d0092) (w 0x16e4299833c874f 0x196c5e382af03d6 0x37c0248591099e 0x47c3f680a50fd6))))))))) (q (q (q (q (q (q (q (q (w 0x1fc43f980bd081a 0xaec047833c89ef 0x16d40bc865b055e 0x189429985510b5e) (w 0x1fc43f987eb0092 0x5e40dc8c00867b 0x68a292c04904ba 0x82c0bc801f0526)) (q (w 0x159e0248b9517e2 0x159c3eb8c4d06d5 0x149432d85b3011e 0x13dc19e827f0c42) (w 0x47c3f6860b0b3a 0x25bc20686311096 0x37c16e8321074e 0x8bc02480a5017a))) (q (q (w 0xec2117c0490c5e 0x2ecc55f42dd86c6 0x1fcc31787f71126 0x27243eb88490c62) (w 0xdec1bf82cd00da 0x111405287eb0fda 0x11bc02482dd023e 0x8bc055882d017a)) (q (w 0x1592117c22f0fea 0x142c3ad8985039a 0x1f0409882aa85bb 0x159439e81630d0e) (w 0x178c32d82af039a 0xf3c28582dd0b96 0x1ad41aa862f0fee 0x1fac18980490156)))) (q (q (q (w 0x271c08f87ed014a 0xb7606f80bd045e 0x186c2a880fb0cb5 0xe842c784110b6e) (w 0x47c05e80a50092 0x251c317833c81f7 0x27b435a87ed0092 0x1034052811f067e)) (q (w 0x37c4e380fb0596 0x154460080bd045e 0x55415d82bd02f2 0x294027804d0092) (w 0x103c08f833f000a 0x271c0fa80fb0596 0x5bc05e822f01be 0xb7407d847b0d6a))) (q (q (w 0x2f411789c70fe2 0x3ee2ac81f501be 0x20b450b83ab13dd 0x156407d82dd921a) (w 0x47c06f80a50092 0x9463e40fb845e 0x2c041668b611202 0x18bc3fb83cf088a)) (q (w 0x1240558adb0643 0x1fb405287eb0626 0x1f5c05e822f023e 0xcf61a987f301f6) (w 0x1fac18983210091 0x8bc08f87ed014a 0x1fcc07d87d7017a 0x294c0bc432186a6))))) (q (q (q (q (w 0x2c645db8af906f7 0xcfc00280590dea 0xcf419083a106ea 0x1f5c117811f0092) (w 0xb741a987f301f6 0x37c052804906a6 0x2e7207dc22f023e 0x10342078c1f0286)) (q (w 0xcfc165847b00ae 0x2d1c4e3858f00d6 0x2ac1d38631136a 0x37c05e8049121a) (w 0x1ae07d822f023e 0x240416ec1311811 0x138c3f58321879e 0x14c1d58381059a))) (q (q (w 0xd4c19f882d0fda 0x29402482c908de 0xc4c08f80bd088a 0x16f2029c06b045e) (w 0x16dc2a4804905d2 0x81429842e9905a 0xb7448082cd1606 0x1fac28b87f7079e)) (q (w 0xcac2de82e90c5e 0xf444e3835306aa 0x20b43f6847f0756 0x2f422280a50092) (w 0x8bc189811f01be 0xcf6029806b01f6 0x8c447384c9033d 0x18bc28b817703b6)))) (q (q (q (w 0x326c445419f8c62 0x22ec64d82a91032 0x1acc11981fd0d4e 0x5640ad87d701a2) (w 0xaf40f580e111ce 0xabc0cf817903ce 0x15340bd800b0cb6 0x14ac298861b1776)) (q (w 0x11e403683791696 0x18bc1f686310a2e 0xd54052811f00a6 0x2f435a89050656) (w 0xcf407d806b045e 0xc843f640e18092 0x1fdc070887d059a 0xc4c08f80bd088a))) (q (q (w 0x1fac3178053045e 0x271c03580a50092 0x14e05e80df045e 0xeb4055406b82d2) (w 0xe02052c053075e 0x29e2de8a1b014e 0x230a035c06b0155 0x9fc1b540a7814e)) (q (w 0x182c4da86270526 0x1f5c053890d02f2 0x16dc0de8227044a 0x14c328864f0b7a) (w 0x294024862f0c62 0x196a053c06b0b3a 0x5e463086270286 0x32d402485bd044e)))))) (q (q (q (q (q (w 0x2940538507121a 0x105a05ec06b00a6 0x189c1af825f0236 0x19340bc82cb0c46) (w 0x2f42c8858f0ca6 0x141c4868cb5029a 0x1243198053014e 0x1212053c06b014a)) (q (w 0x1f5c5298a35130a 0x2afc11285b10df6 0x290c16687eb0822 0x16442c781791376) (w 0x18c428b80a50aee 0x18cc3f680a7088a 0x32d4024862f0fee 0x2f60358053121a))) (q (q (w 0x290c5b08b2914e9 0xb3443e40df9376 0x1dcc51e851f00da 0x38639e87370d5e) (w 0xc4c1b080a106fd 0x37c16480e10aca 0x142c0e682591196 0x1fc40bc87d70cb6)) (q (w 0x894299861b0c42 0x16dc4da8211044e 0x1fdc65a80bd0b7a 0x18c4029890d0fe6) (w 0x294024862f0c66 0x14c0b480a700d6 0x2844e38ab68143 0x18cc03580a7144e)))) (q (q (q (w 0x14e0248053014a 0x1fa2035c70909d5 0x288c37d40a180a6 0xb4c4fc8a2b0aee) (w 0xe343cd40a58a16 0x124c1fc84f50da6 0x93c64482a509d6 0x89410f86a102f2)) (q (w 0x7342c387d70e82 0x256c5b38c350392 0x1c8c3768709131e 0x12431e851f0e52) (w 0x2ac2ce890d0c16 0x29e28580a10636 0x2f61ea823f18cd 0x19e0e781c900cd))) (q (q (w 0x3861558c9f09d5 0x1cf439d86870e12 0x18f405e8067186a 0x10042e540fb8636) (w 0xf2c39b86c9127a 0x19b403388e9186a 0xb5407d81350266 0x12431e80a7059e)) (q (w 0x142c05080ab0b3a 0x29fc200899880cf 0x157c39b893d090e 0x4d40e780e081f7) (w 0x2f609980bc81c3 0xf2c24980fb0919 0x2f400187690dba 0x147c00c82cf01c2))))) (q (q (q (q (w 0x1a1c3b987090a42 0x157c39e87370e76 0x14cc30d855100ce 0xd0c2c785bd0b6e) (w 0x142c05287eb1486 0x2ac22280490c7a 0x28418d890d0c16 0x18cc02487ed09c6)) (q (w 0x18c43f880490fe6 0x328452340198092 0x26d4452858f1486 0x14c02480190a8a) (w 0x287200cc0ab121a 0x224c3f9406780a6 0x8440248631017b 0x3ee18d8bf481c3))) (q (q (w 0xdb45c880a10092 0x28407086ad0dda 0x38600c83850092 0x46e3f988a10fd9) (w 0x28402486310c66 0x1fdc46d87ec8267 0x229c31786330fe2 0x284055890d0092)) (q (w 0x263c4c64143870a 0x1fb418d836d0dce 0x18c43f983850142 0x1fac0a185770092) (w 0x38448683b508be 0x18cc00c80ab088a 0x186c44c41438092 0x2b542b2414d8cb6)))) (q (q (q (w 0x142c18d81cd06da 0x28402486310fe6 0x229c3f8811f0fda 0xefc317835b0fee) (w 0x14c02480e10286 0xc1c1c280ab121a 0x75c5d540e18032 0x111431787f7079e)) (q (w 0x243422f87eb070a 0xed431987ed0636 0x12400c86310fe6 0x145a0a1c0a10156) (w 0x50e3188143077a 0x38602480e100ce 0x5e20a1c1430091 0x6445d88159843e))) (q (q (w 0x24340248545114e 0x2ec40bc419f8156 0x1242da821f0446 0x14820ebc0ab121a) (w 0x1b40bd836d0e4a 0x133c4c3822f8412 0x8be117820a84b3 0x76c61a8b0f179d)) (q (w 0xc6c12c822f038a 0x1fcc319850b0fda 0x16e4299861b0c62 0x67c3f881d7029a) (w 0x18bc1ad87f714b2 0x3843eb8143077e 0x641c2884b060e 0x12448680ab0142))))))) (q (q (q (q (q (q (w 0x2fe41b6401980a6 0x1cec3b986ed0a42 0xc6c2858c350e6e 0x3840e2822e81c3) (w 0x62070c31b0a16 0x3b43ec41438a0a 0xb74249414d8f5a 0x28418d86f70e06)) (q (w 0xef43fb83cf0fe6 0x18cc3f6845d0fd6 0x8be00c80490c62 0x26140fc841f1319) (w 0x124c38587070d5e 0x6643eb82dd039a 0x534166853102f6 0x28ac55e8abf0fe2))) (q (q (w 0x1fdc28b83cf045e 0x18cc3f6831b077a 0x28431887eb0fe6 0x1114024845d08e2) (w 0xba2117c1430032 0x50c00c81f502d2 0x196c13087ba84b3 0xaaa152c199194e)) (q (w 0xdc20efc1e303be 0x5ec3758531059a 0x8f44c588fb0d96 0x2740a584ea85d3) (w 0x1dd43b6868d0e02 0x1d142f1802d0c2e 0xba415781e30cb6 0x2ea190c31b0c7a)))) (q (q (q (w 0x1dd407283d501a6 0x178c39f86170cda 0xabc0f1865b0b0e 0x15447a40bb8c7a) (w 0x14c44b6820f086e 0x2ec47d817b01a7 0xc84036807500e2 0x1eb43e087d9047a)) (q (w 0x59c23f89370ff2 0x1fa42ce844502c6 0xd0c29987f300a6 0x93c117899f0596) (w 0x16dc0de821f02f2 0x16f410882250f2a 0x1c600c81430092 0xba40bd806d01a5))) (q (q (w 0x46203ac23d11f6 0x3940e78957005a 0x458a82ad0292 0x1a4435f86870546) (w 0x178c30b87750eda 0x1d415782b50cb6 0x1f6411e81630f82 0x111402487f90f5a)) (q (w 0x14c3f4831b0032 0x14cc23f89370fe6 0x8bc4cf82cb0686 0x6f410f8179049e) (w 0x16f411287950b6e 0xa940b380710286 0x9643eb821f02f2 0x1fb42de85b7037a))))) (q (q (q (q (w 0x50c02486310c66 0xc3452340018032 0x2038c2cb118a 0x1c4268858f05ba) (w 0x1fb4117801900a6 0x1faa000c0490c66 0x339423187f1014a 0x1fcc28b87ed0002)) (q (w 0x111402486310c66 0x643fb822f0286 0x1ad4000c0530fd2 0x262c3f040718032) (w 0x4c40bd8687194e 0x28ac3e687350dfe 0xb4c15780a5079e 0x1fa402482bb0fda))) (q (q (w 0x2c243f8817900a6 0x14cc0de861b0cb6 0x13442c785bd0b6e 0x1fac28b80711716) (w 0x423286310c66 0x111402980490fee 0x2872000c1430032 0xef4000407182d2)) (q (w 0x1d60e6823a8003 0x1c0c24982dd0031 0xf3c222842b0dee 0x1fac18d83bd0fee) (w 0x400c882d08ca 0x24940368c7e814b 0x295c52340bb90ca 0x38c05d87f1029a)))) (q (q (q (w 0xef43fb8517014a 0x11943f5844500a6 0x400c882d08f2 0x1d2052c31b0ab2) (w 0x5a405287d70ab2 0x1245fa80190002 0x602480a11722 0x230c266805d16e1)) (q (w 0x2ac00080530092 0x17618d8b908033 0x2a03ac053197d 0x4040ad815700b6) (w 0x7141e2843f10be 0x1a1c38182ad0926 0xc6c5b386ef0dce 0x4c411e86310fe6))) (q (q (w 0x1f041c287ed0092 0x284c16687f702c6 0x47c51682cb06ba 0x141c0298169179a) (w 0x12431780010156 0x47c00c40a58fb2 0x27141794019905a 0x1c00480cf019a)) (q (w 0x226c21f862f07e6 0x5a40848bcd0882 0x12400c8507014a 0x47c055800100a6) (w 0xbc451c82ee8033 0x18c43b740a58602 0x22cc1b640bb8092 0x1f5c4248a1d00ea)))))) (q (q (q (q (q (w 0xc6c05d817b0332 0x14c02486310fe6 0x1c7203ac7950726 0x1fc41a987f3018a) (w 0xf3c3fa87950726 0x1fb400c87eb0fee 0x29403a40bb823e 0x2ac00080530a0e)) (q (w 0x1d608f87ed0fea 0x152c50e88ab0fad 0x1d425288c30e8e 0x12431887f30a2e) (w 0xe4c055882d00a6 0x1fdc1e787f50f2a 0x1d608f87ed0fd6 0x124461854b10e9))) (q (q (w 0x296055882d0002 0x178c0988a091671 0x2ac0b187c1079e 0x1f6431887f30636) (w 0x47c3f680490fee 0x34c5a4865a81a7 0x2ec03a80a502ce 0x2ac41680010092)) (q (w 0x188a00cc0190fd6 0xf042a580758c9a 0x20b402980490a0e 0x29600080ab11da) (w 0x29446186571545 0x2ac41680010092 0x2ee3268048814b 0x188c18486510a0d)))) (q (q (q (w 0x29453d82cb0176 0x4024801911da 0x12431780ab105a 0x332200cc0ab02d2) (w 0x14c08f80490c62 0x18c419c40a58032 0x14c00c8351023e 0x405580a50a0e)) (q (w 0x3ac18a40198092 0x2ae32b8246814b 0x255405dc8110c45 0x15140cf8a6881a7) (w 0x193c50d8baf113e 0x12406985ff0c9a 0x466000843b00a6 0x1c245b38a6309d5))) (q (q (w 0x2c5435d86bd0dd6 0x24343ec87f3126e 0xb3407181090232 0x145c21d89a1087e) (w 0x402486310fd6 0xf3c2e183c50032 0x52616e890c8287 0x45c5d7861d0155)) (q (w 0x17fc30080011212 0x1244848b9b0092 0x25406940ab8002 0x46204ac00100a6) (w 0x42402486310a2e 0x50c0a487eb087e 0x6400085c3079e 0x138c0244119878a))))) (q (q (q (q (w 0x12208cc1190287 0x21d208cc11917ea 0x526024890d0002 0x17fc45083b500cd) (w 0x1f5c31886230fe6 0x16e41c2821103ae 0x402481490b6e 0x47c3f6890d0032)) (q (w 0x55e5dc83ec8293 0x1fac1b583df0041 0x38438e82bd0fae 0x9741c285b502f2) (w 0x25a432d827f0826 0x3140ab82c90bfe 0x402986310fe6 0x1fb430581190b3a))) (q (q (w 0x15442a78533023e 0x640a485450fe2 0x124486862f0fee 0x1014317815681c3) (w 0x5242a7854501c2 0x6400080530092 0x3342070c11f121a 0x1d9c28f849305aa)) (q (w 0x1cec2fa87730e12 0x142c2af89990e6e 0xfdc12783bd0fee 0x151416581790fe2) (w 0x18f4299854f0aa2 0x243430580190092 0x26620a4c7f30636 0x1fdc18d850b066e)))) (q (q (q (w 0x12448680010bee 0xb2c17183ec833f 0x67c3f88b450a56 0x1fcc0a485f70a2e) (w 0x15dc2c8858f0b12 0x64000804901c2 0x47c3f6890d0232 0x526326895481c3)) (q (w 0x19c10883850235 0x6e40bc821f0fae 0x255430085450c56 0x5244da83b5114e) (w 0x1244868b45023e 0x12431880190002 0x29c4ee87228237 0xb4c4f5834b0a3e))) (q (q (w 0x204406287eb0e3a 0x14c2db85bd0a66 0x1fb418d81190002 0x1fc41a987f30a16) (w 0x47c07081430236 0x1c743f540a78032 0x40298811018a 0x19c09940c58fe2)) (q (w 0x5e42ff87d70776 0x2ec4311821103ae 0x402480c50b72 0x29c1c2890d0032) (w 0xd4c3f987ed0232 0x47c07081430236 0x405f862a80cf 0x15443bc890d0c16)))))))) (q (q (q (q (w 0xd4c2ce800100ce 0x24340a185c30236 0x26c467540678032 0x25439987eb0bc6) (w 0xc6c2858067094a 0x46400083530fe6 0x50c08d87f10fda 0x6408f890d01c2)) (q (w 0xb4c06987ea80cf 0x178c39b87730a3e 0x67c4cc855f0a66 0x16243f9831b0a16) (w 0x46c3f880670aee 0x47c3f680e10286 0x40298049121a 0x1f52033c1190032))) (q (q (w 0x2eba04ac54f0b5e 0x400c809515a6 0x25419d80670092 0x124000801900ce) (w 0x193c19d8bae812b 0x12403380010032 0x26d2053c0010c46 0xfd420b40bf822e)) (q (w 0x1e62010c02101b6 0x1bb438e84ef1876 0x142c169851f0e52 0xc6c62f830a818b) (w 0x1e7440b81311876 0x10c2062c0c50f96 0x1c0c46a8493014a 0x236c37386e9089e)))) (q (q (q (w 0x4c41698c3b09de 0x2064417879f0f6e 0x24a43f580c50f9a 0xafc2678021016a) (w 0xfdc319825d0156 0x196c0b383850b6a 0x230c2838baf0c62 0x58c029862702d2)) (q (w 0x15142a785330b86 0x39c04a80a7120e 0x400c811900ce 0x33ac3f540218092) (w 0x16dc3f88a130a66 0x230c281899f1436 0x46425284cd0ca2 0x1fb431887f30002))) (w 0x12431787f70c66 0x4ac0670032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1777793),(1,224851335921670),(7,123624987840968476690931730),(11,74961887142613322904313953),(12,16107184207),(16,16711163983),(24,8523328107792261324935),(26,9150620989088540393569),(36,2064513),(39,8486466158036507517062),(41,1695873),(46,139094328467531),(48,66497856833785376934101131),(50,9334975834338937225364),(51,15033442383),(53,15827788350986566361114),(56,123708882935823),(58,1139547610829095128),(71,8634112172072002486443),(74,14832115791),(80,1056846),(84,123709286916303),(86,128658296430691),(89,62871780364736984255660168),(93,75264635318065312367788238),(94,1360215733547950094),(95,9187564045975429062868),(106,6125867125762099431732749151895599),(107,65289853396423623583121544),(111,616564870211051010642616639692),(116,517290349550174368700421426915617246928940),(124,1139547609419653304),(125,139095402209355),(136,7933036814229268684846),(138,2029371555880986820614),(139,132506252378321),(140,8657723471),(144,76473192207292168823758991),(166,100065759387671),(167,1013411633199218856),(168,1360182748199043086),(169,623989789920938291659305222299),(171,599232500292505204447992463560),(172,1085466478122492072),(184,222104838832168),(191,31131758528153741401669642),(197,727942899128487870845396770822),(198,6125540256393235927987932551790632),(200,1121523315976298665),(210,113813011087535),(219,74962330121229603585056975),(221,1035927981128999055),(225,1914089222441615402),(239,172630640795674),(248,1121528813870096557),(251,3288653839),(267,8855491076861515391019),(276,1053956124003582090),(278,131953275027600),(282,1414199006162493482),(288,36272091640008663909163026),(293,11585690314049025622063),(296,136901546647641),(301,8892389088408227872910),(306,11437526291494759424041),(307,70730093484270035989291174),(314,74962256289190918019350625),(315,8966158076143683952815),(326,119857237205085),(327,4427475311459307946008),(353,73148498417721920294600872),(360,6936839127603273488371326264623110),(364,846849518089030855946956030024),(365,827042477460455760500823244872),(366,15100239899),(370,1013430327178821832),(385,109415387251655096578826282),(398,127007620407462),(401,8486326530506415587462),(402,32039633624114613744893962),(406,34759827421229969580310534),(407,10469728283),(413,1139547610493419733),(416,114852675792886373519163437),(419,1630361895557636173),(427,116008611299462),(428,1053956675906928811),(431,42041886283446800654808606618464780473),(434,1040449725315334286),(435,1504246261309063238),(436,12322785372643846045710),(438,1504246261309063182),(439,1504246261309030414),(440,1504245711217672206),(445,9335174025159879524520),(452,6774589757921262547334129345167377),(458,8264929560728911937686),(465,116562259992721),(473,123709286916241),(476,1040432681274704047),(483,4888640139939974774716667598012592),(491,75264487681039784630943883),(492,34457559077345613054541842),(499,616567288468577138173910843565),(516,8043708236831950323793),(520,626472924402985975673557475504),(525,119310837670039),(529,93469629595694),(530,1360145914492403726),(531,1540279456911474758),(532,12617969311018801217558),(533,1540279456911474710),(534,1286168),(535,1540279456911376406),(536,1540278906820018198),(537,977399330801049742),(542,9150670557827942711496),(554,1837521980254421017),(556,1103483625746530456),(560,614091105900292572028834799814),(563,129204361674891),(565,119311441690777),(571,132502963167313),(573,136903761952921),(576,4722911480553876947000),(582,1558296054712647754),(583,1558296054712647706),(584,1558296054712582170),(585,1558295504352788506),(587,133055739748507),(590,136905573990569),(600,1837537373954220104),(605,37480131907821365445066780),(607,9187577558973267247304),(609,118211594494102),(610,133056142303399),(611,121510733349021),(617,5132029055486026288220689879654604),(622,1008927827197239452),(623,9187491979034602627275),(624,563016481593032760),(625,2072690),(626,12766200861180406939674),(627,7140032177226189398194074076061783),(628,1585333595798102089),(629,12765628834750780792858),(630,1135044011537080521),(631,12322888959833724805134),(636,1585337444088905816),(637,1585337444088905808),(638,1585337444088873040),(639,36574286124867379909812249),(648,1094503917571063974),(659,9298240005717674803356),(660,70375254491224),(668,1121530463137489065),(670,13208413748962376736809),(671,100949475365900790123339790),(672,7627077366491404415415201427030088),(673,891425031574052344718489354278),(675,1085494518957547718),(683,9150666051479267508390),(685,4722884447410435317786),(686,63145347830456800377835441619514777626),(695,130305953980587),(704,5030639288877022623496438497558675),(705,4722929496602325114972),(706,63140926257732844179407098236942032968),(715,1080994218401956011),(717,1135039063399211180),(725,563012083009585200),(739,940939013525417482116043333661),(746,1418684466264162333),(748,16443400371),(751,8597218666330316988586),(758,1040455771018895529),(759,65289853522526062416937096),(761,66499000721093873307435159),(763,1139547611231748312),(766,8966135550450710536373),(772,8634008572235994972295),(774,116010826260627),(778,576522881220673615),(780,1504253408134668358),(797,1089971726882881671),(805,9187573055923462873297),(814,7261672156419722481872720093634607),(815,3473536),(822,213856219643910),(823,563003285842837578),(824,136349642858551),(825,113810661916807),(826,1121520016703504534),(827,1135037413930541228),(828,222652312666118),(829,213308745809960),(830,224853617901608),(831,916185041101089603360561643547),(832,73752592532275843088703636),(833,13356005721448725102666),(834,2810167),(835,3547451),(836,1121528813870252208),(838,3547409),(839,216057524879400),(841,3186971),(843,220455571390504),(844,3539072),(845,3187015),(846,1040445877024596103),(847,1139547611231617208),(849,3350823),(850,930969599781064652067789275161),(852,67707188279069706839261206),(853,4722830383870988599310),(855,3547439),(857,131951059410991),(858,136904298930380),(860,9298244509318241820880),(863,3547447),(865,76169927396920719559073873),(867,576523978249003034),(871,1925244),(872,130307833077937),(873,218258695880776),(874,8523206506205483950226),(875,3285347),(876,1824026575072108616),(877,111227595520068409375907920),(878,224306009833544),(879,68725987041368),(880,8892375597952793968813),(882,9298280542513307254996),(885,3481935),(886,3514703),(888,1040449725517127830),(889,12765709902292852490266),(890,96218677321870),(894,3514711),(896,3383643),(897,3416411),(900,3514715),(902,1585329197751664719),(903,73148498539319109830754438),(906,911193692718559914615343013959),(907,13577312604388663763017),(908,8080642278821190549639),(910,100949254004974105169363023),(912,114363102093451),(915,38689205310399632647012426),(924,828762948831068275),(929,33853797224871843798024232),(930,37480832969660159670714408),(933,1035925232752582790),(934,126458200178759),(935,3481969),(936,3408000),(937,576529478290440221),(938,100616656593031),(939,623996742093032377856596467912),(940,563016481593065532),(945,1414199008578387997),(949,12416606359),(953,3449191),(956,1121528812863414441),(958,86318173003855),(959,70372771053594),(960,70375254491216),(961,8301998703555248275590),(962,70372099964954),(963,12987156414964926521435),(964,3440768),(965,36573880323514957748928556),(966,576491542320398358),(967,1035943925054292115),(969,932345739924947091),(971,1121514516997619865),(977,8929237554848930340945),(979,7140032177226632345236223594332257),(983,8929206034605582499975),(984,1117015867252736089),(990,9298122867041077305433),(993,120410416005259),(994,599232500292500697545736077446),(996,1135030266030686301),(999,7895909108658951888924),(1002,1139534415280079048),(1011,9298167919527810760758),(1023,118211593576471),(1025,4462655056206179551408873255616652),(1028,3506304),(1029,76171514204273961841918163),(1030,846824135148410040490903928854),(1033,8966131047950527881366),(1044,623996742129880823407181561916),(1051,111829881547431942942285874),(1057,9150404799263593086998),(1058,138548934877277),(1059,7674777874355515932810),(1060,95667176218673),(1061,14832836817),(1062,113813011112078),(1063,8486515704233438339277),(1065,4722911466257004249113),(1066,9150621011627119288416),(1067,3383599),(1068,576527279736946744),(1069,1990762),(1070,3383424),(1072,37783101309053563100954672),(1073,114363102478471),(1075,70375254458448),(1076,3383611),(1077,3099395317540793450536),(1078,3481959),(1079,4722884455657577693222),(1080,1040449725315334283),(1082,1139547610493460696),(1083,9150666051479267770566),(1084,972895730972352647),(1085,1080963428250878096),(1088,3023183),(1089,4722875446807444709393),(1090,11142297321521979711530),(1091,828762948495392903),(1095,8929278100440655380518),(1096,1585329197751664657),(1097,1360145914559586318),(1098,118209782169742),(1100,132506722082992),(1102,1950088878576943126),(1103,8486475169637500305608),(1107,1121528814205984944),(1108,1585329197751697487),(1109,1044962122311065775),(1110,8338468814851498491950),(1111,8486466158589753508040),(1112,3514721),(1114,3449143),(1115,75264635363109005894017224),(1117,3416379),(1118,4722929496600848515101),(1119,1013431426891784399),(1120,1040449725382910154),(1121,139103322218696),(1122,123709622509772),(1123,3481903),(1124,1121520017039089872),(1127,14698111110),(1128,69521315270132644193656966),(1129,747680009636225049),(1130,3449175),(1131,3383639),(1134,1040432131183337622),(1135,2892119),(1136,3416445),(1137,1121530462063755417),(1138,9799065678),(1139,113811266068650),(1140,213310893555784),(1141,13577884572536523063344),(1143,986407080079843475),(1145,13208413754460270772294),(1146,96217603424395),(1148,113811198787734),(1150,824256049930616982),(1151,3383631),(1153,34760011924706101771681818),(1154,9335174030110903509197),(1157,69521536658088626178605256),(1159,604188189753717388217981264050),(1160,76473708761179823231574216),(1162,10470006845),(1163,1044962120432017583),(1164,1040432130981970062),(1165,8929260079443331440723),(1166,133055537406035),(1167,15771295827),(1168,13208413754460270542886),(1169,8634085096041432768608),(1172,972895731307700371),(1173,9150670557827942449320),(1174,132505715417264),(1175,1080987070167130256),(1176,1040449725315760270),(1178,1040445877024571527),(1179,136351656902713),(1180,129206576603275),(1181,73148498413213370851410054),(1182,3449203),(1184,3383667),(1185,132502963200105),(1186,1121523315976634537),(1187,833263249520951440),(1188,1040455771153162409),(1189,14429642890),(1191,1121523315976364201),(1192,8560329705974331457736),(1193,1121515066753458342),(1194,1121530463808970968),(1195,1918659564040838266886),(1197,3416435),(1198,8486466158039661658246),(1199,100615448510598),(1200,12282159242),(1201,936862532081139847),(1202,13651153631026661179442),(1203,968375087236817043),(1206,1053938531213361290),(1207,132505379938511),(1208,121510196502728),(1209,936862535235461255),(1210,13208332681418425950255),(1211,4612231017210325647389),(1213,1058466322848465038),(1214,111225640025575111036100625),(1216,1117027414004408500),(1217,1080992019110232231),(1218,3481963),(1223,3416427),(1224,1008923428546789520),(1225,8892339564757392785560),(1226,70730683825120790760251596),(1229,75264118786712700272099528),(1230,576519580202450991),(1232,118761685926041),(1233,108208048306936699987705926),(1235,1085491220020134095),(1236,13892706350),(1237,14020088508102268911676),(1238,1925210),(1239,8486470663288824971407),(1241,1040450275608510671),(1242,1121528814205984976),(1243,8486470663288824971398),(1244,100953275899619970961244239),(1245,8634058125577939419334),(1246,9298244509318241714380),(1247,576511335945814045),(1248,8302003220902328230038),(1249,13577366650333239574576),(1252,114363102478511),(1253,11142315362309238030383),(1254,9187573055923462799573),(1255,563012083009781840),(1256,12322888955985366491143),(1257,127000640020519),(1258,119857237680263),(1259,133603012305043),(1260,76171514199766513923891408),(1261,100615380738099),(1263,968374535333232778),(1264,8486331036855090684078),(1265,9187573055923462873301),(1268,34759974995184208725999622),(1270,69521130771167260804972683),(1273,12618009843415447429145),(1274,96768768565387),(1277,1040450275608494287),(1278,4381495706021261461097490666356870),(1279,111225787599529900205940815),(1280,75264524642109967228846280),(1281,118761685434451),(1282,73148498413213370851410063),(1283,9187523502031762817175),(1286,139103053611165),(1287,1666456664415027250),(1288,8855486620552029077654),(1289,8929206035155875692742),(1290,1085494518957662409),(1291,76473708761179823164465352),(1292,1121523315976626377),(1293,132506990485703),(1294,113259361722383),(1295,118207567044679),(1296,1040432130981437511),(1298,1040450275608019079),(1299,9335137988668561154249),(1300,932346290217803914),(1302,1089990971021205705),(1303,8929264583050610270409),(1304,4612194984014454849553),(1305,127008090284167),(1306,8560329705972183711912),(1307,1089971726278901906),(1308,133056410607751),(1309,1121523315238314134),(1310,91282533493058971835424782),(1311,136905572950073),(1312,9187564032779745624237),(1313,136903762043084),(1314,1121523315976560841),(1315,8560329705974532849870),(1316,9298280542513307295960),(1317,76171514204273961841959128),(1319,8892389116998885998797),(1320,101716906614956),(1321,1139547610493149365),(1322,130304208887976),(1325,1121529912375042229),(1326,66526963761232),(1327,9335174030111171870889),(1328,1121520016703463627),(1330,119305401016411),(1331,132506990280785),(1333,2974049),(1334,1121530462130856089),(1335,9187573052624927908041),(1336,76171514199765411257778348),(1337,1044962122311327951),(1339,1085468127255666827),(1340,1121515068766748853),(1341,9335174029561080512725),(1342,1089971727017304233),(1344,1139547611365736648),(1345,8929206035155875651785),(1346,8966158069548157690003),(1347,1558330689328922698),(1348,127006881923177),(1349,1089998118584770729),(1350,972895731106373779),(1351,1094493471136735379),(1352,9298244509318241714379),(1353,9187564043225576104141),(1354,1058460275534569670),(1355,76171514199766512648708300),(1356,9187564043223428407462),(1357,1094503366003351690),(1358,1085495067505270953),(1359,8634058129426230091926),(1360,133606837706953),(1362,1049465169229701254),(1363,1085497259615461425),(1364,544759813907237043329574289551),(1365,1630361895557480459),(1366,114363102445713),(1367,1089990971155439762),(1368,8523368657784717525126),(1369,1139530566184034442),(1370,9150666051479267909830),(1372,100067437764751),(1373,130306356682952),(1374,12618090910408166268950),(1375,12618090910408166268998),(1376,111225898316026437949849648),(1378,66526963794000),(1381,9298280541962477576307),(1382,28455182449),(1383,1139547609419407541),(1384,134705007132872),(1387,8892375600151817486536),(1388,1121528813870399686),(1389,1121520016837714127),(1390,9187582063123053093072),(1391,1040449723772100783),(1392,14020102025498287898653),(1393,14020088512500852285469),(1394,563012083009732650),(1395,977397131509285006),(1396,968387729405624455),(1397,833266547921584281),(1398,1085463728873414798),(1399,70730683838633239379574991),(1400,8892380097151891718286),(1401,1085463729074946190),(1402,932356186829086859),(1403,981904030141407378),(1404,8486322025257252274310),(1405,1053939081573400742),(1406,9187564045425740357849),(1407,1044962122311000233),(1408,114363102445743),(1409,8634058125027579117706),(1410,13355929156954645700650),(1411,1040428282691272873),(1412,1139543210836074669),(1413,11585118287072999104541),(1414,8523382168583599734931),(1417,576514084724932637),(1418,1396179110161997846),(1419,9335169526511208620205),(1420,70428415436174596618125454),(1421,120410952851598),(1423,98416425255046),(1425,8080606245626125181063),(1426,579425459663898571157869510798),(1427,1053938531213467790),(1429,1040432681274695830),(1431,7933036814229268979851),(1433,1630427866859126826),(1434,1040455773166624934),(1435,69823804979453883109982342),(1436,13651113095329869389879),(1438,72543814313632103021019278),(1439,1878064824006098994),(1440,576487143736950822),(1441,1396179110161997862),(1442,9335174030110903435477),(1443,1121528813870252205),(1445,127008760782983),(1447,963870386017198219),(1449,101167352037514),(1450,9298244509316563935374),(1451,1121528813870399654),(1452,1013429773328859274),(1454,69521167655635012883234963),(1455,1049465171377447046),(1456,1035947225669755014),(1457,13651113095330943262770),(1458,1121528814205796553),(1459,12322906976431257542726),(1460,111225898279992691517685777),(1461,138553095626840),(1462,113257281757265),(1463,13577731441903123890273),(1466,9298244509318241452204),(1467,119853948723275),(1468,11745247375),(1469,4722884455657577725994),(1470,8523413693231168536710),(1471,1253404),(1472,126458199138375),(1473,101716571013289),(1474,995415378779332754),(1475,788225053686874250),(1476,118209245298823),(1477,75264524642109967430238414),(1478,66499000698579723998519450),(1479,9187564045425672847533),(1480,2072682),(1481,833266548525547670),(1484,1558298803491717149),(1487,118210855911559),(1488,62266099870727869073277062),(1490,8117553800061904306330),(1491,128655277023401),(1492,12987070839973862924305),(1495,1085491220020134100),(1498,1035947771532460059),(1499,1085463729074946187),(1502,1630362445917470767),(1503,623997044324487282614945054891),(1504,1013423729169260689),(1505,4746653366473757432139193024839814),(1507,9335151509361906786461),(1508,1117024664621293736),(1510,1080981022584717456),(1511,96768768655499),(1512,1089972277175812262),(1515,576949579437753854169768378502),(1516,8634058125027780444298),(1517,623997044324487282064853745838),(1518,8560298174177856389209),(1519,1008925627905581208),(1520,1121528814205788361),(1522,9187568539678377894089),(1523,1396207701423751223),(1524,13208386729564038815782),(1525,128106460790951),(1526,2842752),(1527,7600761199081552486428),(1528,1067481766359851174),(1529,15906463915),(1530,2072666),(1531,3121280),(1534,8486470661086043488339),(1535,113809789468811),(1537,576519579531337754),(1538,74962293209700666021634215),(1540,1843228),(1541,133602945056915),(1542,1094475326510383247),(1543,4746653365566915461945481910894726),(1544,4746653365566915461932287771361414),(1546,981896882577301642),(1548,8671005660219421614219),(1549,82209907568657337390530567),(1550,127558852329543),(1551,1121530463808970936),(1552,828762948495360138),(1554,1187936),(1555,828762948898177171),(1556,1121523862846480534),(1557,1843224),(1558,8671005660219421343883),(1559,100615649910926),(1560,626472924513770026206316077244),(1561,73148904471297913834102959),(1562,13355924648408021327914),(1563,138544975421531),(1564,9150688575523980214422),(1566,74962256293718160435437736),(1567,1135041812513841332),(1569,1187864),(1571,1187868),(1572,1040432681274720431),(1573,114363102224523),(1575,138554170359923),(1578,75264524642109965081100456),(1579,12618554794363924963350),(1580,1932092624492609558),(1582,75264524637605818181296335),(1585,13356005721448725102639),(1586,132502896590993),(1588,1842038771873669164),(1589,123617277286611945135743031),(1590,1914089222441812010),(1591,138546586230899),(1592,932341891634380939),(1593,113809789468807),(1594,932345739992227975),(1595,986402681496125579),(1596,8389369947),(1597,1950121864328568870),(1600,1396207697397170198),(1601,1040455772025577647),(1602,1013430876934668495),(1603,118211392782471),(1604,921139219441970303187357696050),(1605,584378731421040985658298343599),(1606,1747430194014388253),(1608,1121528813869506649),(1610,9335174032310597722319),(1611,1360184397399375886),(1614,9187564043226247192749),(1616,16980459747),(1617,626472924366146514227314466984),(1618,8855446076609772716209),(1620,1089972277175771305),(1621,1049431081818857606),(1622,96768164479022),(1624,932341341542989959),(1627,788225053955334286),(1628,127558851551271),(1629,824254950418817166),(1630,70126220951324129169359015),(1632,100953940049995807045902416),(1633,8265136755452319170704),(1635,981897978934050843),(1637,1121528813870317752),(1638,1094492919233421465),(1640,222657211752454),(1641,98967926169768),(1642,108203104088588605979025455),(1644,12765664862997775466522),(1645,1040450275608486038),(1646,1286160),(1648,1035937327380496551),(1649,9150566911255912357917),(1651,13208620921142909927527),(1652,914327493124669579),(1654,1094492919300546707),(1655,100949475365906288218857486),(1656,76171182131349388753494155),(1657,1089987120582672534),(1658,9187577559523358728417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6449b814d04d1 0x30cc03887d6814b 0x1fc4298817b014a 0x59c02987eb05a6) (w 0x1c2c35f862f0a2e 0xe145b382cd06da 0x1c1c37580950a0e 0x1fb416e831b0926)) (q (w 0x19c00080190c66 0x12431887f30232 0x24dc58a40198042 0x110407181090fb2) (w 0xe145b382cd0032 0x1afc37580950a0e 0xc6c249870b0e0e 0x1fcc3f687f705ba))) (q (q (w 0x59c31886330c5e 0x12408c80670042 0x297c28b40018002 0x662a885f7128a) (w 0x572010cb45017d 0x1c04c83230196 0x282024c0ff0012 0x2e9c3eb40018002)) (q (w 0x25bc5a3817880a7 0x2d1400c86010fd2 0x1d42db406792aa 0x1d62c8817880e3) (w 0x5e204ac0710aa2 0x268204cc0710aa2 0x189c32d829d080a 0xcac44a82cb0bfe)))) (q (q (q (w 0x234390837f13da 0x1c42a8854f0016 0x28604a80991612 0x2f443c78a8d06bd) (w 0x16f43a5862f0c66 0x10fc4b880d4814b 0xa741af865b01e2 0x8442a8854f0c3a)) (q (w 0x432f88c70b7a 0x3340ae40a78c66 0x404509843f06f2 0xb2c1b0838116be) (w 0x29c31385ff0c9e 0x1b42a781ed0c66 0x1f5c32f88c7147a 0x1c410f80a1014a))) (q (q (w 0x264584862f0c62 0x404a85bd0422 0x61428587e28143 0x6143f085230a3e) (w 0xb343f880a58a46 0x231c51e806d0702 0x1f5c3c4865f0ee6 0x84403885330002)) (q (w 0x18bc2de8631043e 0x2782053c0950132 0x87c584863306be 0x29c12685bd10f2) (w 0x26431780a1000e 0x123a04ac071012a 0x1c845ff4099879e 0x1a041ef800b0143))))) (q (q (q (q (w 0x194420889bb082e 0xb2c2d8825f0c66 0x189c2c4854f0b1e 0x29e03880950c02) (w 0x1fc416687730149 0x1f5c04383810f12 0x16f431882670456 0xd7c43c81a3014e)) (q (w 0x5dc2a885330002 0x189c12e86330526 0x18bc03880950c02 0x2560468c7680e3) (w 0x2172033c06700e1 0x1e043f740718002 0x1fba053c001014b 0x29c0bc82bd051a))) (q (q (w 0x29e319838504ba 0x29c61884a50149 0x464a8627093a 0x28da052c3ab070a) (w 0x219a053c007020a 0x29403340ab889a 0x173449e878880cf 0x2fe03387e8814b)) (q (w 0x3164a883010a55 0x32da069c1d302f1 0x1bf421840d583a6 0x3865fb864681b7) (w 0x197a073cb3f0ea1 0x12ac27c40f18386 0x188c22c862a8233 0x47e4c2865e8237)))) (q (q (q (w 0x3862bc866301c1 0x4ce10581bb0411 0x13ea0a1c47b0d3d 0x12b42484149873a) (w 0x6ee0d68742833f 0x3c20e1c6ed1011 0x12ac3c040f18636 0x78e48e84e483af)) (q (w 0x7b60fe821703fd 0x1b7210bc8f30fe1 0x1c72117c4470892 0x12d43c0423b8386) (w 0x4c40cf42478cca 0x9662f288bc833f 0xb4c12fcc591011 0x2324232890a84cf))) (q (q (w 0x6c09180328547 0x14bc1c081b30146 0x152c16f862b0622 0x280c247401b88ea) (w 0x28e5a589188067 0x2f3c107807d0461 0x48e22289a280fb 0x33a208fc11f0ac9)) (q (w 0x2cbc53989310b6a 0x1a62152c08b0212 0x164449542bb913a 0x8f43c242d582e6) (w 0xb7e331880885bb 0x25c39080551631 0x30640478bd685c7 0x28a400282e3112a)))))) (q (q (q (q (q (w 0x5dc0ba80970526 0x312c5528af0811f 0x211a171c097000a 0x25c552820d0b6a) (w 0x25c42342e985c6 0xe0c2508c1485df 0x16d41068beb0ce6 0xb8c17482ef0742)) (q (w 0x2fac58042e3812e 0x23c171820f1632 0x5dc0ba80970a8a 0xb8e3198ab2811f) (w 0x16aa052c50b0149 0x248c41142e9871e 0xbce226879085df 0xc2e0548adb14f5))) (q (q (w 0x2062188cc570fd5 0x202218ac81d16c6 0xcde62c83218002 0xc562e783cf0629) (w 0x2abc313840707e5 0x3e623780f88673 0xdba19ec64b168d 0x17ec60f43438726)) (q (w 0x243c52d434b8526 0xd4e14982450bf6 0x2df40028b4b170d 0x45c23e43558332) (w 0x332c344840d125a 0xe14433435d983e 0x1ac410d435f8702 0x3b4217421b8d1e)))) (q (q (q (w 0xbd4163815286c3 0x75448c415396c2 0x25c08489611832 0xdb635a862a86d7) (w 0x28da027c005009d 0x2c439043758c6a 0x10dc5b0437993ea 0x5e40c78afa871b)) (q (w 0xe0c1a88380871f 0x684670897286a3 0x1fdc41b87ec8343 0xe9e3f987f10fd6) (w 0x1fda1d8c31316f5 0x43f987f1014a 0xed622584f8814b 0x19a1ddc5510b7d))) (q (q (w 0x682033c3631486 0xb2452743bd8326 0x6e1d2801a877f 0x2eda1e0c00711a1) (w 0x19ac0a443d183a2 0x46633281188293 0xcea00bc669002d 0x1984352433b88de)) (q (w 0x966330825887ab 0xd21efc9ed115d 0x25c60840358002 0xfde331858287db) (w 0x210a1fcc6650ea5 0x429444138002 0xe36012838c882f 0x120200bc60b002d))))) (q (q (q (q (w 0x4447441f8cce 0xf9e0bb83e6889f 0x185222cc2931945 0x40c5ae445d8cd6) (w 0x28cc1768ab488c7 0x213455d837e88df 0x11d62eb843a88e3 0x30d21a0c2b70681)) (q (w 0x1f5a23ec4930b92 0x91c3e7418f831e 0x14fa23fc8670f7a 0x1b0c29444818386) (w 0xc5448d448590ce 0x1eca18ac0e712b6 0x13ec22687bd0956 0x13ea20cc41909fa))) (q (q (w 0x6f4583448f8e22 0x6c447e449d95fe 0x133e1c887808993 0x1fb227ac19b12d9) (w 0x88c0ac44f7986e 0xb4e169842682b3 0x148a192c3450649 0x1b42d1837d059a)) (q (w 0xe143558885030a 0x140e1d58c4a884f 0x129445f84fb0fdd 0x235421883c50946) (w 0x442e87890e22 0x17cc57a4505870a 0x321c58d800b0666 0x1fb43d6844d0fd6)))) (q (q (q (w 0x1f042528c7902be 0x443382470f02 0x1f5c1c288f9012e 0x18e4339896c848f) (w 0x2c8c4b64525812e 0x149631c8525012e 0xaea114c6390451 0x431b87f7047a)) (q (w 0x1f6446788f901c6 0x2c3c9822902f6 0x1fea114c525119e 0x50411442bb8b56) (w 0xf6c28287ea8a4b 0x1fbc45f80a90946 0xb3431987fb048e 0x38c199809515ea))) (q (q (w 0x7d429288f90452 0x9ac3428430812b 0xa34380848e8453 0x59c3e087ef1732) (w 0xf3c114814d02be 0x13140d18a730fd6 0xe140bd802717d6 0x272410786f5059a)) (q (w 0x1fb400080970706 0x8a63fb87d9047a 0x2bf400d8ad10a0d 0x15141d583bf19ea) (w 0x102c4258ad68037 0xefe5b687f4848f 0x4a21ddc2230775 0x75403e430f861e))))))) (q (q (q (q (q (q (w 0x13f41c584b080fb 0x3174172438b89f2 0x10c656e865a85cb 0x123e2db86510d71) (w 0x924676861f0bc1 0x2a142898581151e 0x1416547824907d6 0x14962a282471495)) (q (w 0x154a29fc23d12ed 0xafa2a4c3090b6a 0x196c12e823102da 0x8c20b6c1bd0c3a) (w 0x3e428381bd0766 0x152c2a288c302da 0x197c3a788ea81f3 0x5b608d85330002))) (q (q (w 0x152430e8adf06a9 0x1bac660425d82e6 0x266c15fc7eb0cbe 0x5b412e88ab02ae) (w 0x844000822d02ce 0xe1428b863302e6 0xb2430282c50162 0xe7c0bb862f0cb6)) (q (w 0x7ac0f786310a0e 0xc245408bc882db 0xdcc114425d82e6 0x7940b98877146a) (w 0xb1c31885170c66 0x196c0b6825d0676 0x141c0588bcd0c5e 0xb8a1aac1eb03de)))) (q (q (q (w 0x25c1148af9000a 0x5b40f286330c5e 0xd5428380b1179a 0x8a628380b1045a) (w 0x8a4302814f06d9 0x974317817302ee 0x7bc32d850702da 0x28b415f414f83d6)) (q (w 0x41c282cb0152 0x1fc456087f88453 0x1d3c15fc0010fea 0x22ac114833b0cbe) (w 0x9740a78001045a 0x18cc32d821102da 0xe1431786310a2e 0x7ac0f785070162))) (q (q (w 0xb0c50e8a3c829f 0x1a6435781670542 0x1f5c000817302ee 0x28d40848c3882db) (w 0xeac19d816d12a2 0x2ebc2da821f076e 0x5cc0bb8211029e 0x18bc31885170cb6)) (q (w 0x7ac0f785070162 0x5b62a588c3029f 0x42ad89bb198d 0x130426884d5094a) (w 0x43a84229829e 0xc6c246870304bb 0xc142a482290677 0x5cc252816d1186))))) (q (q (q (q (w 0x156a114c3cf029e 0xdce09883558002 0x129426a82290f9a 0x2da43fe4229829e) (w 0x8b442e8b010e92 0x8440b487990002 0x206c18285490a66 0x5b40b988c30a9e)) (q (w 0x8a60a784c10452 0x8b638381310921 0x8b437587a30e39 0x210425283630636) (w 0x13543e884c1103a 0x26ec402422d829e 0x53c26084d1045a 0x8a431788331076))) (q (q (w 0x230c182854f0a92 0x5b60a7817302da 0xc140b68a130fd5 0x130431784cd1186) (w 0x53c43a8631029e 0x1fa41c982be82db 0x1d3c0b487f50f2a 0xc14318848f0cbe)) (q (w 0x284c5168a2f1506 0x446184c10422 0x18bc0a784cd02da 0x197c3758370829f) (w 0x8b623c8cca8453 0x78e0008bed03c5 0x157a1d9c1cd0efd 0x1fcc18d865f130a)))) (q (q (q (w 0x10221dbc0010fda 0x14a44338bef095a 0xd141a6855e8813 0x6bc0d38520868b) (w 0x229c1ad8688835f 0x12362258866869b 0x1a62248c0971649 0x2e0411444cd8002)) (q (w 0x1fcc18d82298002 0x6c462a45218fda 0x1aca294cb57114e 0x32aa2a4c3ad0756) (w 0xcd457a41c18382 0x156e55882e70a9b 0x159e3d6845b14b9 0x8322c0c7f901ee))) (q (q (w 0x18bc27b4583980a 0xe4443344f78c6e 0x113453584fc8b13 0xc4c0e687ef0aca) (w 0x25b43eb8385075a 0x1424000869d0706 0xc43d680830a62 0xbac0ce85110fe6)) (q (w 0x2ae00080aa8063 0x15960138025146d 0xe140e683b110c5 0x1f5c31c88670fe6) (w 0xec63fb8001012a 0xec43f6828d1205 0x1fdc16682eb0fe2 0x5943d6844d0256)))))) (q (q (q (q (q (w 0x1fbc226835f0fd6 0x59463981690f5a 0x20c000810502c2 0x31ca175c7eb0016) (w 0x25b43eb8c030256 0x9f411980010ab2 0xeb41c0802510b6 0xef21afc0830fde)) (q (w 0xeb449a835f032e 0x300a1afc0830fde 0x31cc13e812b0466 0x17e431443ad820a) (w 0x111422587f90532 0x1eb43aa855309fa 0x217438880310156 0xe8c1d483850002))) (q (q (w 0xbaa018c00b075e 0x218c1648a9b0c6a 0x1fac175835f0062 0x67c62340ab8016) (w 0xc9c3f688090e12 0xc4c17080ab0596 0xd7c01888630702 0x20c3f5800105d6)) (q (w 0x1acc4e140318016 0x13dc3c040838fea 0x1fec04183ab0fde 0x442e87490c5e) (w 0x180c16140ab870a 0x1fe43aa82990c4e 0x1114226844b0f5a 0xeac4b787ef10ce)))) (q (q (q (w 0x1f5a0cfc3850002 0x41d642c38c12 0x2ac0cf42e18fe6 0x64c5a081a10d66) (w 0x734170817b033a 0xb0c3f9800103ea 0x41463940ab8016 0x15941c1419d8256)) (q (w 0x1fdc1e784930626 0x440487090c6a 0xdd20cec7ed033a 0x18e40ce801d003e) (w 0x1fac018800b0156 0xc618a8750803f 0x2ae0028007003d 0x2ba20cec01d12c5))) (q (q (w 0x2ae055810b0126 0x1fd20cfc96f08c1 0x6863f787951122 0x16a161c0050c11) (w 0x1c84195805f1896 0x5d443d405b80fe 0x14b40df855680bf 0xc0423a8a1480ff)) (q (w 0xb2c53789bd0596 0x290c4e689550bee 0xb2a170c545069a 0x2a7431542eb86a2) (w 0xb9c17543158aa2 0xd7e12b8cd285d7 0xdd6295841b0235 0x308413e84c906bd))))) (q (q (q (q (w 0xea6226872686bf 0xdba1afc20106bd 0xeb60368205183a 0x177a1d7c88116d1) (w 0x306a0f3c1e703e2 0x19940eb402b8056 0xec665c826883af 0xd82144c28904d1)) (q (w 0xa6413c436188a2 0xef612b88dc84f3 0x2c0a230c0f51655 0x2f6223ac38300b2) (w 0x124e17a895d00b2 0x166a2a8c545177d 0x18c42ba81ef0b66 0x7be0d289c9098a))) (q (q (w 0x1a242a283770a55 0x6f40d8852e898b 0x14ae1cf8a94837b 0xe040b686d101f1) (w 0x29cc0db812108ca 0x197a07cc51705ce 0x2d9c37581218002 0x24422bac2cd0acb)) (q (w 0x14cc1d6458d858a 0x3fc5bc8918875b 0x7544b0459391ba 0xd0a2c9c8dd0b26) (w 0xc042dd87f50386 0x21416682f10f2a 0x15a4106891700da 0x13240df8b830fd2)))) (q (q (q (w 0x32c15088f91292 0x2c7c5a9800b04ae 0x43058a3908ce 0x43e08785930332) (w 0x1d2437583ad0b59 0x8441c9885d0cbe 0x70e04b87e8837f 0x1fd4150c795037e)) (q (w 0x2e1c1048159043a 0x2f4414b817903a6 0x66400080090486 0xbc608787f90b26) (w 0xa4c54c807d1841 0xbc4126817502ee 0x164c0cc810f0ff2 0x246410e82a080fb))) (q (q (w 0x56466981790fea 0x29f42c980010486 0x3d451b410f8fae 0x1f43d68199021e) (w 0xa54069410f8fae 0x43c1dc820904ae 0x164c0cc807d0f5a 0x90c5bc407d8fae)) (q (w 0x1fa2069c59302f2 0x1dac06786f1037e 0x2f4412687f50f2a 0x34c0bb821f043a) (w 0x164c0cc80011232 0x28da067c63514fa 0x754669824313be 0x164c0cc8a7d019e)))))))) (q (q (q (q (q (q (q (w 0x15c44a440cf8c6a 0x82412b81d302f2 0x18d403e80cf0772 0x1f63eb81990b26) (w 0x1fc64183770b79 0xdba067c3b90332 0x1fa432f86eb14ce 0x664000807f019e)) (q (w 0x145c0368c83059a 0x1fe3eb83b900fa 0x2df41b888ef16ed 0x1f43f981990fd2) (w 0x25c3eb8c83059a 0x1fc310865f0dd6 0x2d2c03688ab0002 0x1f5c1dc807d0a2e))) (q (q (w 0x1445a58bf10016 0x1f428b81990406 0x106c4a9407f8fae 0x254a067cc830332) (w 0x2cd43f5825f088a 0x320c1668001019e 0x1f5c0cc807d0a2e 0x22545be40cf81c6)) (q (w 0x33c2ab85b506fe 0x2402a8059146e 0x8344b68cd3000a 0x22ac0cc8a8b00fe) (w 0x1fe3eb807d0a2e 0x1f5c03f808b1231 0x1f428b80a312be 0xd0a051c7d700fe)))) (q (q (q (w 0x1fd43ca81c3075e 0x95c0bc8159043a 0x8440518b2b11ba 0x2464104849d00da) (w 0x320c29982cd00fe 0x66400085171156 0x10ba03fc07d0fae 0x9140ac40a39442)) (q (w 0x1fa067cc490772 0x1f5c0cc80d3981a 0x17b40dc8276821f 0x24640f2807f0462) (w 0x1f5c0cc810f041a 0x140c1c286a882b3 0x1fac22889c9034a 0x38c3d680011262))) (q (q (w 0x2ddc08f41bf80b2 0x22545be85090c6e 0x1402a81bf0fd2 0x1f40e287f30002) (w 0x33c148834b0ff2 0x88c0bc824511ba 0x83448c81e502b2 0x1f5c03f8199021e)) (q (w 0x1f5c0cc810f12da 0x6e4575407d80fa 0x91408488dc819f 0x874110817900fe) (w 0x28a087c07d0fae 0x114440488590dfa 0x1eb43fc810f0fd6 0x38c13f80cf0526))))) (q (q (q (q (w 0x5e412288dd1892 0x1f5c000821d0442 0x83203ec07d00fe 0x1f5c03e819901a6) (w 0x1fe228833680fb 0x224a051c1f10581 0xf342e840cf8d66 0x1d0433686d30472)) (q (w 0x16842c387450e7e 0x10400981e1035a 0x2fa40ff8b4105fa 0x197c43686990d5e) (w 0x47c1a4875112b6 0x18d43fb40d38a16 0x56631b87f6821f 0x3820d6c2b90eb1))) (q (q (w 0x121c07341bf8bca 0x179411e87590d8e 0x74e28887f68387 0x78625384a911d1) (w 0x20320f2c4c109a5 0x10fa101c7b501da 0xeac1bf42098bb2 0x90e2ed85168473)) (q (w 0x15541638305033d 0x45608a82a6833f 0xaa2122ccbd0a59 0x57212bc2b1046e) (w 0x6fc3fa425f810a 0x7920dfc7fb0fe6 0x14fc3fc41e589a2 0x85e10b87f484ef)))) (q (q (q (w 0xa5631885171469 0x1fda126c5c30499 0x17843fb42a18bf6 0xbf62e1860485e3) (w 0x145a182c5c30c0d 0x17743fb43378b86 0xeb62e987f686ef 0x13f21d7c5c307e5)) (q (w 0x427c43b98002 0xfce0008610879b 0x1fda20dc0010c25 0xf843fb43dd87ba) (w 0xf961f287f687c3 0xfd21f8c5c307e1 0xfac3fb43f58b86 0x127600085a487d7))) (q (q (w 0x191a253c0010b4d 0x427d44a98002 0x134e000864889a3 0x1fda27cc5f90fed) (w 0x42d642498492 0x13f62e1851489f7 0x1b92288c5c31301 0x43c645158b86)) (q (w 0x155600088528a2f 0x1fda2b4c5c31425 0x278c3fb4571939a 0x150600085408b0f) (w 0x1fda2c9c0010f11 0x42e3459b93ae 0x168e2e18a388b3f 0x28b2276c5c309d9)))))) (q (q (q (q (q (w 0x170c5f245a58b86 0x16a655087f68b4f 0x28da2d6c5c31275 0x443345af8b86) (w 0x16d62e18a048b67 0x125a2ddc5c31491 0x44df44978b86 0x171e000886e8b7f)) (q (w 0x1e022e4c00116d1 0x42ae45cb8002 0x174e000899c8abb 0x2dea2ebc0011625) (w 0x45a045db8002 0x177e66687f68bbb 0x1dfa2c2c0010b09 0x427345e18002))) (q (q (w 0x17ce00086c689cf 0x30e20dbc5c3036d 0x444145f58b86 0x17e62e188288bef) (w 0x21622fdc0010f4d 0x457046038002 0x181e2e18ca88c0b 0x9d2227c5c3089d)) (q (w 0x170c38742758002 0x18462e18cf28c13 0x1fda309c5c30f5d 0x170c3e246159026) (w 0x18762e18a8a8c2f 0x1aaa2fec5fd0fed 0x170c405461f8002 0x29e2e180a68c5b)))) (q (q (q (w 0x29f21f3c5c307cd 0x170c0ab462f8b86 0x18d62e18c3e82af 0xb720a1c1430fed) (w 0x413342dd8002 0x47e000811e84cf 0x8ea078c00101e1 0x41da423b8002)) (q (w 0x10660008418876b 0xe9a1a5c34b0fed 0x170c19c43a78b86 0x2962e180a48673) (w 0x11fa19ec33d0fed 0x170c557447f8002 0x121600084848c6f 0x1202073c00101cd))) (q (q (w 0x41a044818002 0xd4e1a987f68683 0x78a204c0010811 0x421341e38b86) (w 0x19160008c02884f 0x1fda1c5c0010715 0x170c29245058a0a 0xece00083b28a4b)) (q (w 0x1fda267c001099d 0x401844f789ee 0x170c31d40318b86 0x191e32587f68c77) (w 0x1fda1d4c0010751 0x42c442e185c2 0x192660587f68b13 0x3e20f7c5c303dd))))) (q (q (q (q (w 0x424640f98b86 0x34e00080d2891b 0x80a000c0010385 0x170c14a41c38b86) (w 0x54642481508407 0x4a40da8165006d 0x9b406380c1000e 0x3f42368208818f)) (q (w 0x6d614c88e30f2e 0x93406380c1061d 0x31e14c8acf0c56 0x20aa104c09706c9) (w 0xc0c3f6429599c6 0xc6c23e43038fe2 0xd96038877a861f 0x1ae257806b0641))) (q (q (w 0xe14293805b1329 0x1fd411885ab02c2 0x5d410887f30ff6 0x1574155405b82ee) (w 0x11f609884af0572 0xe141c88b2f0fd1 0x58c63c87ef09a2 0x1c2445d847d0f82)) (q (w 0xc8412e87110ef6 0x8943ca855d80e2 0x1fcc3fd87ed00b6 0x104c2a2837480b7) (w 0x564071823d066e 0x30921bac09501ee 0xdd43fa823105d2 0x5dc02d80950fd2)))) (q (q (q (w 0x8443f987fb02ea 0x88410e817880b7 0x1fd411183748443 0x1fcc04a87e91462) (w 0x15743f642e98422 0x16c110879505d2 0x3c202dc7f30ff6 0xb843f687f50af2)) (q (w 0x9a411e893702b2 0x1fa42c988b504d6 0x71402c817b1262 0x3dc02d820b041a) (w 0x22c3f987fb01c6 0x1fb403587c080b7 0x4ac0a0813b0fd2 0x1fec02d88f510e2))) (q (q (w 0x2de427a405b8fe6 0x133c3f7420b8016 0x31e40b1879505c3 0x1dec23e87c102c2) (w 0x22ec190870900e2 0x14043f742e984ba 0xdbc18983910946 0x10fc3ca82cd06e2)) (q (w 0xfa412f806d0886 0xba43f6813f1636 0x1fa419086ed0416 0x1fcc02d894b0412) (w 0x1794087405b8ff6 0x1fe43f787ad09fe 0xbc4f48a0e8417 0x81404f802b0a5a))))))) (q (q (q (q (q (q (w 0x151452188990422 0x1f040af87ad0416 0x2504470859f06d2 0x1a3434388ff0e02) (w 0x1c6c38887130fea 0x1fbc1e6839108ba 0x31e403682090fd2 0xb340ae80850f2a)) (q (w 0x8f421f84450886 0x9dc3e0402b821e 0x43c015816308ca 0x1d8a015c7fb087e) (w 0x58c170402f8baa 0xfac11e802f0f82 0x31e43ca802b078a 0x1fa43fd815d010a))) (q (q (w 0x4643f7402b8412 0x1b343fc88b10cea 0x10fc3b1853f088a 0x43c06687c1047a) (w 0x18e43f6802b0272 0xea015c94b0ff6 0xc340de8125015e 0x28cc10680290a5e)) (q (w 0x2c5bc819b05da 0x17ca014c94b0056 0x4ac09d87c10572 0x1d8c4d6402b91ea) (w 0x1fa2017c7fb0f82 0x134422283910ab6 0x18e43f68c790232 0x5840b187950fde)))) (q (q (q (w 0x22ec00287fb005e 0x9ac35e86b71162 0x1fec11e802b01c6 0x43c014846702f6) (w 0x133c3f4402980b6 0xbe2cf87c08057 0x2a01dc13b11e9 0x239a02dcb8911ea)) (q (w 0x24c4005809f80b2 0x3e41e140af812e 0xcd419985a50162 0x2c041a880af054a) (w 0x14173893110e2 0x1f6a045c08b0012 0x2cba07cc93101e2 0x3c410687db0da2))) (q (q (w 0x15dc0ba80f90346 0x1f7a07cc7e1000a 0x1f6c1aa8239095a 0x4c407c87eb01e2) (w 0x15dc3ee87bf0fc2 0x4842858c6c81f3 0x2054225881e8233 0x158428587f0824b)) (q (w 0x7142bb8121130a 0x6f60ab889e8337 0x166425182c907e1 0x7a42b686330cee) (w 0x1fca102c0550012 0x30f20cdc56d0336 0x10dc52a85b112a6 0x320c30e820d0b5e))))) (q (q (q (q (w 0x2419b81991156 0x15b40f481d900a2 0x82e2b687f28413 0x154212fc6af0999) (w 0x1fe2100cb570402 0x24f43ec823d12ca 0xf1410087fb0b26 0x165410284a30412)) (q (w 0xcdc2b78c4f0cee 0x7a40ec80550336 0x3c43f4419b8ada 0x7142bb87ed01e3) (w 0x66e0cd86330416 0x76a06cc0d902a9 0x66e0f4856d0336 0x66e0cd81590fd9))) (q (q (w 0x7142bb80f10fe5 0xd4a078c19b0ada 0xd620cdc34b0a26 0x7a42b685990742) (w 0x237c55f420181e2 0x1fbc256844b076a 0x1bfa102c7f90f82 0x9fc55f80f918f6)) (q (w 0x81405f8c1f088a 0x1b543f580d90fda 0xd8c0e289310332 0x1944329863309c6) (w 0x12c02a80090c9a 0xe0c16684710a06 0x2f3c0bd8bf300a2 0x76c0788c4b0da2)))) (q (q (q (w 0x15b40f4820103b2 0xb345e7817b089e 0x14462583830da2 0x138c0ed81d917e6) (w 0x3c40f4856d0402 0x165c1ad835880a3 0x15b40f480f100a2 0x20ac5cc87d280a3)) (q (w 0x36629a8be880ab 0xc8207cc17508b1 0x8f405241758dfa 0x33543ec41d98fb2) (w 0x19120f4c7f10fe6 0x59c49b4201847a 0x5d60ba8abc840b 0xb02104c7110771))) (q (q (w 0x123c32d420b83d6 0x2f1c15e830d060e 0x9de0bb85110b22 0x17fc08b8431175d) (w 0xaf42c884d50cb6 0x20944e58822854b 0x80c26685b30d5e 0xe14108821f0fae)) (q (w 0x111430d84310dc2 0x196c2ff817304c6 0x6f2101c59109c6 0x8f401842c18b4a) (w 0xc61b182c10fd6 0x5cc453821f18a9 0x1f5c59c865c8583 0x6f410f85330fd6)))))) (q (q (q (q (q (w 0x16f42db8773127a 0xb04018859316ca 0xcdc10180bf06c6 0x196c31885e30bfe) (w 0xaf42c884e304c6 0x2832018c2a50c66 0x6f6018859116ca 0x1c7416685690fd5)) (q (w 0x205441288230aca 0x18c409085cb0dd6 0x2fc26b84a509c6 0x80c32789548407) (w 0xa9431981bd070a 0x23540e141bd8062 0x11ec3f58593082e 0x13640de84451486))) (q (q (w 0x138c1528031094a 0x18c413b40318c66 0x286c2a341bd8062 0x16443188337141a) (w 0x145c4d086708387 0x80e21f80e3047a 0x178c1e7823d01cd 0x164415e81c30cb6)) (q (w 0x1faa13bc6330fda 0x101c0de82770406 0x196c018817705fa 0x6f62c882bd0386) (w 0x1fc20e1c3cf01cd 0x133435787f31396 0x2c5c16a87d70422 0x138c0188631037a)))) (q (q (q (w 0x7042f7843e8063 0x70409441bd944a 0x28cc0de83af0186 0x1fba094c0f71342) (w 0xe1409484450b66 0x164416a85bd0b72 0x5cc131829f0c66 0x1fba094c4e302ee)) (q (w 0x212c21e8aef0812 0x27f20dec4dd088a 0xebc0618497173e 0x6f44d08441080a) (w 0x4a40f5865b09ba 0x59c0b280f70bea 0x138c01886330b22 0x98c0bb829f0c62))) (q (q (w 0xa3420b40c382e6 0x15602a881e8253 0x2c54094844b083a 0x97435f87030fde) (w 0x18cc0b387eb099a 0x4a606184e30062 0x60c3f68cd102e1 0x7340fd84250356)) (q (w 0x334409687c68357 0x69c33d81710cda 0x1cc0ae80e304d6 0x1e540d5806d007e) (w 0x94c0b286af0d7e 0x19142e9812b099a 0xa543e9403f847a 0xe14039c5cb091a))))) (q (q (q (q (w 0xfc3eb821f0b7a 0x1fbc3f980c30fd6 0x16440ee812902ce 0x18c427180310c66) (w 0x1f040988200807f 0x30e10f87d70fda 0x14c416685650fd9 0x24dc19b8b4302f6)) (q (w 0xe1426686bf04c6 0x1fa41d589928253 0x30c16a85bd0252 0x138c01886330b22) (w 0x18c43f9803f0c62 0x30e0e88c70807f 0xd8c09089850605 0x186c425865a8253))) (q (q (w 0x79c0e28129017e 0xb0431981730266 0x18c42718337007e 0x16e42de8b9104c6) (w 0x1dcc66a41298b22 0x1f5c1008593176a 0x18cc2dc85330252 0xcdc01f82c10062)) (q (w 0x98c2c8863109c6 0x6142ee41299722 0x1f5c10081cd176a 0x18cc0948211043e) (w 0xcdc01f82c10062 0x98c2c8863109c6 0xcbc3f640319722 0x1fa450e8520807f)))) (q (q (q (w 0x163c1d085bc8253 0x6ae1e782d8834f 0x1ed43d984ad06e5 0xbcc3cd41bd8f52) (w 0x255413081788383 0x79e111821f1996 0x1fe206dc0db0641 0x2e2c56541bf837e)) (q (w 0x24543fd41eb9402 0x26625780988407 0x17cc1aa864101cd 0x26aa129c23d079e) (w 0x15e408c426186ca 0x49e093829c84ef 0x172a14ac38503ad 0x42c31d429d870a))) (q (q (w 0xa960858612853f 0xb2a15ec63907e9 0xd4419b831d07c2 0x74298897b033a) (w 0xb5630e8c3c8583 0xf1407180db0fd5 0x1fe216cc439059a 0xcfa170c7ef091a)) (q (w 0x83a174c383021e 0x22c62742ed88ea 0x153402c833715f2 0x10e41ed800b034a) (w 0x25c05480c9020e 0x18e4011896c8117 0x25c0b3810d169e 0x22e064808b07ea))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a179c749057d 0x9410781a50ae6 0x59c0868b4f0046 0x25c04583dd07c2) (w 0xba2045c0a90192 0xe7c0b3815b169e 0x9405483e107ba 0xf740648167021a)) (q (w 0x1c417940978152 0x3240868b37097e 0xcd400542e9866e 0xfd408384390706) (w 0x56c04b80c90c72 0xb0425f82be85e7 0x3241fa80250046 0xba408380710e92))) (q (q (w 0xe941c2816705e6 0x100c2a484070756 0x25c04587d70152 0x25e06487828117) (w 0x22c21c815b0701 0xafc0ce8096857f 0x12545c2408b8116 0x22c08480c90a0e)) (q (w 0x100c1f88158812f 0x424064809715ee 0x1fc3fc40978116 0x4243f5407f8f5a) (w 0xaf615e810e857f 0x80c3fd8c7910c1 0x58c1fa87ed09c6 0xaea160c7f50fe6)))) (q (q (q (w 0x1fd4160848317ea 0xe143eb85490fe6 0x84404f42bb8756 0x25403e82c112ba) (w 0xaf415d800b03ea 0x25c1c283ab02b6 0x32404581050212 0x25e46b82088117)) (q (w 0x27e1dc88df0851 0x1fb42718c370751 0xf14189833307ea 0xe14166809e8413) (w 0x1134104837f0706 0x38c4b0808d0f5a 0x42407a80c9078a 0x38c06d409f857e))) (q (q (w 0x22c04f87ee8413 0xaee04587ee813f 0x10ac04bc385012d 0x1fac08687b1033a) (w 0x22c06483c501c6 0x126c19f42bd813e 0x2fc33787fa857f 0xccc1c287ed0b02)) (q (w 0x10d421c894b0702 0x239415d8313078a 0x672160c0c906c6 0x43422689f3012e) (w 0x1eb43ec82c10fd6 0xaec04f80c9078a 0x3241fa810e812f 0x41c1ab419d8662))))) (q (q (q (q (w 0x32419c84e28583 0x9fc49b866f0ff6 0xf1407182690fda 0x9a40c287f084d3) (w 0x9a62c988b50fb2 0x27c1348af90fad 0x9a6160808d020e 0x2cdc1848ca5015d)) (q (w 0x9a44fd824314e6 0x41c04f808b0192 0xcd41958059086a 0xaec18982c10666) (w 0x2d3c15f40af812e 0xfba083c09f015e 0xaf2121c2c9064e 0x74c1638407097e))) (q (q (w 0xcc457383f507de 0x24c0128243020e 0x25c057810d0046 0x8e04f80c90576) (w 0x25e01180f70339 0x1f24279814300e5 0xb3421589bb053a 0xc8406d87ef0dfa)) (q (w 0x38c0af811d078a 0x90c1fa87eb0116 0x25c064802301ee 0x1cc199800a80e7) (w 0x8e01180c901e6 0x8c16c815b0705 0x43c28982f08047 0x19b41588c8c80e7)))) (q (q (q (w 0x8f4097812d0ba6 0x22e0be81830402 0x336a04bc0ed0511 0x290c04fc9b30046) (w 0x10f2064ca93015f 0x119404f40ed9436 0x41e29588c481e7 0x9e2086c1e50a0d)) (q (w 0x43c282414381ea 0x67632b850682b7 0x145c0ba85e3147d 0x138c3fd41d381ce) (w 0x1564056811e83cb 0x78e0f187ea8487 0x2e82040c08102b9 0x4e4004800702c2))) (q (q (w 0x1e4336426981fe 0x1844251407980f6 0xa260af84e680f7 0x11fc24283910381) (w 0xaee22683b88383 0x309c39c42bd8722 0xb060cc8648857f 0xa2163c3ab0615)) (q (w 0x18ec3eb402984c6 0xba6317823085b3 0xbc66148293140d 0xbce199800512b9) (w 0x68a17ec2750fdd 0x17cc3ec41a382e6 0xc264258ba4860f 0xc2e25180230f85)))))) (q (q (q (q (q (w 0xdfa186c333097a 0x2a6199830d0152 0x1f0c0118b3d0945 0xb82186c0a90666) (w 0x4743f582f31996 0x2a43e1816f01ee 0xdfc4b78309070a 0xccc186884d098e)) (q (w 0x1fba054c3330616 0x128c252837f053a 0xccc3e181690046 0x2a60a0808d0152) (w 0x18ac15f853319cd 0x50650f836e823b 0xbce20f8a1f1241 0x10840078619045d))) (q (q (w 0x146c253400f81de 0x3be03885dd0e92 0x76087801d0c75 0xc261068a5104f5) (w 0x2e1c1848b93110d 0x4140cb801d000a 0x42e0858ae8803b 0xaa2185c31f1555)) (q (w 0x1fca154c2a70086 0x68c4b6430d839a 0x15dc08c41a383b6 0xc7e28d85cc863b) (w 0xc9e1a68a4312a9 0xcbe2a283e714e1 0x105a198c3bd1655 0xc3c1564335888a)))) (q (q (q (w 0x13843ff8b14855b 0x110431b8442861f 0xd2e4b687d68673 0x83410781b919a5) (w 0x83610185f28373 0xb2a107c445013d 0x16f435943578986 0x31943eb43598422)) (q (w 0x1fe40d687fa86b7 0x13e403943658f82 0x1f5a1b7c3dd06d3 0x2dbc3f740898112) (w 0x8943eb43718a6a 0x1e603c867a844b 0x1fa41df814108b9 0x50619086ed0fde))) (q (q (w 0xdce22084330885 0x178c32c84d3107d 0x10fa1bac2af094a 0x180a1c1c3e90202) (w 0x171a1cfc5b308ee 0x47a008c0110026 0x1f5a009c043008a 0x1a6c0f04043843e)) (q (w 0x1bf455f82f90356 0x11619084170b66 0x1f5a0d5caf30fad 0xe642d941e18776) (w 0x6e60dc8b2a843f 0x6e217cc29908c1 0x1faa0dcc1990662 0x1b4212420f841e))))) (q (q (q (q (w 0xcc6298838102f6 0x112c1ccc09f0fd5 0xb9c08343a5888a 0x6e43eb4107813e) (w 0xe1c25984d08373 0xb5616a87d6870f 0xea648c805912d9 0xd3e1a787150c31)) (q (w 0x13a436e84530715 0xafc005438b870e 0x160c3eb42bf8332 0xee614f8016875f) (w 0x18340bd827f05e5 0xa7c4db86170c22 0xbb617687d685e7 0x1b7c22984570b09))) (q (q (w 0x1c43bd84ab03ae 0x7242bf85608777 0x1fac1dc81d8877b 0x1c4420b83b50c1e) (w 0x8fc00143b980e2 0xb0e16187d6847f 0x8e21e1cc750fad 0xf361d58b550eae)) (q (w 0x5e21f0c29312cd 0x16f206ac0d51976 0x18d421f43e780a2 0xc9e1a683271486) (w 0x2b2a1a6c4a50945 0xa5c30343eb88d2 0x27c22f82ea87df 0x5ec544860285d7)))) (q (q (q (w 0x2a4586800a87e3 0x17244e9834287eb 0xf141a641fd83fa 0x87e22b821e869b) (w 0xace11b82b30ba5 0x83a201c4a50b95 0xc844588417076a 0x10162bb865a841f)) (q (w 0x1012069c0d312e9 0x122407385630bc6 0x9744c784a5090e 0x272c04d861e81cf) (w 0x17941dd409b839a 0x1016225845c8777 0x143438f8c69061d 0x173415b83c50fd6))) (q (q (w 0x179400089650386 0x133435f823d0a32 0x2ef2000c593127a 0x1e421240d381a6) (w 0x22c15882b5025a 0x1abc11e85d30402 0x12d43024079899a 0xf1405d41c38af2)) (q (w 0xfe412884d28563 0x1c43bd84b50572 0x464108894284a3 0xae60e689cb19aa) (w 0x17945a1831f0835 0xc7e087830f847a 0x10ea1c4c3890f49 0x7543eb43f9956a))))))) (q (q (q (q (q (q (w 0x65e0cb87d683ab 0x1f5a048c0910fad 0x7d411542238446 0x6660cc87d68457) (w 0x1f5a042c0850fad 0x8743eb4207840e 0x101e0fa86da843b 0x251a0e8c1d10fad)) (q (w 0x6943eb441b83ea 0x107623387d6834b 0x1e3a1ebc3d70fad 0x7d42d6441f83ea) (w 0xc8e0fa83228843 0x1f5a214c1f50b69 0x2e1c3eb442b962e 0x10ce5e087d68863))) (q (q (w 0x1f5a21acbcf0fad 0x28a43eb443791f2 0x10ee57687d68873 0x1f5a21ecb010fad) (w 0x24643eb40b38166 0xfb61f687d68887 0x315222bcbd70fad 0x32c43eb445983ea)) (q (w 0x119e64587d688c3 0x1f5a234c1f50c11 0x23d43eb447799e2 0x121e53b87d68907) (w 0x2f6a244c1f50e95 0xe543eb449583ea 0x6460c887d6872b 0x118a12dc25b0fad)))) (q (q (q (w 0x7d4024446383ea 0xf461e887d68093 0x1f5a099c1330fad 0xde43eb408f811e) (w 0x125e63887d686f3 0x1f5a1c7c38f0fad 0xdac3eb44a59892 0x25604a87d686d7)) (q (w 0x1f5a253c1f50a51 0xd7c3eb44918922 0x9160fa824486bf 0x5420f7c1ef0fad) (w 0x16c3eb415183ea 0x79e0f387d680b7 0x1f5a110c2210fad 0xa43eb40c38186))) (q (q (w 0xee01d87d68053 0x1f5a256cb270fad 0x7d413444af95f6 0x9a616087d683eb) (w 0x1f5a160c2e90fad 0xc243eb42e985f2 0x68e0d187d685f3 0x1f5a00ec01d0fad)) (q (w 0xfbc3eb40d581aa 0xbce17987d68613 0x1f5a1dcc3b90fad 0xafc3eb43a98752) (w 0xa7e14f87d6857f 0x74a046c08d1859 0x2a0431341d3879e 0xadc4d543ef8a96))))) (q (q (q (q (w 0x11341cc40e981d2 0xb341f842b7888a 0xfc662187948733 0x1fb45b58ba908b6) (w 0x1fb2259c7fb012a 0x18e455684b5852a 0x25f42918795059a 0x1c438884b3030a)) (q (w 0x2b3429a874f10da 0x1fc43f787f50ff6 0x31ac18744bd8c62 0x24f4258849d021e) (w 0x2b143a7876d0d7e 0x1c42668593043e 0xefc3fd8535159a 0x18c43f887ef0fea))) (q (q (w 0x2daa10fc7f9097a 0x1db418f430f82b2 0x24f426686bf00e2 0x26b218fc7fb0b26) (w 0x2daa1ddc5590776 0xeec087449d8c72 0x1fec3f7821f0b3a 0xc7a10fc7f90c62)) (q (w 0x98c10f87f1040a 0x15dc07642058c62 0x81610287f881db 0xf3c01f89f30859) (w 0x290c53d82ca843f 0x33743e0431f8b4e 0x167c258cba90777 0x1fbc3fa87fb0fda)))) (q (q (q (w 0x1dec38886310c72 0x1c24266868700e2 0x58c01744bd8642 0x1fec017c6390fda) (w 0x1c2401784bc8987 0x18c43fd87f505be 0x133434380710ef6 0xb7e29b886a805f)) (q (w 0x1fec1df81d70fd9 0xbe017810e898f 0x78408d808f04b5 0x11143e0838502be) (w 0x1fec5b5859f03ae 0x26a404a87ed0c62 0x10b43e044cf84c6 0x9ac2cf811309ab))) (q (q (w 0x1fec5b587ed1686 0x133c3188639030a 0xbc3f887ef047a 0x1a1c35f80710ef6) (w 0x8141908709099a 0x119c2de402f821e 0x44e2c583a10652 0x58c101803f0be5)) (q (w 0xbc102c6310c72 0xac1dd402f821e 0x1fb43fd84ab0b3e 0x1a1c038877b0fde) (w 0x119e1908709099a 0x43c01786390c62 0x130e31884c2805f 0xc843bd86870e12)))))) (q (q (q (q (q (w 0xbc267c071099a 0x112c022402f821e 0x135e3fc87ef0fda 0x11742eb845b09a9) (w 0x1fd41df87e90fda 0x1fa226cc7f90fde 0x1fe43f787f5080a 0x1fac2aa8c2a880b)) (q (w 0x10740f7849689bb 0x26b202bc05703aa 0x156431887fb0002 0x608787f9005e) (w 0x7be23d83ef0c55 0x1fba09fc13f086d 0x107631883ef898e 0x1fec3f6821f04a5))) (q (q (w 0x1d8c258421f8fde 0x1a1c3fd87f50fda 0x8f403884cd0e22 0x87a129c6310fde) (w 0x18e431883210dfa 0x12f400080c90fd6 0x87c3f5447b805e 0xa6c08d421f8052)) (q (w 0x111418a8ccb02f2 0x1fb40eb86df070a 0x98c36785450fde 0x12f431c8001005e) (w 0x94e31c82528537 0x307a18ac6390839 0x264428a8305024e 0x15145a38b8f044e)))) (q (q (q (w 0x4131847b04a6 0x5cc0bb8631005e 0x1faa000c2050536 0x4087402f88ca) (w 0x24dc05883d68003 0x5ec07b8111086a 0x2c5413584930346 0x10dc071838d004a)) (q (w 0x71423a82dd0256 0x98c4d486330922 0x8f400084cd0d7e 0x178c22282b0824f) (w 0x7641d3870d0ba2 0x13643fa87e9015a 0x24f403887110fde 0x98c09386330b26))) (q (q (w 0x8320b9c23d0002 0x32020bbc12b027a 0x2a421b834b01c6 0xd32102c0011352) (w 0x1a0c45485d10626 0x1fd43f487f3015a 0x1c438887ef0ff6 0x9744c78593127a)) (q (w 0x133435f8177040a 0x8360b9823d0002 0x2cf40aa805f01b9 0x1640258cad125e) (w 0x68c0bd81010222 0x38c012826b0926 0x80c21b815f02c2 0xb74153812b055e))))) (q (q (q (q (w 0x26a424881c508ea 0x133434386bf04c6 0x8340b9823d0002 0x960b9820d07de) (w 0x133435f81770409 0xb7a080c633047a 0x28c418b89cf0432 0x1a0c2f585e90726)) (q (w 0x2b40ec8795077a 0x1fec3fa87e90fe6 0x5a412e898f0fe2 0x413186330202) (w 0x169c45b4101804a 0x173441b85e30fd6 0x4442f287f88223 0x1fb43f980ad03b2))) (q (q (w 0x164c49e87f10ff6 0x940008263024e 0x2ea088c23d0202 0xb3c43540bb88ca) (w 0x1fe4479853d0bce 0x15ec1e283fb0176 0xe9c2e885e30afa 0x1fcc05681d9076e)) (q (w 0x98c3f887f50fd2 0x164c49e823d0ee6 0x44408080250002 0x6a40c48956804b) (w 0x17ac2e3851f07a6 0x1d341de830b0ba2 0x1fa43f980ad03b2 0x1dcc13187f10ff6)))) (q (q (q (w 0x24f411e825d131e 0x16845de41018b26 0x1fcc05681e91396 0x1abc13187f10fea) (w 0x263c2c98773099a 0x96012800104ba 0x2540db84d70fd5 0x2a088c51906c6)) (q (w 0xe0c46780f70906 0x111422d846f0f5a 0x101426c870d0fd6 0x1fd43f781110fd2) (w 0x3de3fc80710e22 0x59c3f5814d0825 0xf141fc4111836e 0xe4c1b384e5059a))) (q (q (w 0x18cc3ca831b0262 0x58c0b487c117ea 0x49e3f487f50fe6 0x1372098c03f03c5) (w 0x1fe407b8111024e 0x8f4012833704c6 0x419087090dda 0x111404481a081ef)) (q (w 0x532044c09f05d6 0xf3c0e98b9916fe 0x2243f580950fda 0x1c4411e8263148a) (w 0x1fbc190870900e2 0xbec2b28bf48113 0x146407d82da8223 0x3c0e98bf481f7)))))))) (q (q (q (q (q (q (q (w 0x444474869b01f6 0x1c3445483fd069e 0x1fbc04487e9077e 0x1c43a48711047a) (w 0x3e3fa83210dda 0x1fb4044c14d03a5 0x3cc3f5809502ce 0x15a207dc23d04c6)) (q (w 0x2f345fa86330aea 0x230c283838502d2 0x3ec3f48a1908ca 0x59c04440fb801e) (w 0x3c07d87eb17ea 0x9419b826301ee 0x3e00087f3047a 0xefc0af82bb0f59))) (q (q (w 0x1fac0e180950f82 0xa43f987ef043e 0x3c01287fb0fea 0x1bf4038877b0e22) (w 0x80a044c0010642 0x1fe40df8555085a 0x141a07bc00f0002 0x14cc0628a470b76)) (q (w 0x1fa43ca8393139e 0x3dc627809502d2 0x1fd401487f30fd6 0x9400083370ff6) (w 0x3e044823d001e 0x105c0a482b707e1 0x1c4431987ed01ce 0x2263f987f500e2)))) (q (q (q (w 0x51c25d857b1609 0x22a408883fd01ce 0x2243f483bf0e1a 0x1c438880250fde) (w 0x1fd431e825d131e 0x174c1578201039a 0x3c11e80010fe6 0x58c319803e804b)) (q (w 0x1fcc10080250113 0x20a012c001001e 0x20e3fa8795073a 0x1c43a487ef02c2) (w 0x8f426686870496 0x43f980250ff6 0x1a1c1258163001e 0x8f4000800f099a))) (q (q (w 0x96271800f804a 0xfdc20b83ff0be1 0xb9c1a880ae818b 0x1fbc25987f8815f) (w 0x14d44ff87e881cf 0x1fec3f787f901ce 0x1d243fa87f30fe2 0x401280710e22)) (q (w 0x2541d28b6a81cf 0x39c01287ef0ff2 0x101401487ea81ef 0x39e01280e701ee) (w 0xdc42b18313084d 0x1fe429a8579139e 0x1abc3a487f10ff6 0x263c2c98773099a))))) (q (q (q (q (w 0x1fcc0e687f504ba 0x39c000802500e2 0x1fe427b80e881ef 0x1fcc07b85190ff6) (w 0x1d243bd898f0fea 0x39c3f7807104ba 0x39e0008025001e 0x2543f681610f0d)) (q (w 0x3a40ac83ee81d3 0x1c443bd81c30f82 0x1fcc3fa800f00e2 0x1fbc01287fb0002) (w 0x1b643b280c481d3 0x85410981710d2e 0x1a1c0778717046a 0x1c42668ae50e92))) (q (q (w 0x39c305800f0fe2 0x943fd85790fde 0x1fcc07481cd0fea 0x13dc06240ef8002) (w 0x143c11a86d70eca 0x7342668ae50d0e 0x182c00780ef0a32 0x43f987f501ce)) (q (w 0x3a43f780250ff6 0x1fb423e8c08818b 0x314007815901cf 0x1c43bd87fb0fe6) (w 0xc8438484cd0d0e 0xe641b0400f8002 0x1eb449b809708a2 0x94007409782ce)))) (q (q (q (w 0x9604a80e6801f 0x594257893717cd 0x3c0008263044a 0x72415a82a6818b) (w 0x57c10d87c101d3 0x2d0c49b82870506 0x98c10884af02f6 0x1fe400087f30b3a)) (q (w 0x1a1c35f823d001e 0x26a4256843681df 0x172c319828c81ef 0x3dc07dc7e90722) (w 0x2d0c58a817b01c6 0x44600084cd0d7e 0x254146820f0771 0x1e543fc811101f6))) (q (q (w 0x426686bf018a 0x1fa207dc00f0062 0x38c0bd858901ee 0x1eb42098b4308b6) (w 0x1e5407d815f126e 0x98c26686bf018a 0x3c3fc80010062 0x3ee27187ef047a)) (q (w 0x1b433d802d0139 0x7140e784230cda 0xb7427582b50296 0x18cc3f6803f0be6) (w 0x88c3f48179049e 0x5ec3e084af01ee 0x38c0b1801501ca 0x3143ca84131686)))))) (q (q (q (q (q (w 0x1a2c35f80ef0e12 0xc403884cd0642 0x98c49b823d0fe6 0x3c07d81670f5a) (w 0x2dfa00ac4e30002 0xae43f8820f028e 0x1dcc26686af0ff2 0x8f42e982010b26)) (q (w 0x43f98015001e 0x1fa403c8b7e805b 0x133435f8265005a 0x1fcc00a823d0ff2) (w 0x14cc296402d8002 0x5ec0c286030fe2 0x24dc3d68b4308b6 0x1fe41318337005a))) (q (q (w 0x400a84cd0d7e 0x1f02016c7ef09c6 0x1afc5a181630116 0x24dc2718079899a) (w 0x1fcc00a802d02ce 0xd7200ac00104c6 0x640d981ef1486 0x129c22c82450b1e)) (q (w 0xd2a00cc5450a5a 0x3dc01d87eb135e 0x2c540bd80e3029a 0x57c00082631686) (w 0x4c05c8136805b 0x72412182dd0916 0x1d843b286930d2e 0xb414082851912)))) (q (q (q (w 0x18f40a2815f0f5a 0x1fcc26686bf0c16 0x405685d1078a 0x542c9893d047a) (w 0x19b43b08c888027 0x1fa40bc830b049e 0x2dc25780f70446 0x2c540bd818901c6)) (q (w 0x182c018863d1686 0x9744c784cd0d7e 0x8f42e880010fe6 0x540078593127a) (w 0x1d940748696805b 0xb412a81af1912 0x1fc405680130f82 0x18f400087f3014a))) (q (q (w 0x1dcc26686870c16 0x542c9893d047a 0x9fc60f401389c6 0x5e40bd86011686) (w 0xc419b81910a5a 0x400984e30a8a 0x5400784cd0d7e 0x7340c280d28027)) (q (w 0x1dcc3f987f1015a 0xb62c9825d131e 0x138c009863d0002 0xc465080188063) (w 0x3c00082630026 0x38c07b4013802a 0x45a18b1502f6 0x1fe463780a4802b))))) (q (q (q (q (w 0x4009823d0033 0x2dc18589568063 0x2c543f481890302 0x1fec1de80151686) (w 0x5600080130fe6 0xc1c15480b90cf1 0x1152045c23d04c6 0x190420b84d1068a)) (q (w 0x1cb42a181890116 0xa3c0b8868f0cfa 0xef42e88015035e 0x1fc405687fb0bd6) (w 0x16743f987ef014a 0x1a1c35f80710e22 0x9744c78773099a 0x164c49e823d0c16))) (q (q (w 0x400780130062 0x174c31f8bbc802b 0x1fcc05280ad005a 0xb611e825d131e) (w 0x1faa00ac001002a 0x7642f180bb0202 0x641e2802504c6 0x2b43fd823d0ba2)) (q (w 0x1c43bd80150fe6 0xc8438484cd0d0e 0x40098593127a 0x54000802c802b) (w 0x960218a40802b 0xb60f083e70265 0x1352018c01502b1 0x2dac3f6845b08fa)))) (q (q (q (w 0x540ac808b8ff6 0x133434380710ef6 0x43f983210e12 0x23c015409d8026) (w 0x89408d81790f2a 0x784016815f0086 0x111423e83850f82 0x13dc5b587ed0b96)) (q (w 0x1fec04e87f902b2 0x5413187f30fde 0x133434380710ef6 0x400983210e12) (w 0xc40734015801e 0x1dec26686870fe6 0xc8438487fb00e2 0x5600a80010026))) (q (q (w 0x75c585809b0775 0x1a1c35780310fda 0x43f98015099a 0x1fbc00987fb0fe2) (w 0x23e01f83b2805b 0xb40b180310406 0x5400080130fe6 0x21143be87e8802b)) (q (w 0xb8404583b5012a 0x1c43bd87110fde 0xc8438484cd0d0e 0x1fac04b802d8ff2) (w 0x1afc00a87f90052 0x1fcc19086fd099a 0xc613180010026 0x29741f982ff0a81))))))) (q (q (w 0x1cc41c587e9074a 0x179413283410cfa 0x1464007859d047a 0x1dec3b68711002a) (w 0x73411a86bf00e2 0x4c3fd84cd0d0e 0x5427b820e8117 0xf6405c84ea812f)) (q (w 0x12ac229844b0676 0x13a40ac87ed16d6 0x22c04b87e9070e 0xc8438480710e22) (w 0x45c0130ff6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925175),(1,224851335921670),(7,1966135),(8,517972787932028935),(9,2072631),(10,1884215),(11,1035928528602734689),(12,9298276034515498328114),(13,9187564045425673248975),(14,129204898291758),(15,963884131992879242),(16,76473745654671270729228504),(17,14161666199),(18,9187564032779745599534),(20,1135034114119229486),(21,113256207974417),(22,9298276029009685569582),(23,136904298930262),(24,16643448878),(25,104580053358461655569883162),(26,1117019163707097185),(29,86321730248750),(31,14631010331),(33,132503030833198),(34,34760380886610823061626958),(36,8486430116044812189743),(39,1035945575932190859),(40,1941675),(41,128655276974126),(42,104581233990652157318070354),(43,8670902044987835179054),(45,968358592347521070),(46,139094328467531),(47,131953543487632),(48,66497856833785376934101131),(50,9334975834338937225364),(51,9335174030109829619916),(53,4612167953620597448730),(56,413),(57,1099004767009914994),(58,1139543212782157992),(60,8301552805954076467247),(61,544759813427500077683198574707),(62,15503646766),(63,1116976276310638614),(64,84672462856327),(65,111230030490288337657274415),(66,9731956782),(68,16980385819),(69,544994385293926447),(70,1058472370632253579),(71,981870487854874671),(72,9597673518),(74,14698537006),(76,104576695600647841765367834),(79,127008090284239),(80,114363102052491),(81,9298280541963484111028),(83,100616455118963),(84,14698537099),(85,13893034119),(86,128658296430691),(87,1121523315238363278),(89,62871780364720491245666350),(94,1360215733547950094),(95,1139547611097399374),(97,932341891499909166),(99,5132066189152183310392660258373747),(100,1121528813870309583),(103,11142914363603156328462),(106,8670793972341076508718),(107,65289853396423623583121544),(108,108203325485551235583762470),(109,47834259308566),(111,616564870211051010642616639692),(112,563013732679901244),(118,9150670554527931359341),(120,15906488491),(121,1121523315909517519),(123,1053956123399471150),(124,9335174029561080242357),(131,1058472921126330575),(133,968387731620216967),(134,76473192207307014848250063),(135,1925234),(137,8892389115898166353966),(138,777444480587853061658354204678),(139,132506252378321),(140,517973337956999210),(142,7261719197535645616398669905223783),(143,58830449360938),(144,424),(145,108208048162776981355307078),(146,9150593986729276547159),(148,70730646931632093450600495),(152,8634058128876406800499),(159,986402127915147310),(160,72543814286609952011067406),(161,136901480038553),(166,100065759387671),(167,9335065929974877135021),(168,11142482000992471924750),(169,41875347378572601912400875694977147014),(171,569518312498392242719450267763),(172,1794162),(173,968387731620257906),(182,9335174021313803460781),(186,517963990832963606),(191,31131758528153741401669642),(197,727942899128487870845396770822),(198,6125540256393235927987932551790632),(199,100616656707630),(203,100616522227758),(204,127005875298350),(205,75264524655616365983866994),(206,9335156013512968044752),(207,614091105900306089425457766568),(210,113813011087406),(211,1139543210769096880),(213,1085462629361762350),(214,563016481593065501),(218,136903627563161),(220,1040432129304018990),(221,33853797224871843798065196),(222,67707889381480483619790872),(223,9298276037814301646908),(224,41875225656876670220566574954529349711),(225,14020088508102268952605),(232,95119232557102),(234,129204093018158),(235,68725987041360),(239,172630640795674),(240,1121528812326428718),(241,8634058128876406464538),(242,1015922),(243,9187564043225642967086),(245,623997044324473768516387455091),(246,91282754871981364071415822),(248,1121528813870096557),(250,927842139089559599),(251,3288653839),(254,61151262878699353175269125449089949710),(257,16912711741),(259,94019452526638),(260,83018967040070),(261,138551150149809),(267,13208949747138566045766),(270,97318390079534),(272,98967925956654),(273,132503030800430),(274,132503030603822),(276,1035945567341592590),(277,797231703320035375),(278,9187564043226247004313),(279,1837521980254511180),(284,1085491219147604110),(285,3948067152569081397327),(287,1842035472935763974),(288,36272091640008663909163026),(289,1035891143395065898),(291,1085495068377948360),(292,100617327632498),(293,11585690314049025622063),(294,98968060182643),(296,1121497470674411549),(299,1414193508469940250),(300,4612231017210325909533),(301,8892389088407757897774),(302,416),(303,303),(304,563012083009683516),(307,463919145969901590),(308,1040432129102463022),(314,9150666050926625734753),(315,4612203994514123972650),(316,1121496924475826326),(324,871585959134056321372469862487),(326,119857237205085),(330,114907354505307),(334,14026547292),(335,968374534259236910),(336,136905640812658),(337,75264118786712700137881800),(338,8043748803868984664179),(342,7343089025934010249439671780458522),(345,563013182520991791),(349,1585320400987488281),(350,12986944724889436889105),(351,69822255308798567058923566),(352,72542301482440429887447086),(353,1053956124540198958),(355,9335174024063186772175),(360,6936839127603273488371326264623110),(361,12618036865563303231567),(362,74962256293718160434946094),(364,824241204241522734),(368,136354474942544),(369,139101912785034),(370,616566985831266862540575596744),(372,1121523313090437166),(374,70730204160225929742893102),(375,8634112177563386011744),(376,9187523502031762809013),(377,3992146486540372919011632597605048428452962350),(380,55314997849946225621712942),(382,9150666050929377599622),(385,109416273159295822887477290),(388,1121496923871535150),(389,1630361895557521419),(390,15703859243),(391,138546116304984),(392,12618554848791562485782),(394,131957167751374),(398,1067416340786896938),(399,5132066196407472397690141375299699),(400,428),(401,8486326530504804843567),(402,32039633637626512138633226),(403,5111783787106089062127956420378739),(406,34759827421229969580310534),(407,76171514199764861501964403),(408,747785607533317614725862613039),(410,14563418204),(411,15705333875),(412,8043748798918967836787),(414,9187564043226246914162),(416,1711436585663029293),(417,12322933991431280402446),(419,1630361895557636173),(421,1053933581800390702),(425,9187496482082192269426),(426,517964540790104090),(427,968390482211733654),(428,1062963870932803631),(429,132502560841774),(431,55314887164969387375542318),(434,1135043456009134172),(435,1504246261309063238),(436,9187514493733734596722),(437,1058459724167700526),(438,1121523865665241272),(439,9187514494833447551090),(441,968387732626915470),(442,14020629006585658056810),(443,15235178610),(444,932330344748769326),(445,9335174025159879524520),(452,454658451195207240456963639708006004416584),(453,15054128499943426236495),(454,126458401448087),(455,8633900484195738026030),(458,8264843991236346036270),(463,8892123343589384847416),(465,116562259992721),(466,1040445321497026649),(468,70730683757549201344544814),(470,16443531378),(471,74962293209700666021363758),(472,93700311349754512615596054),(473,58827899002906),(478,1630371791766306861),(479,131955220553809),(480,8486488680436113793171),(481,932345739991900206),(483,4888640139939974774716667598012592),(486,623996742093032377857737351310),(488,132502762119214),(490,113643639274792352479641625),(494,118211795902578),(495,8486466158589753491595),(496,1121514516997644435),(498,117112149532786),(501,9298280541962410467443),(502,579425459663930110096673128494),(503,1135039062526869710),(504,196624),(505,1693419988130267224),(506,8523382168583599734918),(513,14831853648),(514,1117024664017289303),(515,111226488611836796655501359),(516,8043708243432174264408),(520,626472924402985975673557475504),(524,106394770266968805148909648),(525,833263249386504239),(527,1035943925054070831),(528,69519986811792372689428527),(529,93469629595694),(530,1360145914492403726),(532,69519986811792373293408303),(533,9335169526511208603694),(535,1540279456911376406),(536,779214004530790446),(537,1013423729169014830),(539,113809789468718),(540,932346290217500718),(541,1085460978416599086),(542,114363102445614),(545,1040432130646196270),(551,1053968764359983142),(555,576949579437753851419110195246),(558,62128917250127),(560,932338592495231022),(561,8486470661088258187311),(563,1135030266031095923),(564,69521019978081487150800943),(565,119311441690777),(568,1067469673812541582),(571,76171182131349388753199150),(575,9298122869241979609168),(576,4169428079254035374094),(577,84672462807086),(578,9298086840444423774296),(579,1085468126852767790),(580,1035925232282550319),(582,66526963753040),(583,1085496168627806416),(586,623997044324487282064853745711),(590,138554236477528),(594,1040432681274720302),(596,1711436585663037500),(598,1053933582672838702),(602,119860794204257),(607,9187577558973267247304),(609,14021083914129427406963),(610,75264524642109966758838415),(612,100617193595030),(614,432),(615,15772426355),(617,1711436585662906428),(623,9187491979034602627275),(624,563016481593032760),(625,2072690),(626,12766200861180406939674),(627,871585959134056323021737304151),(630,1135044009322422387),(631,12322888959833724805134),(635,7651205213),(636,136905641074802),(637,1657386792259289136),(638,15436898419),(642,8634044614227690414194),(650,9298280537014675341427),(658,76171514199764863985188979),(659,9298240005717674803356),(668,1121530463137489065),(683,9150666051479267508390),(691,83571004678224),(696,9187564043225643262066),(707,9187564043226247241842),(708,53332220174353),(710,9335169526511208890573),(713,420),(717,101167351881842),(719,114860719424487788796141597),(721,127005875036275),(723,9187460451637516640371),(724,132505044328562),(727,824250001341431923),(729,6510280784),(733,9298280537015010918515),(735,50583642390557),(739,517972787932479526),(741,6510313552),(745,58827899027503),(748,16443400371),(749,517972787932512298),(750,26391433527334),(751,968374537346556018),(752,4026875930),(758,1040455771018895529),(763,508963937799495697),(764,623996741465770981068261556284),(765,871585959134110393705593700449),(766,8338887703498350567538),(776,950360137830416499),(778,8302003222002040750194),(779,569518312461471699435135221875),(782,1040455771018829939),(790,76171514199764863649734771),(802,58827227914266),(803,9187564043226247209074),(804,100616455217266),(823,563003285842837578),(826,1121520016703504534),(831,916185041101089603360561643547),(833,13356005721448725102666),(835,3547451),(836,1121528813870252208),(849,3350823),(855,3547439),(857,131951059410991),(858,136904298930380),(863,3547447),(878,224306009833544),(879,68725987041368),(885,3481935),(886,3514703),(889,12765709902292852490266),(894,3514711),(900,3514715),(908,8080642278821190549639),(934,126458200178759),(935,3481969),(953,3449191),(956,1121528812863414441),(963,12987156414964926521435),(965,36573880323514957748928556),(971,1121514516997619865),(996,1135030266030686301),(1002,1139534415280079048),(1011,9298167919527810760758),(1025,4462655056206179551408873255616652),(1058,138548934877277),(1063,8486515704233438339277),(1066,9150621011627119288416),(1067,3383599),(1076,3383611),(1078,3481959),(1097,1360145914559586318),(1098,118209782169742),(1107,1121528814205984944),(1108,1585329197751697487),(1110,8338468814851498491950),(1111,8486466158589753508040),(1112,3514721),(1120,1040449725382910154),(1123,3481903),(1124,1121520017039089872),(1127,14698111110),(1129,747680009636225049),(1138,9799065678),(1154,9335174030110903509197),(1167,15771295827),(1172,972895731307700371),(1175,1080987070167130256),(1179,136351656902713),(1180,129206576603275),(1182,3449203),(1191,1121523315976364201),(1198,8486466158039661658246),(1200,12282159242),(1207,132505379938511),(1214,111225640025575111036100625),(1217,1080992019110232231),(1218,3481963),(1223,3416427),(1224,1008923428546789520),(1235,1085491220020134095),(1236,13892706350),(1242,1121528814205984976),(1243,8486470663288824971398),(1244,100953275899619970961244239),(1248,8302003220902328230038),(1256,12322888955985366491143),(1258,119857237680263),(1260,76171514199766513923891408),(1261,100615380738099),(1288,8855486620552029077654),(1291,76473708761179823164465352),(1294,113259361722383),(1299,9335137988668561154249),(1309,1121523315238314134),(1313,136903762043084),(1314,1121523315976560841),(1321,1139547610493149365),(1326,66526963761232),(1328,1121520016703463627),(1330,119305401016411),(1334,1121530462130856089),(1340,1121515068766748853),(1347,1558330689328922698),(1352,9298244509318241714379),(1355,76171514199766512648708300),(1359,8634058129426230091926),(1363,1085497259615461425),(1364,544759813907237043329574289551),(1372,100067437764751),(1375,12618090910408166268998),(1381,9298280541962477576307),(1383,1139547609419407541),(1388,1121528813870399686),(1393,14020088512500852285469),(1409,8634058125027579117706),(1413,11585118287072999104541),(1433,1630427866859126826),(1438,72543814313632103021019278),(1441,1396179110161997862),(1443,1121528813870252205),(1449,101167352037514),(1451,1121528813870399654),(1452,1013429773328859274),(1461,138553095626840),(1466,9298244509318241452204),(1470,8523413693231168536710),(1478,66499000698579723998519450),(1492,12987070839973862924305),(1495,1085491220020134100),(1502,1630362445917470767),(1505,4746653366473757432139193024839814),(1518,8560298174177856389209),(1519,1008925627905581208),(1520,1121528814205788361),(1530,2072666),(1534,8486470661086043488339),(1540,1843228),(1543,4746653365566915461945481910894726),(1551,1121530463808970936),(1556,1121523862846480534),(1559,100615649910926),(1571,1187868),(1573,114363102224523),(1575,138554170359923),(1582,75264524637605818181296335),(1585,13356005721448725102639),(1593,113809789468807),(1602,1013430876934668495),(1608,1121528813869506649),(1610,9335174032310597722319),(1611,1360184397399375886),(1614,9187564043226247192749),(1622,96768164479022),(1633,8265136755452319170704),(1637,1121528813870317752),(1641,98967926169768),(1644,12765664862997775466522),(1655,100949475365906288218857486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2399753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8f449b816b0495 0x4009826300f2 0xecc0ac803e80f3 0x1e400981630406) (w 0x1a1c3fc808b0fde 0xc400087f3099a 0x2a4423887e88063 0x1e541c28391136a)) (q (w 0x10341128ab90b66 0x332c60f832f088a 0x2d5c0bd8b4304fe 0x1afc2a28263066e) (w 0x32442544079899a 0x229c1c285770b66 0x22e038877b0d12 0x22c0f38445061d))) (q (q (w 0x52045c7ef0ff6 0x2daa014c0130052 0x57c0ac87ad089a 0x22c10180290fd6) (w 0x3c00a803100f2 0xa63f780010026 0x8b4665814d005d 0x5ec5a1826b04fe)) (q (w 0x98c19b823d16ae 0x10bc13f83b0805f 0x1fac150814d183e 0x23240bc844508f2) (w 0x45c11181e713b2 0xbc19e858716ea 0xc42a282630052 0x1bf426686bf002a)))) (q (q (q (w 0x4009800f0642 0x45432185ca8053 0x7e4020817d0306 0x191c10887ef1126) (w 0x15dc4da88a7070a 0xcdc1de8bbd023e 0xa424a81cd0a12 0x9743578687131e)) (q (w 0x98c3f987fb099a 0x540008013001e 0xf8c5c640018062 0x11cc2b8400f92de) (w 0x4e1c2896f0832 0x1fbc04a89d50069 0xa600087d8802b 0xf0c218805f05f1))) (q (q (w 0x58409c800b032e 0x17e2017c4371352 0xbc10189d504ea 0x11dc014836b086e) (w 0xbb2018c6310c72 0xb341a581a50666 0x215406c851f02f6 0x208c41582ef104a)) (q (w 0xa41618275104e 0xc42c987731352 0xf0c1af84608063 0x1060028007032e) (w 0x43a017c03b005d 0xb0c17e40318062 0x6e2018c0310052 0xc44d4802906d6))))) (q (q (q (q (w 0xcdc16a87d880f3 0x1e6018800100f2 0x138c0ac87e70fb9 0x1e43ef87e5074a) (w 0xc403e80010062 0xa4c06a816e8063 0xbc23b84390532 0x26a4014836b0c62)) (q (w 0x19fc66c40798062 0x164c49e83210e12 0x22e1e7825d131e 0x1fcc3fd80ad0d05) (w 0x5ec166844e812b 0x26a408480f706e6 0x2574189808a812f 0x1fcc05680970fd6))) (q (q (w 0x18c059409b9352 0xe40b7821d0746 0x6d42d3802f0592 0x5e40558109063e) (w 0xe6319830901f2 0x3d41388bdd02e9 0x10dc211845701c6 0xfb44ae804f00b2)) (q (w 0x2fd431980390fd6 0x1fd201cc9a90156 0x4fc0054063812a 0x18a04ac0a912c2) (w 0x263c04b895d0626 0x1e401c89a904ba 0xe601480310156 0x18a2031c0c3071d)))) (q (q (q (w 0x9ec21f89830bb2 0x1e5c14c80fd08da 0xbc54f837902de 0x56c08488950016) (w 0x43c05580951352 0x13e426d8802805f 0x3d4139807302de 0x82c11084230046)) (q (w 0x164026832b086e 0xfb4004804f00c6 0x144c1a9802f12ba 0x2ac2718095021e) (w 0xc401c89a90052 0x334c14982be805f 0xc242218cad03aa 0x2c416040398332))) (q (q (w 0xd2c65681d11896 0x2ac0cc84430072 0xc401789a90052 0x37410581548073) (w 0x24bc02f8b3d02de 0xea4625804b0162 0x12b42118cad0696 0x43c4d482e904d2)) (q (w 0xe4014819909c6 0x130c017c031005e 0x1c434387090ef6 0xc608784cd0642) (w 0x1ad4171816d00c5 0xb1453082f48073 0x5e41c0837f0072 0xb0c01780f9058e)))))) (q (q (q (q (q (w 0xfa433a40398062 0x9c4068404b8206 0x12fc1b6841504da 0x141c64284ed0aa6) (w 0x137c250849b0932 0x2c025895d109e 0xe462780a90696 0xbc18480310586)) (q (w 0x169c16387d48073 0x26c5fa404b88ca 0x13601880290586 0xe40268203037d) (w 0xa401789a902c6 0x303c58140398062 0x2c30a80a0809b 0x1fea02fc15b0212))) (q (q (w 0x178c3fa87f301c2 0x108c011827300e6 0xfb40278059086e 0x254101805f12ba) (w 0xe427189a902c6 0xc401780290586 0x14c1bb84a48073 0x10cc16082310bda)) (q (w 0xd2c65683a903a2 0x66401889a90846 0xbe01c802f0052 0xfac5218a790595) (w 0x290c49482ca8063 0x1034165403987d6 0x115c5f086250c56 0xc44ae85730ad6)))) (q (q (q (w 0x18c4055825b0526 0x3b42af40318226 0xeac11c83810626 0x6ac22b837a80a7) (w 0xb0c4ae804d00b2 0x2a02cc02f0c66 0xdfc0bc832b07c2 0x19c22f83a1004a)) (q (w 0x166161802f00b2 0xdc0b7846b01ad 0x42444a83790276 0x5ba01bc2cb1352) (w 0x76c14881390876 0x5e401b84390016 0x225454f80f7031e 0x2544d4802f0212))) (q (q (w 0x22c41240378586 0xc4c01a82ef102a 0x17e16187eb12ba 0x42454f8a17006d) (w 0xbc21589a900be 0x269a01bc2c3012a 0x67c1c685b70ca2 0x163419f84870142)) (q (w 0xdc1d58239087a 0xbc31882c3012a 0x5201bc9a90052 0x10dc02b800b0272) (w 0xdac020802906d6 0x27040a940158052 0x7411c843d0652 0x10dc31c80150756))))) (q (q (q (q (w 0x26a4014802f06d6 0x2546274015806e 0xa401b80150586 0x313c02c80be802b) (w 0x2ac18480950062 0xbc1b189a9002a 0x10c03140158052 0x76017848702f2)) (q (w 0xc602685050015 0x5e201bc3e506d1 0xdc4b7802503c2 0x43c0ac819b0492) (w 0xec1bc816e806f 0x26a408488950bbe 0x8c2fe82ca8077 0x257421b832b0b52))) (q (q (w 0xc400e803b009e 0xb0c28983cd012a 0x26a401784e3021e 0x2c0cd801c8047) (w 0x2ac01b810f02b2 0xa401780150046 0x275200ac02900fa 0x76082808102c2)) (q (w 0x1fbc4be82750f2a 0x8e3fa87f10ff2 0x225419180cb0841 0x2a1c617402f8212) (w 0x25741e7800b0626 0x1fb401787eb011a 0x7a018c0150c72 0xde0028007054a)))) (q (q (q (w 0x8dc36e83cb0b9d 0x71c0bf80030bce 0x7ec1cb839b0396 0x1e5420380b5030e) (w 0x21c47281510d66 0x1fb401b803100da 0xd8c3fa87f10ff2 0x1d2419087090c72)) (q (w 0x24f426686af00e2 0xe00a80290b26 0xde07f82490645 0x101a001c003021d) (w 0xb340b4837d070a 0x7342ed82170626 0x1fcc3f887f9015a 0x1c43a480030fea))) (q (q (w 0x1fbc00a85930ee6 0x2f201dc02904ea 0xec03680870d66 0x5426686af0006) (w 0x3640bd80a68077 0x1fd43f987f10ff2 0xa42c987730006 0x8cc322403b8076)) (q (w 0x2254020c3230256 0x1040ae40438212 0x15ec18c85628083 0x2a422887ed05a2) (w 0x2c3d682d7007a 0x38c07f80f500fe 0x1fd402187eb0082 0xc343fc87f10fe6))))))) (q (q (q (q (q (q (w 0x263c19086fd0006 0xf6014801504ba 0x1360368087019d 0x31cc0ac8b590045) (w 0xf40028007020a 0x13343a486af009a 0xc00a87f300e2 0x43a001c03b0052)) (q (w 0x1c2401a87ef0986 0x1a1c038877b0642 0x138a011c029099a 0x263c1e68053015a) (w 0x192201dc7f304ba 0x224c0bd8359063a 0x1b404388e5084a 0x8c3f9830d0076))) (q (q (w 0x1fbc26683ab0d5e 0x541b187f1006a 0x7a001c0290006 0x1401480930216) (w 0x2cca001c003000e 0xb9c46083310626 0xb341984007839a 0x127200fc337157e)) (q (w 0x1fbc00183a50c62 0x21c0f640238ff2 0x233c61786af00da 0x155c00584cd02f6) (w 0xcdc30e85a3002a 0x224a01dc0a90006 0x1b435782ff0376 0x1db43bd834107e6)))) (q (q (q (w 0xacc61784cd0b66 0x233c00580710bca 0x146400a87f30ff6 0x16741d280a90b46) (w 0xa4011803b0c66 0x1a01dc7f90006 0x1fac357898f070a 0x114266825d0b66)) (q (w 0x541b187f30fda 0xc01183a50a32 0x8e3f787f90076 0x138c5b5403b82b2) (w 0xec0118003074a 0x3022011c7ef0ff2 0x1fb43fd83cf04b2 0x18c408386390fd6))) (q (q (w 0x138201dc0030046 0xec087403d93b6 0x17740b486b28077 0x155c0bd8015061a) (w 0x8c00183370c3a 0xf2027c0290076 0x1fec12580ff08a2 0x59c319800b0f5a)) (q (w 0x5400185a30152 0x434222801e807b 0x58c01e8c4f0fda 0x1a1c4c780070fd6) (w 0x133412e86fd0d5e 0xeac00a87f30642 0xa4011804f0006 0x23c3f940038076))))) (q (q (q (q (w 0x138c0ac81630406 0x8c00a803b0006 0x325432d40038ff2 0x5e42c88b4703e2) (w 0xf74137843e800f 0x290c27c862706de 0x2a441bf401f952e 0xb9405f8aca8047)) (q (w 0xee1d5836318ba 0x15dc1898be1115d 0x1e1a01ec1190bb6 0xc43fd87ed010e) (w 0x18c405586390fea 0xc843f787091162 0x113418840318052 0x3d400587ad0152))) (q (q (w 0x1043f580e301fe 0x1fcc3f7804d0086 0x1abc19086fd0156 0xc40148015099a) (w 0x20a021c10f0063 0x1fcc3fd81c3188e 0x1d243bd80150fea 0x14e03887ef009f)) (q (w 0xc6018804309c6 0x2c31c84b51271 0x18c43f780ab0ff6 0x11145b540438052) (w 0xfc202bc09f07ea 0x2dac3f6844d1752 0x1fec02b87eb0c72 0xc8445886310156)))) (q (q (q (w 0x1fbc02180ff0fea 0x50a021c0310052 0x113456787ad049a 0x2bc3f58045088a) (w 0x14641b187ef11ca 0xc40148bf509c6 0x11602180530006 0x4e43f5828d06a9)) (q (w 0xc61780af0256 0x14c12f804c80a7 0x18cc27180150fe6 0x10c01887ef17ea) (w 0xaaa018c0450052 0x30bc09581390406 0x13c42b8869009a 0xc400a87f3061a))) (q (q (w 0x1fbc0218029008a 0x11a4532843e8063 0xc400a80c90212 0x10e00180290156) (w 0x4d422484470649 0xd5436f81d70cde 0x10c3f5891f0956 0x15641b187fb0fda)) (q (w 0x1fbc08786310c72 0x194264822a8087 0x30406581a702de 0xc8c2348357010e) (w 0x6d422f802f0842 0x2fc05580150212 0x116271800306c6 0x12245ef829916a5)))))) (q (q (q (q (q (w 0xe1420880df07be 0x2ac00a80450b66 0x2fc51384450086 0xc014863306c6) (w 0x91c00340458062 0x1142a2894f14a6 0x138c3198a27066e 0xa40188363017e)) (q (w 0x5ba003c0430006 0x21c01c8aa90996 0xbc467800b08d2 0x2ac00a8109036a) (w 0x128a01cc0a90006 0x107c18983850806 0x233c0058243007a 0x2ac3f9830d0fe2))) (q (q (w 0x313c01c80150152 0xa400380430006 0x2d1c11540398062 0x30bc0078087098a) (w 0x2914467800b0a4a 0x2a401c894f15b2 0x2ac00a8337189e 0x10c00180310052)) (q (w 0xe84050400f800e 0x4240ad800b003e 0xa541ef401f8156 0x7c3fd87ed0016) (w 0x3c0ac85a90086 0xc01480ab000e 0x2ac00a80370062 0x18201bc00f0052)))) (q (q (q (w 0x5e458587c10276 0x1c6c29c840b0d0e 0x4c27c8571081e 0x5643f687fb12de) (w 0x1fcc00588e50046 0x1514055801506c6 0x5640cd80070146 0x1fac0148043001e)) (q (w 0xc01880370192 0x1fb458587c08047 0x1a1c09c87f30ff6 0x15c4207871b01a2) (w 0x2d1c4b7801307ca 0x166c124829702f2 0x3243f5802301fe 0x3c0ac819b006e))) (q (q (w 0xa40188015000e 0x1e3f780430006 0xbdc196400f899e 0x38c0c3806f01b6) (w 0x224c16682f50fd6 0xdf401780410bba 0xb1c02686b30f2a 0xd243fd86af02d2)) (q (w 0x9dc08c84cd0626 0xc343f880ab0486 0x43fa87d90fe6 0x1c00780150006) (w 0x902009c10f001f 0xecc2e98401025a 0x1f0410180e104c2 0x1fd43f987fb02c6))))) (q (q (q (q (w 0xc30580150002 0x4c011c00709c6 0x12c01e400f801e 0x133c62787f3061a) (w 0xeac00180150fe2 0x1c00780030076 0x12243108b528027 0x2f0c1e38a91134e)) (q (w 0x16a400f88af07be 0x2ac271810f02b2 0x3c1d580130052 0x3e0018007002a) (w 0x18e43fd859f0fd9 0x6a427d40138c62 0xdfc2ee818d070a 0x5a415a83130d66))) (q (q (w 0x2fd42f08cd904ae 0x1d2428c80010112 0x4c3f9804d061a 0x1dec19087090d0e) (w 0x1abc0b187c100e2 0x3cc3f587f5099a 0x540018007001e 0x3842e28c62803f)) (q (w 0x7c10187fb0496 0x1a1c4c780130fe6 0x9743e0877b0e12 0x58c0388321099a) (w 0x4e00380150fea 0x4e009810f0045 0x1f644a781690455 0x327400a8001066e)))) (q (q (q (w 0x1c1d586890036 0x6e0098003001e 0x307c0d883ad16ad 0x6c0b4841b0456) (w 0x4c1d58c9d0d12 0xc00a8007001e 0x1392003c3150007 0x26e41e2812b119e)) (q (w 0x1fa414f8109136e 0xc8438486ed0006 0x3e00087d900fa 0x147c35180110315) (w 0x1d341178cef089e 0x2b41a3800f0fd6 0x263c22280070fe6 0x11742e586ed0ee6))) (q (q (w 0x1fc4190859304ba 0x1fa43ec83bf00fa 0x1e00180010fea 0x4241e088cf00b5) (w 0x4242d781990c2e 0x1fba008c003053e 0x127c1464007800e 0x111444a8161087e)) (q (w 0x1174454806d143a 0xa408487e90282 0xc00383211162 0x31c0af8844800f) (w 0xa6407a827904f6 0x172c222844d0f5a 0x1fa41df845d080a 0x1c3f580290006)))))))) (q (q (q (q (q (q (q (w 0xfba003c7ef0fea 0x1c001815909c6 0xc1e08010800f 0x13ec0fb85228027) (w 0xe4c240874910da 0x1d3403881210a6a 0x1fa43f887f90f2a 0x4c00ac7eb0006)) (q (w 0x6e00381690052 0xc3f882f30ff1 0x48443680290212 0x5a400a401b8036) (w 0x563fa80070036 0x6e00080130fb1 0xc5c0ae832d0411 0x12044e8836700da))) (q (q (w 0x233c0b487950726 0xc2c28f80a70a6e 0x1fcc22780ad02f6 0x1fac00187e90e9a) (w 0x4844c2886d0dd6 0x6c00380290c72 0x5a4003401b8fe2 0x1a41ba81f2803f)) (q (w 0x23240ce85c7040e 0x53c0bd8895058a 0x188c16683010c62 0x145430880cd02ae) (w 0x24a433a8a110882 0x240b183e102f2 0x1dec23280110212 0x26184800300e2)))) (q (q (q (w 0x18c43e0859f0ff5 0xe4c11d87f302c6 0xc3f487ed0f2a 0xbe08282d88047) (w 0x7c00480230fd5 0x1dec34387090052 0x5403884cd0642 0x1fd43f8801b000e)) (q (w 0x1a00ac1590013 0x138c293401b82c6 0x54004810f0036 0x14741a140098006) (w 0x1e5450e85f702a2 0x185c01385ae802b 0xc08484630672 0x1fa400a87f08037))) (q (q (w 0x1bac00f80030fea 0x260048121118e 0xa200ac02900fa 0x28740fe401f80fa) (w 0x1c0b486b30f2a 0x1d3c19086ed0012 0x1fa400a8121118e 0x16ea003c7f50006)) (q (w 0x2ebc15184c10a9e 0x1c00183db022e 0x1d4010400988ca 0x294c48286b50ef2) (w 0x116c1cf40158a8a 0x1f7c3f289370f56 0xeba010c0070002 0x214112800700a2))))) (q (q (q (q (w 0x894010800706b6 0x1fba010c00702ca 0xc038871109ce 0x4c0af87eb0047) (w 0xa7c01a40278052 0x8c2fc87eb0063 0xa4013815f0406 0x1c442fd87ee8047)) (q (w 0x18e403880278006 0x8e01086310046 0x20043cf83910919 0xe2402a4037907a) (w 0x11240928807106a 0xc43f580370896 0x1c2409086eb0812 0x108a018c0030642))) (q (q (w 0x140cb809103b6 0x1401a87ee800b 0x8c01480070856 0xc01680368073) (w 0x1fbc01480130fd6 0x80c01885f8805b 0xe4016802702be 0x84014802300e2)) (q (w 0xe2c185823e8043 0x1fec05680190fe6 0x4844c280030fd2 0x1fe400b8633001a) (w 0x18e419088b10fde 0x7401a400d8052 0xa2401340178052 0xa400d87eb0c62)))) (q (q (q (w 0xc19088b100e2 0x4a200cc7ef002e 0x1fbc00b80190006 0x84014800d0036) (w 0xd9200bc01f001b 0x58400cc7ef108a 0x57c2b3401d8c66 0x1fe43ca80190722)) (q (w 0x7431980030fd2 0x1742df401d8fde 0xa343f680190f82 0x58400cc0030fd2) (w 0x26e2010c7ef003a 0x1fac222813b0212 0xb8452e86eb0016 0x641c8812103ea))) (q (q (w 0xc3f487f90f2a 0xa42d1801d002e 0x363f78021001a 0x4bc0ef401782d2) (w 0xa2c29d878b065a 0x13841f984a90972 0x1fec10185e5035a 0xb4c07583c90c66)) (q (w 0x1fc43f5845104ce 0xc3f4801f0026 0x1a1c3b681670f5a 0x1f0419086fd099a) (w 0x1fe4038877b02c6 0x10a438c85ae8033 0x8aa00ec1090842 0x1e2c2e0819303ba)))))) (q (q (q (q (q (w 0xa2c46984210a66 0xf5407183f3070a 0x1d3403f845109de 0x1fc4024801d0fd6) (w 0x1c43b687ad000e 0x1fa403b81210dd6 0x1fe42f287950006 0x2df4084827c8043)) (q (w 0x92c0ff823302f6 0x168c31c8337061a 0x12dc25485770042 0xd9410185e50972) (w 0x6403b86330ff6 0x1abc34381630f82 0x1e5403884cd0ef6 0x5c00187e90ff2))) (q (q (w 0x5e00681670052 0x2ff2006c1630019 0x140f184e50212 0x2b8c3fd842b0c62) (w 0xc3f687c1007e 0xc84384800d000e 0x5c01480710ef6 0x163fc802900fa)) (q (w 0x18c418682ad0fe5 0x1f0401f8ae30ff6 0x3400187e90fda 0x1dec34389850e12) (w 0x1c426681210642 0x163fc8017000a 0x1fbc3d682bd0f29 0x1c438880030fd2)))) (q (q (q (w 0x7c009800d8fd6 0x5840b1802902be 0x18c400787ea8027 0x119c38882bb088a) (w 0x1e5403883910b12 0xc3f487ef0f5a 0x58c009815f02c2 0x26446618802801f)) (q (w 0x11c0bc8b4703e2 0x28ec0ca815d1852 0x10842d7813b0a8a 0x1c0b081090016) (w 0x32009c00303ea 0x58c0af801302c2 0x4e0078029000a 0x57c09e801b0019))) (q (q (w 0x4140b0842902ba 0xa40fa80130b46 0x360018163001e 0x1f32007c0030fd1) (w 0x111400587cb023a 0x1fec242848304a2 0xc3198639119e 0xa6407a8165005e)) (q (w 0xa4174812110da 0x1fea005c005001a 0x178c3e4820309a6 0x10242228a6d018e) (w 0xc038877b0016 0x3d413c827b02ca 0x34014829902ce 0x2e0b387ef000a))))) (q (q (q (q (w 0x444db80cd0729 0x4e01780030212 0x5e014802f119d 0xd6c11280f10b79) (w 0xaec2048019870a 0x1c00181bd089a 0x86038871109e2 0x18cc23f80190381)) (q (w 0x13c400380030042 0x13c4009800f0fd6 0x1fbc005800d0052 0x5e408b80248017) (w 0x4423283e11252 0x140148309000e 0x14cc247807a8023 0x113c28f838502f6))) (q (q (w 0x1d3405684ef0626 0xc00088ad0452 0x1fac27e80070b3a 0x1b4090886d0dd6) (w 0x44305801702ba 0xa431c800f0016 0x48c1334013800a 0x4456874d015a)) (q (w 0x1c305859d0006 0x48443687eb09fa 0x25841e881790526 0x1c31c801301c6) (w 0x4400280290612 0x1fea000c00f0016 0x1f043f6803f0132 0x1c243f5800d001f)))) (q (q (q (w 0x400580110642 0x18c400181308027 0x40068013002f 0x600f800b0022) (w 0x18e400d800f0fd5 0x2e19087090c62 0x4600184630039 0x18cc2db88450539)) (q (w 0x443a6851f0a66 0x1fcc2b083030aee 0x1fbc3f8830d015a 0x4844c2886d000e) (w 0x4006800b0006 0x2433a400b8052 0x2601480050212 0x13bc0fd8577154d))) (q (q (w 0x28743a681190a3e 0x1fc418680ad0fe6 0x133435780070fd2 0xc090886d0dd6) (w 0x5a431c80090fd6 0x3a004c0010016 0x6c005c7eb002e 0x3419087090012)) (q (w 0x325a004c0290002 0x1abc44a832700da 0x5ec46782f10212 0x2d5c56c81eb099a) (w 0xc31c8633066e 0x142d185450002 0xca000c0070012 0x1fb401f828d066a))))))) (q (q (q (w 0x42419087090fde 0x3e00680290002 0x2e19087090015 0x5433a84650c59) (w 0x1c0058109001e 0x3400480290002 0x1ac0f24001800a 0x1fb43e0803f0fe6)) (q (w 0x1608780030fd2 0x1e543798161007d 0x13dc190802b0e12 0x1fb418d84e30ff6) (w 0x408787f302b2 0xe3f780030fd2 0xc0b180010009 0x102b2))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h32 h55 h59 h79 h80 h96 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2399753 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4109,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1156,(R u34 Z2134 34),Z3004⟩,⟨(R u79 Z331 79),Z1397,Z2275,Z3333⟩,⟨(R u79 Z551 79),(R u98 Z1826 98),(R u80 Z2474 80),Z3733⟩,⟨Z926,(R (R Z2009 u111 111) u119 119),Z2767,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,Z2179,Z3117⟩,⟨Z382,(R Z1446 u96 96),(R u125 Z2322 125),Z3498⟩,⟨Z607,Z1872,(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R Z966 u81 81),Z2040,Z2872,Z3914⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1259 u17 17),(R (R Z2221 u111 111) u123 123),Z3196⟩,⟨(R u65 Z440 65),(R (R Z1548 u93 93) u96 96),Z2358,Z3582⟩,⟨(R u79 Z659 79),(R Z1904 u97 97),(R Z2670 u50 50),Z3813⟩,⟨(R u82 Z1012 82),Z2060,(R Z2911 u128 128),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z281,(R u82 Z1329 82),Z2253,(R u63 Z3265 63)⟩,⟨(R Z511 u66 66),Z1779,Z2379,Z3661⟩,⟨(R u80 (R u79 Z805 79) 80),Z1955,(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨(R u18 Z1089 18),Z2096,(R Z2962 u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4113,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),(R Z3017 u114 114)⟩,⟨Z336,Z1404,Z2285,Z3341⟩,⟨(R u79 Z557 79),(R u98 Z1837 98),Z2488,Z3739⟩,⟨Z937,Z2015,Z2781,Z3883⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,Z1227,Z2192,(R Z3121 u123 123)⟩,⟨(R u80 Z388 80),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2331,Z3539⟩,⟨Z615,Z1881,Z2636,Z3791⟩,⟨(R u18 Z974 18),Z2044,(R Z2882 u55 55),Z3918⟩⟩,⟨⟨(R u65 Z225 65),Z1277,Z2228,(R Z3200 u61 61)⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),Z2363,Z3593⟩,⟨Z690,(R u34 Z1911 34),Z2680,Z3826⟩,⟨(R u29 Z1032 29),Z2067,Z2932,Z3952⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1366 u31 31) u59 59),Z2257,(R u63 Z3270 63)⟩,⟨Z520,Z1790,(R u63 Z2390 63),Z3683⟩,⟨(R u80 (R u79 Z812 79) 80),Z1980,Z2733,Z3849⟩,⟨(R u82 Z1109 82),Z2103,Z2971,(R (R Z4067 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R u98 Z2160 98),(R Z3092 u59 59)⟩,⟨(R u79 Z343 79),Z1423,(R Z2300 u61 61),Z3439⟩,⟨Z569,Z1850,Z2525,Z3758⟩,⟨Z950,Z2020,Z2794,Z3895⟩⟩,⟨⟨⟨Z172,Z4154,Z172,Z172⟩,(R Z1234 u96 96),(R Z2196 u59 59),(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u80 Z399 80),(R u29 Z1506 29),Z2341,Z3546⟩,⟨(R u29 Z628 29),Z1892,(R (R Z2646 u119 119) u123 123),Z3800⟩,⟨(R u82 Z997 82),Z2051,Z2898,Z3929⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2233,(R u125 Z3211 125)⟩,⟨Z455,Z1754,Z2369,Z3613⟩,⟨(R u80 Z699 80),(R u98 Z1932 98),Z2691,Z3830⟩,⟨Z1052,Z2077,(R (R Z2938 u59 59) u61 61),Z3958⟩⟩,⟨⟨Z304,Z1375,Z2262,Z3321⟩,⟨Z542,(R Z1794 u97 97),Z2435,Z3697⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1984 u55 55),(R u125 Z2744 125),Z3860⟩,⟨(R u82 Z1120 82),(R Z2114 u97 97),(R Z2989 u50 50),(R (R Z4073 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,Z2170,(R Z3096 u59 59)⟩,⟨Z349,Z1430,(R u125 Z2310 125),Z3489⟩,⟨(R Z591 u16 16),Z1860,Z2594,Z3763⟩,⟨Z961,Z2028,(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1245,Z2211,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u1 Z424 1),(R u29 Z1510 29),Z2349,Z3575⟩,⟨(R u79 Z645 79),(R Z1899 u97 97),Z2654,Z3806⟩,⟨(R u82 Z1007 82),Z2055,(R (R Z2907 u119 119) u128 128),Z3936⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),Z2241,Z3222⟩,⟨Z504,(R Z1769 u33 33),Z2375,Z3637⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1942 98),Z2700,Z3837⟩,⟨(R (R Z1071 u81 81) u93 93),(R Z2088 u33 33),Z2948,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z316,(R (R Z1390 u95 95) u123 123),Z2268,Z3325⟩,⟨Z546,(R u34 Z1800 34),(R Z2458 u16 16),Z3719⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1997,Z2755,Z3868⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z2994,(R (R Z4077 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1158,(R u98 Z2145 98),Z3007⟩,⟨Z333,Z1398,Z2276,Z3335⟩,⟨Z554,(R u98 Z1827 98),(R u80 Z2476 80),Z3735⟩,⟨Z934,(R (R Z2010 u111 111) u119 119),Z2768,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,Z2181,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u80 Z384 80),(R u29 Z1455 29),(R Z2324 u111 111),Z3506⟩,⟨(R u80 Z608 80),(R Z1874 u33 33),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R Z967 u81 81),Z2041,Z2878,Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1264,(R (R Z2222 u111 111) u123 123),Z3197⟩,⟨(R u65 Z441 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2359,Z3585⟩,⟨(R Z669 u93 93),Z1905,(R Z2673 u50 50),Z3816⟩,⟨Z1021,Z2063,Z2912,Z3949⟩⟩,⟨⟨Z289,Z1341,Z2254,(R u63 Z3266 63)⟩,⟨Z512,Z1780,Z2380,Z3665⟩,⟨(R u80 (R u79 Z807 79) 80),Z1958,(R (R Z2724 u55 55) u61 61),Z3845⟩,⟨(R u18 Z1094 18),Z2097,Z2965,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4114,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3071⟩,⟨(R u79 Z340 79),Z1410,Z2294,Z3392⟩,⟨Z558,(R u98 Z1838 98),Z2499,Z3741⟩,⟨(R Z938 u17 17),Z2016,Z2782,Z3884⟩⟩,⟨⟨⟨Z146,Z4139,Z146,Z146⟩,(R Z1229 u96 96),(R Z2193 u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u80 Z393 80),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2332,Z3540⟩,⟨Z618,Z1882,(R (R Z2641 u119 119) u123 123),Z3792⟩,⟨(R u18 Z981 18),Z2045,(R Z2883 u55 55),Z3923⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1282 u81 81) u93 93),Z2229,(R Z3201 u61 61)⟩,⟨(R u65 Z449 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2364,Z3594⟩,⟨Z691,(R u34 Z1916 34),Z2681,Z3827⟩,⟨(R u29 Z1037 29),Z2070,(R (R Z2933 u59 59) u61 61),Z3955⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),Z2258,(R u63 Z3272 63)⟩,⟨Z521,Z1791,(R u63 Z2394 63),Z3684⟩,⟨(R u80 Z816 80),(R Z1981 u55 55),(R u125 Z2734 125),Z3854⟩,⟨(R u82 Z1113 82),Z2106,Z2972,(R (R Z4068 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1186,(R u98 Z2161 98),(R Z3093 u59 59)⟩,⟨(R u79 Z344 79),Z1424,(R Z2302 u61 61),Z3441⟩,⟨Z575,Z1852,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3759⟩,⟨Z951,Z2021,Z2795,Z3896⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4155,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1235,Z2198,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z402,(R u29 Z1507 29),Z2343,Z3561⟩,⟨(R u29 Z637 29),Z1893,Z2647,Z3801⟩,⟨(R u82 Z998 82),Z2052,Z2901,Z3930⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2235,(R u125 Z3212 125)⟩,⟨Z460,Z1763,Z2370,Z3620⟩,⟨(R u80 Z701 80),(R u98 Z1936 98),(R Z2696 u114 114),Z3831⟩,⟨Z1053,Z2080,(R u125 Z2943 125),Z3959⟩⟩,⟨⟨Z306,Z1381,Z2265,Z3322⟩,⟨(R u79 Z543 79),(R Z1795 u97 97),Z2446,Z3703⟩,⟨(R u82 Z906 82),Z1985,(R u125 Z2746 125),Z3861⟩,⟨Z1126,(R Z2115 u97 97),(R Z2990 u50 50),(R (R Z4074 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1204 u32 32),Z2171,Z3111⟩,⟨Z363,Z1436,(R u125 Z2319 125),Z3493⟩,⟨Z594,Z1866,Z2598,Z3764⟩,⟨Z962,Z2030,(R Z2805 u114 114),Z3909⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4159,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u29 Z1247 29),(R (R Z2217 u111 111) u123 123),(R u125 (R Z3175 u93 93) 125)⟩,⟨Z429,Z1545,Z2354,Z3577⟩,⟨(R u79 Z646 79),(R Z1900 u97 97),Z2655,Z3808⟩,⟨(R u82 Z1008 82),Z2056,(R Z2908 u119 119),Z3938⟩⟩,⟨⟨Z244,(R u82 Z1323 82),Z2242,(R Z3229 u128 128)⟩,⟨(R Z506 u66 66),(R Z1770 u33 33),Z2376,Z3639⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1943 98),Z2707,Z3839⟩,⟨(R (R Z1074 u81 81) u93 93),Z2091,(R u125 Z2955 125),Z4038⟩⟩,⟨⟨Z319,(R (R Z1392 u95 95) u123 123),Z2269,Z3327⟩,⟨Z547,(R u34 Z1801 34),(R Z2459 u16 16),Z3721⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z2756,Z3873⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z2995,(R (R Z4078 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨(R u79 Z334 79),Z1402,Z2277,Z3337⟩,⟨(R u79 Z555 79),(R u98 Z1828 98),(R u80 Z2479 80),Z3737⟩,⟨Z935,Z2011,(R Z2776 u50 50),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,Z2183,(R (R Z3119 u123 123) u128 128)⟩,⟨Z386,(R u29 Z1464 29),Z2329,Z3536⟩,⟨(R u80 Z609 80),(R Z1875 u33 33),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R Z969 u81 81),Z2042,(R Z2880 u55 55),Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4164,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1265,Z2223,(R Z3198 u61 61)⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),Z2361,Z3589⟩,⟨Z671,(R u34 Z1906 34),Z2678,Z3817⟩,⟨Z1023,Z2064,Z2921,Z3950⟩⟩,⟨⟨Z293,(R (R Z1363 u31 31) u59 59),Z2255,(R u63 Z3267 63)⟩,⟨Z515,Z1781,(R u63 Z2385 63),Z3680⟩,⟨(R u80 (R u79 Z808 79) 80),Z1969,(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨(R u82 Z1103 82),Z2100,Z2966,Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3085⟩,⟨(R u79 Z341 79),(R Z1415 u32 32),(R Z2297 u61 61),Z3399⟩,⟨Z562,(R u98 Z1839 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3745⟩,⟨(R Z941 u17 17),Z2018,Z2783,Z3885⟩⟩,⟨⟨⟨Z158,Z4140,Z158,Z158⟩,(R Z1232 u96 96),(R Z2194 u59 59),(R Z3123 u128 128)⟩,⟨(R u80 Z394 80),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2333,Z3542⟩,⟨(R u29 Z624 29),Z1886,(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨(R u18 Z983 18),Z2046,(R Z2884 u55 55),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1286 u81 81) u93 93),Z2230,(R u125 Z3208 125)⟩,⟨(R u65 Z450 65),Z1746,Z2367,Z3595⟩,⟨(R Z694 u16 16),(R u34 Z1917 34),Z2682,Z3828⟩,⟨(R u29 Z1038 29),Z2074,(R (R Z2934 u59 59) u61 61),Z3956⟩⟩,⟨⟨Z300,Z1369,Z2259,Z3317⟩,⟨Z522,Z1792,(R u63 Z2396 63),Z3686⟩,⟨(R u80 Z818 80),(R Z1982 u55 55),(R u125 Z2735 125),Z3858⟩,⟨(R u82 Z1114 82),(R Z2111 u97 97),Z2977,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R u98 Z2163 98),(R Z3094 u59 59)⟩,⟨Z345,Z1428,(R u125 Z2308 125),Z3458⟩,⟨(R Z588 u16 16),Z1854,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3760⟩,⟨Z952,Z2025,(R Z2801 u114 114),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4156,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u29 Z1236 29),Z2200,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z406,(R u29 Z1508 29),Z2345,Z3572⟩,⟨(R u29 Z638 29),Z1894,Z2652,Z3803⟩,⟨(R u82 Z999 82),Z2053,Z2904,Z3931⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),Z2236,(R u125 Z3213 125)⟩,⟨Z472,Z1765,Z2371,Z3632⟩,⟨Z722,(R u98 Z1937 98),(R Z2697 u114 114),Z3833⟩,⟨Z1065,Z2083,(R u125 Z2944 125),Z3960⟩⟩,⟨⟨Z307,(R Z1388 u95 95),Z2266,Z3323⟩,⟨(R u79 Z544 79),(R Z1796 u97 97),Z2449,Z3716⟩,⟨(R u82 Z907 82),Z1988,(R Z2749 u119 119),Z3864⟩,⟨Z1129,(R Z2116 u97 97),(R Z2991 u50 50),(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,Z2174,Z3112⟩,⟨(R Z374 u16 16),(R Z1441 u96 96),Z2320,Z3495⟩,⟨(R u80 Z597 80),Z1867,Z2604,Z3771⟩,⟨Z963,Z2031,Z2859,Z3912⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,(R u29 Z1248 29),(R Z2218 u111 111),Z3177⟩,⟨(R u65 Z434 65),Z1546,Z2356,Z3578⟩,⟨(R u79 Z648 79),(R Z1901 u97 97),Z2656,Z3809⟩,⟨(R u82 Z1009 82),Z2057,(R (R Z2909 u119 119) u128 128),Z3939⟩⟩,⟨⟨Z247,(R u82 Z1325 82),Z2250,(R u63 Z3235 63)⟩,⟨(R Z509 u66 66),Z1777,Z2377,Z3641⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1944 98),Z2710,Z3840⟩,⟨Z1076,Z2093,(R u125 Z2956 125),Z4040⟩⟩,⟨⟨Z329,(R (R Z1393 u95 95) u123 123),Z2271,Z3328⟩,⟨Z548,(R u34 Z1802 34),(R Z2460 u16 16),Z3722⟩,⟨Z922,(R Z2006 u111 111),Z2757,Z3874⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3001,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1167,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨(R u79 Z335 79),Z1403,Z2283,Z3339⟩,⟨(R u79 Z556 79),(R u98 Z1836 98),(R (R Z2482 u111 111) u128 128),Z3738⟩,⟨Z936,Z2013,(R Z2779 u50 50),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R Z2191 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u80 Z387 80),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2330,Z3538⟩,⟨(R u80 Z610 80),Z1880,Z2630,Z3789⟩,⟨(R u18 Z972 18),Z2043,(R Z2881 u55 55),Z3917⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4167,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1271,Z2224,(R Z3199 u61 61)⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),Z2362,Z3591⟩,⟨Z681,(R u34 Z1910 34),Z2679,Z3823⟩,⟨(R u29 Z1025 29),Z2065,Z2922,Z3951⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1364 u31 31) u59 59),Z2256,(R u63 Z3269 63)⟩,⟨Z516,Z1789,(R u63 Z2388 63),Z3682⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z1979 u55 55),(R u125 Z2731 125),Z3848⟩,⟨(R u82 Z1107 82),Z2102,Z2969,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3087⟩,⟨Z342,(R Z1420 u32 32),(R Z2299 u61 61),Z3410⟩,⟨Z565,(R u98 Z1841 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3756⟩,⟨Z948,Z2019,Z2793,Z3886⟩⟩,⟨⟨⟨Z159,Z4153,Z159,Z159⟩,(R Z1233 u96 96),(R Z2195 u59 59),(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u80 Z396 80),Z1500,Z2339,Z3543⟩,⟨(R u29 Z626 29),Z1887,(R (R Z2645 u119 119) u123 123),Z3799⟩,⟨(R u18 Z985 18),Z2047,Z2897,Z3928⟩⟩,⟨⟨(R u65 Z231 65),Z1288,Z2232,(R u125 Z3209 125)⟩,⟨(R u65 Z452 65),Z1752,Z2368,Z3596⟩,⟨(R Z695 u16 16),(R u34 Z1922 34),Z2690,Z3829⟩,⟨(R u29 Z1043 29),Z2076,(R (R Z2935 u59 59) u61 61),Z3957⟩⟩,⟨⟨Z303,Z1370,Z2261,Z3318⟩,⟨Z528,(R Z1793 u97 97),(R u63 Z2399 63),Z3688⟩,⟨(R (R u80 Z829 80) u96 96),(R Z1983 u55 55),Z2736,Z3859⟩,⟨(R u82 Z1115 82),(R Z2112 u97 97),Z2978,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,Z2166,(R Z3095 u59 59)⟩,⟨(R u79 Z346 79),Z1429,Z2309,Z3488⟩,⟨(R Z590 u16 16),Z1855,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3762⟩,⟨Z960,Z2027,(R Z2802 u114 114),Z3906⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4157,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u29 Z1242 29),Z2205,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u1 Z421 1),(R u29 Z1509 29),Z2348,Z3574⟩,⟨(R Z640 u15 15),Z1898,Z2653,Z3805⟩,⟨(R u82 Z1000 82),Z2054,(R (R Z2906 u119 119) u128 128),Z3935⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),Z2240,Z3220⟩,⟨Z501,Z1766,Z2374,Z3635⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1938 98),(R Z2699 u114 114),Z3835⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z2086 u33 33),Z2946,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z310,(R (R Z1389 u95 95) u123 123),Z2267,Z3324⟩,⟨(R u79 Z545 79),Z1799,(R Z2457 u16 16),Z3718⟩,⟨(R u82 Z910 82),Z1991,Z2753,Z3866⟩,⟨Z1135,Z2117,Z2992,(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,Z2177,Z3113⟩,⟨(R Z378 u16 16),(R Z1442 u96 96),(R u125 Z2321 125),Z3496⟩,⟨(R u80 Z603 80),Z1868,(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R Z964 u81 81),Z2039,Z2870,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4161,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u29 Z1254 29),(R (R Z2219 u111 111) u123 123),Z3195⟩,⟨(R u65 Z437 65),(R (R Z1547 u93 93) u96 96),Z2357,Z3579⟩,⟨(R u79 Z657 79),(R Z1903 u97 97),Z2665,Z3810⟩,⟨(R u82 Z1011 82),Z2059,(R (R Z2910 u119 119) u128 128),Z3944⟩⟩,⟨⟨Z277,(R u82 Z1328 82),Z2252,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z510 u66 66),Z1778,Z2378,Z3642⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1948 98),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨(R u18 Z1083 18),Z2094,(R u125 Z2957 125),Z4041⟩⟩,⟨⟨Z330,Z1394,Z2273,Z3331⟩,⟨(R u79 Z550 79),(R u34 Z1811 34),(R Z2461 u16 16),Z3724⟩,⟨Z924,(R (R Z2008 u111 111) u119 119),Z2762,Z3875⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3003,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
