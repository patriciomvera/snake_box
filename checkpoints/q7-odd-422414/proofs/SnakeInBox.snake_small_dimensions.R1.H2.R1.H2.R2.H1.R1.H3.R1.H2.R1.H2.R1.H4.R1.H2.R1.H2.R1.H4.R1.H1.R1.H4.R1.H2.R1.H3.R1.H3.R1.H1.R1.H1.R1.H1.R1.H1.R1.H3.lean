import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1091955 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7852204085) (lf 53332555817045) (lf 3359055)) (node (lf 3422724115) (lf 4362575905) (lf 1071984270166769830) (lf 3441021)) (node (lf 53328528793629) (lf 15906513101) (lf 132507057856721) (lf 136351925076026)) (node (lf 58827026571307) (lf 14832804051) (lf 139104664527069) (lf 58827026571307))) (node (node (lf 11208417415) (lf 828762948696850582) (lf 139103322218701) (lf 3490139)) (node (lf 47830836371475) (lf 56630151012359) (lf 9150666052579048063144) (lf 117657945423896)) (node (lf 88521223381137) (lf 8191291231262545068174) (lf 134706483585203) (lf 131955220676686)) (node (lf 11879686315) (lf 122609976631447) (lf 17249018097) (lf 11879686315))) (node (node (lf 11476787339) (lf 1116994424494424216) (lf 1585320401323098144) (lf 3457383)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 1941613) (lf 524318)) (node (lf 1384611) (lf 132505178595533) (lf 139104933028053) (lf 1384611)) (node (lf 131403384971431) (lf 119311441764505) (lf 3375377) (lf 131403384971431))) (node (node (lf 43433863667727) (lf 68723570745373) (lf 1089997568963535010) (lf 3391859)) (node (lf 121506572230805) (lf 99739700883462732043010058) (lf 9298240007367613317292) (lf 1335360)) (node (lf 127005875364007) (lf 63228026216531) (lf 141303956185305) (lf 127005875364007)) (node (lf 132503030849705) (lf 1558296054712647754) (lf 3309867) (lf 132503030849705)))) (node (node (node (lf 1204363) (lf 16443154611) (lf 68725718605853) (lf 3490127)) (node (lf 10403111059) (lf 614467) (lf 62129454243913) (lf 3383707)) (node (lf 35736342749201) (lf 8707854109071898132620) (lf 141303419314353) (lf 14362001472)) (node (lf 96218878664843) (lf 16443449557) (lf 1153060609204256988) (lf 96218878664843))) (node (node (lf 13745036271623) (lf 101167352037526) (lf 8265136760400524181660) (lf 3375457)) (node (lf 100615582834823) (lf 118210990497927) (lf 1925227) (lf 10940022812)) (node (lf 123156108116120) (lf 8781650092016033906830) (lf 1099011914909499570) (lf 123159932829786)) (node (lf 15906250925) (lf 999917878962176150) (lf 3162371) (lf 15906250925))) (node (node (lf 13624500363) (lf 103916399583387) (lf 123710025212121) (lf 3441003)) (node (lf 50029725442067) (lf 15638077641) (lf 68727060930637) (lf 14630469662)) (node (lf 1482921) (lf 132506252353741) (lf 9298262528114529304756) (lf 1482921)) (node (lf 1071953480082866342) (lf 136903762043081) (lf 3522841) (lf 1071953480082866342))) (node (node (lf 113811198697611) (lf 139100906021037) (lf 1876195) (lf 3252619)) (node (lf 8117414157133615939724) (lf 981897982156300426) (lf 16040943847) (lf 16912769148)) (node (lf 1384489) (lf 120410953375891) (lf 1153058410180968664) (lf 1384489)) (node (lf 92484965266054652776169490) (lf 122610379350171) (lf 3350935) (lf 92484965266054652776169490)))) (node (node (node (lf 1105927) (lf 16443220149) (lf 123709890977997) (lf 3424599)) (node (lf 14161240211) (lf 1745097) (lf 66528037642313) (lf 123154966773776)) (node (lf 53328528777241) (lf 1504246261309063182) (lf 8892402629997261095088) (lf 1876032)) (node (lf 102816082649227) (lf 48934106587207) (lf 1139544861982818492) (lf 102816082649227))) (node (node (lf 900812294652559497) (lf 66524816023605) (lf 15101321423) (lf 3490145)) (node (lf 118209782145159) (lf 963883583378350214) (lf 1630362445917274154) (lf 126454307012636)) (node (lf 352291) (lf 44535523123217) (lf 66528306159701) (lf 136354475212896)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3326211) (lf 8707709976289488486540))) (node (node (lf 918828891648401546) (lf 103366643826842) (lf 9445746397716005126304) (lf 3375473)) (node (lf 102814874558603) (lf 1663051) (lf 139104127639757) (lf 15435874334)) (node (lf 1368103) (lf 132506252353681) (lf 1693419988130267192) (lf 1368103)) (node (lf 1450033) (lf 136903762026649) (lf 3473695) (lf 1450033))) (node (node (lf 82209907429036952849072140) (lf 532535) (lf 1892455) (lf 3449251)) (node (lf 2080595991) (lf 6241755211) (lf 16040911023) (lf 12214337590)) (node (lf 11342766217) (lf 1089988771796639890) (lf 1153058409375531192) (lf 11342766217)) (node (lf 102816619585683) (lf 122610245001371) (lf 3522881) (lf 102816619585683)))) (node (node (node (lf 13355786375) (lf 101717107957927) (lf 139103053766861) (lf 3359067)) (node (lf 954862087250813074) (lf 1630279) (lf 136904835915945) (lf 10200793112)) (node (lf 35736342700049) (lf 122609573945487) (lf 1666395641519816786) (lf 16241279040)) (node (lf 8633859947400709554314) (lf 1540278906820018198) (lf 17181819102) (lf 8633859947400709554314))) (node (node (lf 5033517067) (lf 136901614297269) (lf 1008928926708973774) (lf 3342691)) (node (lf 84628054252200188107210760) (lf 7047028807) (lf 8781713157805590528170) (lf 1335326)) (node (lf 1400995) (lf 62127843418129) (lf 139104933028083) (lf 1400995)) (node (lf 131403519221931) (lf 66526963769369) (lf 3514795) (lf 131403519221931))) (node (node (lf 43431850270727) (lf 68723839311931) (lf 63229100089443) (lf 3482023)) (node (lf 981870491076804746) (lf 58829979639883) (lf 132507057627309) (lf 16643981342)) (node (lf 127005338443943) (lf 8855446076609772716176) (lf 141303956283577) (lf 127005338443943)) (node (lf 62126769446929) (lf 9150562459341049888920) (lf 3309861) (lf 62126769446929))) (node (node (lf 7674566190327676371080) (lf 483359) (lf 1612345298024710182) (lf 3219847)) (node (lf 1318945) (lf 14027432139) (lf 1657386792527921200) (lf 119859250413626)) (node (lf 12416524425) (lf 5973385299) (lf 1711436585662906428) (lf 12416524425)) (node (lf 8929061900174174208146) (lf 999920078253801626) (lf 3293509) (lf 8929061900174174208146))))) (node (node (node (node (lf 1138823) (lf 12416622771) (lf 53332555817037) (lf 3408207)) (node (lf 5570256915) (lf 4362543153) (lf 1071983720075411622) (lf 3473789)) (node (lf 18144022437905) (lf 15906611405) (lf 132507057856689) (lf 138550948364346)) (node (lf 58827026554891) (lf 16443416787) (lf 139104664527037) (lf 58827026554891))) (node (node (lf 13355901063) (lf 101167352135846) (lf 139103322218653) (lf 3539291)) (node (lf 47830836371463) (lf 56630687883271) (lf 8855486620552901755048) (lf 123155503644696)) (node (lf 123705863938193) (lf 8781587041621250719886) (lf 133605898215603) (lf 133054732320846)) (node (lf 12684992683) (lf 118211661586583) (lf 17249018081) (lf 12684992683))) (node (node (lf 13624270987) (lf 33539064487979) (lf 1585320401323032608) (lf 3506535)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 68727060930667) (lf 548894)) (node (lf 1417379) (lf 123709085573321) (lf 139104933028021) (lf 1417379)) (node (lf 131403384971407) (lf 123709622509769) (lf 3490065) (lf 131403384971407))) (node (node (lf 96216999387275) (lf 103916399665309) (lf 1089999767986790562) (lf 3424627)) (node (lf 121506572230797) (lf 129207314800843) (lf 16175194347) (lf 14362632278)) (node (lf 127005338427527) (lf 63227757748243) (lf 141303956185273) (lf 127005338427527)) (node (lf 132503030849681) (lf 1558296054712647706) (lf 3162419) (lf 132503030849681)))) (node (node (node (lf 1335435) (lf 12685090997) (lf 53332555767837) (lf 3539279)) (node (lf 12013723795) (lf 811075) (lf 62129454243881) (lf 9663922192)) (node (lf 53328528793617) (lf 1695823) (lf 141303419117745) (lf 14630469696)) (node (lf 129204361732267) (lf 16443482325) (lf 1153060609204256956) (lf 129204361732267))) (node (node (lf 40133852274697) (lf 100617260679318) (lf 9298154428528259072156) (lf 3408225)) (node (lf 118207768879239) (lf 127008023109831) (lf 59930565173323) (lf 10469507100)) (node (lf 123156108116112) (lf 1712209) (lf 133605831098546) (lf 126458467762266)) (node (lf 12684992653) (lf 972895731106496662) (lf 3195139) (lf 12684992653))) (node (node (lf 7453250302387237781643) (lf 102816351084699) (lf 9445746397716005191888) (lf 3457387)) (node (lf 50031738724379) (lf 15638143177) (lf 68727060930605) (lf 15033171998)) (node (lf 1482925) (lf 123709085556881) (lf 9298276040562678857908) (lf 1482925)) (node (lf 1071953480082866318) (lf 119311441666201) (lf 3522845) (lf 1071953480082866318))) (node (node (lf 113811198697607) (lf 139100906021021) (lf 1908965) (lf 3375481)) (node (lf 2214846491) (lf 1053955576194228362) (lf 16040943823) (lf 102266258800686)) (node (lf 3825606697) (lf 133605092909203) (lf 1153058410180968632) (lf 3825606697)) (node (lf 102816619602099) (lf 121510733439131) (lf 3375425) (lf 102816619602099)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 139103322218715) (lf 3473751)) (node (lf 14161436819) (lf 1745101) (lf 66528037642281) (lf 131951059927056)) (node (lf 35736342732817) (lf 1504246261309030414) (lf 9445818464107209818288) (lf 15435874368)) (node (lf 129205167055019) (lf 1540279456911474758) (lf 2105583) (lf 129205167055019))) (node (node (lf 1138699) (lf 66524816023593) (lf 14967070935) (lf 3514795)) (node (lf 963853893275631750) (lf 1035941177416278150) (lf 1630361895557480490) (lf 133051376877596)) (node (lf 417827) (lf 62128917192783) (lf 68727329415253) (lf 138553498501216)) (node (lf 1433647) (lf 66526963769431) (lf 3350935) (lf 1433647))) (node (node (lf 918828892453732493) (lf 103366643761306) (lf 9445746397715736690848) (lf 3408241)) (node (lf 120409073885339) (lf 50033081294923) (lf 139104127639725) (lf 15704342558)) (node (lf 88858040197222780681601030) (lf 8855378520966094717072) (lf 1693419988130136120) (lf 88858040197222780681601030)) (node (lf 62126769446959) (lf 136904298930377) (lf 3522847) (lf 62126769446959))) (node (node (lf 82209907429036952849072136) (lf 532527) (lf 1612345848116297798) (lf 3506553)) (node (lf 2080595983) (lf 7315497035) (lf 16040714415) (lf 12482773050)) (node (lf 15637749927) (lf 1089990970819895442) (lf 2072701) (lf 15637749927)) (node (lf 133603213631667) (lf 120410684874907) (lf 3547567) (lf 133603213631667)))) (node (node (node (lf 10134610055) (lf 101717107957911) (lf 139103053766813) (lf 3391835)) (node (lf 954862087519248530) (lf 56630151028807) (lf 136905372803273) (lf 10939990040)) (node (lf 53328528744465) (lf 113813078204559) (lf 1666395641519816754) (lf 16643981376)) (node (lf 1417261) (lf 119311441748119) (lf 17249050873) (lf 1417261))) (node (node (lf 9597722763) (lf 101717107875993) (lf 1843297) (lf 3359079)) (node (lf 119309428007049) (lf 5973352521) (lf 1071986469458493610) (lf 11677319198)) (node (lf 1466531) (lf 62128917192777) (lf 136905641320661) (lf 1466531)) (node (lf 131403519221927) (lf 66526426767385) (lf 3547567) (lf 131403519221927))) (node (node (lf 25840603766799) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 1286173) (lf 50033081278475) (lf 139104127393965) (lf 16912449566)) (node (lf 100616656707719) (lf 1728595) (lf 136905641238745) (lf 100616656707719)) (node (lf 97318524526737) (lf 9150593986187708924056) (lf 3326245) (lf 97318524526737))) (node (node (lf 7674638247921714299016) (lf 450591) (lf 127008828350631) (lf 3375485)) (node (lf 18144022470681) (lf 14832738507) (lf 1657386792527724592) (lf 126456320278586)) (node (lf 15637881001) (lf 7852433491) (lf 1711436585126035516) (lf 15637881001)) (node (lf 1482805) (lf 990912328639266970) (lf 3342661) (lf 1482805))))) (node (node (node (node (lf 1204359) (lf 12685058227) (lf 68725987057755) (lf 3440975)) (node (lf 10403094675) (lf 4362477601) (lf 1908841) (lf 3506557)) (node (lf 35736342749209) (lf 14832738445) (lf 141303419347121) (lf 548928)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 139104664395965) (lf 90067113590792198824411146))) (node (node (lf 13356032135) (lf 101167352135830) (lf 139103053717661) (lf 3244381)) (node (lf 84022336846697872777953286) (lf 118211393167559) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 123705863905425) (lf 8781650092566125297806) (lf 134156727894194) (lf 123159664394326)) (node (lf 15906218155) (lf 122609976533143) (lf 17248952545) (lf 15906218155))) (node (node (lf 11476885643) (lf 103916399648939) (lf 1585320401054597152) (lf 3359083)) (node (lf 1269787) (lf 13490512009) (lf 62129722712141) (lf 13825064990)) (node (lf 1482915) (lf 132506252353743) (lf 136905641074869) (lf 1482915)) (node (lf 131403384938639) (lf 136904298930391) (lf 3522833) (lf 131403384938639))) (node (node (lf 96216999387271) (lf 139100906021045) (lf 827491) (lf 3473779)) (node (lf 121508719730829) (lf 129206509461643) (lf 16175194319) (lf 14631067738)) (node (lf 127005875298439) (lf 63228026183699) (lf 141303956054201) (lf 127005875298439)) (node (lf 1080961228892078224) (lf 1558296054712582170) (lf 3277107) (lf 1080961228892078224)))) (node (node (node (lf 1335443) (lf 16443187381) (lf 68725987057693) (lf 3359063)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 66527500755017) (lf 9664200720)) (node (lf 53330676293663) (lf 44535523139655) (lf 9445818464107210014928) (lf 15033172032)) (node (lf 102815948431499) (lf 14832803989) (lf 1153060609204125884) (lf 102815948431499))) (node (node (lf 900812294115631238) (lf 1515577) (lf 15101321435) (lf 3440993)) (node (lf 118209782161559) (lf 127007486173319) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 123156108083344) (lf 62127843434573) (lf 2007157) (lf 133055537627226)) (node (lf 15906349229) (lf 999917878962077846) (lf 3260675) (lf 15906349229))) (node (node (lf 9887797121270329483274) (lf 846779546229620890) (lf 8302034753247350751392) (lf 3506539)) (node (lf 50029859659787) (lf 14564270217) (lf 139104396091627) (lf 827422)) (node (lf 1876141) (lf 132506252353737) (lf 2039929) (lf 1876141)) (node (lf 1071953480082833550) (lf 136903762043033) (lf 3408159) (lf 1071953480082833550))) (node (node (lf 927820697673220230) (lf 1135011022027194524) (lf 1941733) (lf 3408249)) (node (lf 2214846487) (lf 1053962173263995018) (lf 16040943791) (lf 11677466670)) (node (lf 11879653543) (lf 133605361344659) (lf 1153058410180837560) (lf 11879653543)) (node (lf 100617462112403) (lf 121510733373595) (lf 3440961) (lf 100617462112403)))) (node (node (node (lf 4765048839) (lf 3825655859) (lf 123709890977949) (lf 3490135)) (node (lf 15944596496403) (lf 1876181) (lf 136905372803303) (lf 133050571571216)) (node (lf 53328528777233) (lf 1504245711217672206) (lf 9445818464106941382832) (lf 15704342592)) (node (lf 129204361715851) (lf 1540279456911474710) (lf 2105567) (lf 129204361715851))) (node (node (lf 2885787659) (lf 66524816023577) (lf 14967070927) (lf 3539297)) (node (lf 1253401) (lf 1035945575462789254) (lf 1071986469458690250) (lf 138548935098396)) (node (lf 811043) (lf 53331750412305) (lf 68727329415221) (lf 133056342933606)) (node (lf 97318524510375) (lf 53332287348761) (lf 3449251) (lf 97318524510375))) (node (node (lf 1171471) (lf 102816283967642) (lf 9445746396616225063072) (lf 3441009)) (node (lf 120409073868947) (lf 58829174317131) (lf 130307900154029) (lf 16107044894)) (node (lf 100617059377319) (lf 8855446076609906966672) (lf 1693419987324829752) (lf 100617059377319)) (node (lf 62126769446957) (lf 136904298930329) (lf 3178789) (lf 62126769446957))) (node (node (lf 114910844559497) (lf 532511) (lf 1612345848116297766) (lf 3539321)) (node (lf 2080563215) (lf 6241787981) (lf 1974385) (lf 113262180548666)) (node (lf 12416589993) (lf 1089990970954113170) (lf 1711436585663037532) (lf 12416589993)) (node (lf 133602945163411) (lf 999920078253867210) (lf 3178821) (lf 133602945163411)))) (node (node (node (lf 11208351879) (lf 101717107859607) (lf 139103322218709) (lf 3440987)) (node (lf 1237015) (lf 56630687899719) (lf 136905372803241) (lf 102264782405656)) (node (lf 53330676293657) (lf 122609439662223) (lf 1666395641519685682) (lf 16912449600)) (node (lf 3020251149) (lf 122610110881943) (lf 17249050865) (lf 3020251149))) (node (node (lf 10403029131) (lf 136901614297257) (lf 53332287299617) (lf 3408231)) (node (lf 7969822190145161576596) (lf 99135754527527676485877768) (lf 1062978719843958954) (lf 12214255646)) (node (lf 1859747) (lf 62128917192721) (lf 136905641320629) (lf 1859747)) (node (lf 131403519221903) (lf 123709622509781) (lf 3383707) (lf 131403519221903))) (node (node (lf 43432789811215) (lf 68723839311901) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 51131384569877) (lf 58829174300683) (lf 8855504637150434525356) (lf 11678277678)) (node (lf 127005875314855) (lf 63228026200147) (lf 136905641238713) (lf 127005875314855)) (node (lf 132503030849709) (lf 1794139) (lf 3211559) (lf 132503030849709))) (node (node (lf 7674638256168252833928) (lf 385055) (lf 1071984270166999206) (lf 3391869)) (node (lf 18144022470673) (lf 15906480331) (lf 1657386792259289136) (lf 131953878499386)) (node (lf 8560118009301034123400) (lf 5704933397) (lf 141304224719037) (lf 8560118009301034123400)) (node (lf 4094074931) (lf 999919527894007962) (lf 3375433) (lf 4094074931))))) (node (node (node (node (lf 1335431) (lf 12148170901) (lf 53332555816989) (lf 3457359)) (node (lf 12013707411) (lf 11806208974138999439392) (lf 66528037642343) (lf 3539325)) (node (lf 53328528793625) (lf 15906480269) (lf 132507057660081) (lf 13825065024)) (node (lf 102816082665643) (lf 14832836821) (lf 139104127525053) (lf 102816082665643))) (node (node (lf 7305658333200028598407) (lf 828762948696850582) (lf 139103053652125) (lf 3318163)) (node (lf 100615582834835) (lf 113812943986823) (lf 9150666052578913616040) (lf 10469228572)) (node (lf 88521156264080) (lf 8781650092566125265038) (lf 134156727763122) (lf 136353804124246)) (node (lf 12685025453) (lf 999917878962176198) (lf 1157563659344281824) (lf 12685025453))) (node (node (lf 13624369291) (lf 103916399648923) (lf 12986944727638820388896) (lf 3391851)) (node (lf 50029859676187) (lf 14564335817) (lf 62129722712109) (lf 14362001438)) (node (lf 1417385) (lf 123709085573265) (lf 9150688575524852891828) (lf 1417385)) (node (lf 792729753094504590) (lf 123709622509721) (lf 3211543) (lf 792729753094504590))) (node (node (lf 113811198713999) (lf 103916399599773) (lf 860261) (lf 3506547)) (node (lf 6936696433977169445004) (lf 129207314768011) (lf 16175194287) (lf 16241680498)) (node (lf 8486285992611741450374) (lf 133605361377491) (lf 136904835801273) (lf 8486285992611741450374)) (node (lf 1466419) (lf 1558295504352788506) (lf 3326259) (lf 1466419)))) (node (node (node (lf 89070240874630) (lf 12685058197) (lf 105181121517887267174711324) (lf 3408215)) (node (lf 12013756563) (lf 1679561) (lf 66527500754985) (lf 113259361976336)) (node (lf 35736342732825) (lf 1504246261309063238) (lf 9445818464107210014896) (lf 827456)) (node (lf 129205167038635) (lf 1761367) (lf 1153060608667254972) (lf 129205167038635))) (node (node (lf 900812294652502150) (lf 66524279136281) (lf 15101321431) (lf 3473761)) (node (lf 118209782145171) (lf 127008023044231) (lf 1630362445917470762) (lf 123155772080156)) (node (lf 319523) (lf 62127843434569) (lf 68727597867123) (lf 138553095848026)) (node (lf 15906218125) (lf 999917328870719638) (lf 3293443) (lf 15906218125))) (node (node (lf 86321394720907) (lf 103366643826858) (lf 9445746397716005191840) (lf 3285391)) (node (lf 102814874558611) (lf 15638012041) (lf 132507057873069) (lf 1875998)) (node (lf 1026919682631073954) (lf 123709085524113) (lf 1693419988130267224) (lf 1026919682631073954)) (node (lf 1071952929991475342) (lf 136904298930389) (lf 3440927) (lf 1071952929991475342))) (node (node (lf 1187857) (lf 532539) (lf 2007269) (lf 3424633)) (node (lf 2214846479) (lf 1679437) (lf 16040911055) (lf 15369355310)) (node (lf 12416524455) (lf 981902380739747986) (lf 1121530463204868280) (lf 12416524455)) (node (lf 102816485367955) (lf 122610245066907) (lf 3473729) (lf 102816485367955)))) (node (node (node (lf 10134560903) (lf 30239992635415) (lf 139103053766869) (lf 3539287)) (node (lf 29139004497941) (lf 125358554317000) (lf 136904835915977) (lf 85772107743256)) (node (lf 53330676293661) (lf 114912858300559) (lf 1990771) (lf 16107044928)) (node (lf 129205167022219) (lf 1540279456911376406) (lf 1958111) (lf 129205167022219))) (node (node (lf 5033385995) (lf 101717107974297) (lf 14967038159) (lf 3162467)) (node (lf 84628054252200188107210772) (lf 5436416071) (lf 1071986469458690218) (lf 286750)) (node (lf 1368227) (lf 62127843434513) (lf 68727597867093) (lf 1368227)) (node (lf 97318524510351) (lf 66526426882073) (lf 3482023) (lf 97318524510351))) (node (node (lf 17043571204107) (lf 1548349) (lf 1859683) (lf 3457393)) (node (lf 120409073868939) (lf 58829979623499) (lf 139104396091597) (lf 16241279006)) (node (lf 96218610196615) (lf 8855446076609906933904) (lf 141303956283625) (lf 96218610196615)) (node (lf 62126769446953) (lf 136903761928345) (lf 3195173) (lf 62126769446953))) (node (node (lf 6493974569610265067656) (lf 483375) (lf 1612345848116068390) (lf 3187075)) (node (lf 10551681742394114621454) (lf 7315496973) (lf 1657386792527921232) (lf 117660227125306)) (node (lf 15637815465) (lf 1744981) (lf 1711436585663037500) (lf 15637815465)) (node (lf 133603213598867) (lf 999920078253867162) (lf 3227973) (lf 133603213598867)))) (node (node (node (lf 13355835527) (lf 100617327796375) (lf 123709890928797) (lf 3473755)) (node (lf 47830836387863) (lf 56630687948871) (lf 136904835670185) (lf 10201071640)) (node (lf 53330676293649) (lf 8781650092566125297862) (lf 1666395090623021106) (lf 126457662455886)) (node (lf 4094042157) (lf 119311441649815) (lf 17249050849) (lf 4094042157))) (node (node (lf 10403045515) (lf 136901614297241) (lf 1585320401323098192) (lf 3424615)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 1071985919098699946) (lf 12482723870)) (node (lf 10773348927599370633250) (lf 123709085573325) (lf 139104664576181) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 136903762043093) (lf 3293453) (lf 96218744414351))) (node (node (lf 43433863553039) (lf 68723570810909) (lf 1053968771944571042) (lf 3359091)) (node (lf 85835946946058649289785356) (lf 58829979607051) (lf 9298226494919463764140) (lf 524323)) (node (lf 100617059360903) (lf 63227623530515) (lf 136905641107641) (lf 100617059360903)) (node (lf 97318524493969) (lf 51133398278219) (lf 3162411) (lf 97318524493969))) (node (node (lf 1204243) (lf 4362575929) (lf 1044962122311188646) (lf 3416479)) (node (lf 35736342749213) (lf 14832771277) (lf 132507192074449) (lf 133053390143546)) (node (lf 1400875) (lf 14564368595) (lf 141304224522429) (lf 1400875)) (node (lf 4094107701) (lf 1810525) (lf 3162443) (lf 4094107701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5a39bc333061d 0xafc1924739858e 0xa64239473b8652 0x1cfe344863a8e7b) (w 0x17c23a0c2750db1 0x31412845f18b76 0x1d16338866e8e87 0x195633786710ca9)) (q (w 0xa5a3a3c55109fa 0x19c431643cb8796 0x11143a5c66f0e93 0x153a3a7c5530e9b) (w 0x9c435e4751890e 0x1cfc335475384ea 0x121c3a884730eab 0x17e431385d88eaf))) (q (q (w 0x19022ecc28d027e 0x1d6623c86418b6e 0xfd23adc16f0449 0x1a2432842e385c6) (w 0x16ee2dd85d28ebb 0x73a2e1c6330b85 0x7cc11245d38326 0x2a40af82288ebf)) (q (w 0x1d8e0f9824e8ec3 0x1d9619e811b0889 0x1d9e378827b0d81 0x1c2434f83a9015a) (w 0x16541d883b30772 0x2ae05583ac8ed3 0x574240817b0445 0x424348476b8b26)))) (q (q (q (w 0x19dc2f14109821a 0x1a46106854a8bc7 0x13dc31dc75d0c75 0x155432a84f88edb) (w 0x1dbe26184870cab 0x1dc60e580430975 0x1dce0d181a50b15 0x1c2c38684130e39)) (q (w 0x1dde0b0847c8eeb 0x1de638e826b0de5 0x1dee33e867f0c55 0x19ea371c6e3001d) (w 0x18cc318477d8b7a 0x181e32c86068eff 0x1862304c6330c11 0x1e0e31487818d12))) (q (q (w 0x19ea372c6e5001d 0x1ba400747858f02 0x1b86370800e8dd3 0xa5a155c2ab063d) (w 0xf2a3c3c421083a 0x13cc2cc43c18782 0x1c1c27986ec8797 0x1e2e19f82968f13)) (q (w 0x173c3c6c6710c21 0x18323c7c3970b9f 0x1e46335860d8d12 0x1e562a98793872e) (w 0x1e5e13782790d81 0xe5c3ccc78d0c09 0x6240e5479b8626 0x1e7620c82968313))))) (q (q (q (q (w 0x19f23cfc60d0c51 0x5cc0a7467d8cfe 0x16e431884428f43 0x1e3e3c780f68b73) (w 0x16ce09f85b30bb5 0x176e0c88069039d 0x3c3d1c03f039d 0x94c127808f0432)) (q (w 0x14f43d047a5830e 0x4dc2b6857108de 0x944022824e8a7b 0x4dc09d822a8f43) (w 0x1ea60c981c88f4f 0x154a3d5c1930975 0x10c42cc47ad8cd6 0x1ec634486008f5f))) (q (q (w 0x1ed618987b38c52 0x186a3dbc34d0f0d 0x1ee6307861b8cfe 0x1edc36a47bb87c6) (w 0x17423dbc6cf0db6 0x190430947bd8c0e 0x1baa3dfc39708ee 0x1afa375c6bb04f2)) (q (w 0x9de375827d04ee 0x1202375c6710c09 0x73a3e0c16109e2 0x7cc35f47c382c2) (w 0x1afc2ed800e8f8b 0x121c38b47c789e6 0x1f262d185a50e36 0x1aea3e5c3610e31)))) (q (q (q (w 0x1bb23e6c6c104e6 0x1bb63e6827504fa 0x94a3e6c48708ed 0x1e8e2cb81910f46) (w 0x3a36ec6dd001d 0x38404d47a78f4e 0x1c1a042c085071a 0x1b4a070c7090f36)) (q (w 0x26a3cdc6d708b2 0x6440e5409b840e 0x4dc0b3420780d2 0x143c16484a482cf) (w 0x11bc2b547cf8a26 0x7c411247d188d6 0xd623eac0a70fa7 0xc9c19482c705f2))) (q (q (w 0x1f5e2db865686b3 0x102439447d989fa 0x12ea394c6af0e66 0x1382399c1a3035a) (w 0x19123edc46d0602 0x1f7e33587dd8d12 0xbb2331c6710cc5 0x1a2432f42f985f2)) (q (w 0xff417d82ea8d13 0x7c412847e187ee 0x1f9634486508fc7 0x15523bec77d0cbd) (w 0x16d434047e78cd6 0x137a2dac66f0af2 0x82c12844df88da 0x19f4336466f8406)))))) (q (q (q (q (q (w 0x16a633b85a88cdb 0x60c09f80010baa 0x14c42a941818302 0x1a0629786d88307) (w 0x19aa3f4c67f0cc1 0x146a3f5c51b0d12 0x11e232fc5bd0cbe 0x19fc31e47ed82a2)) (q (w 0x1a0436d46618cc2 0x1fbe15f82b48d03 0x19162de8645095d 0xc9a3f8c67d0ca5) (w 0x1fbc19247f38046 0x14bc2bc47ef8652 0x4f423484608feb 0x11402384be88c3))) (q (q (w 0x10402184be8fef 0x111c3a585548ff3 0x1ff626684b68ff7 0x17ba300c75d0c01) (w 0x13f22dbc6570b6e 0x105c3ce4657867a 0x1d761c48546882f 0xfda3cec52d0b19)) (q (w 0x196432547ff81aa 0x68c0d381ca8c97 0x5b60b681ca8cb3 0x162a323c67f0c8d) (w 0xe0c1b8467f8a5a 0xcf424387fa9003 0x17d433b85fe8ff7 0x1c5a170c28d05c2)))) (q (q (q (w 0x130c2bd45ff8a2a 0x20162c7871c9007 0xea4403c2c10565 0xd9c1fe4809875e) (w 0x203626184fa9017 0x59a338c6710c7d 0x13bc155475b8eb6 0x203e2b8871a8557)) (q (w 0x14b429785690e35 0x144c0bb84a49023 0xb3414b450d8a1a 0xebc38442cd8712) (w 0xef41e182969027 0x8bc11486f0902b 0xf4c14b422f845a 0x1eb629787ac8de3))) (q (q (w 0x90240bc1e70455 0x13a42304819828e 0x8342a444bd897a 0x1bca40dc5690ae2) (w 0xedc2a9481d84a2 0x208622c8714903f 0x15a2411c56d0e35 0x128a412c4850a5a)) (q (w 0x209e2b4856d02f6 0x8aa1a1c3430f15 0x1a6c007475b8eb6 0x16f433d857a8d37) (w 0x42d485f48b7b 0x13b422f45a9851a 0x8442a5478b89e2 0x50400748298b0a))))) (q (q (q (q (w 0xd361a682968283 0x952415c1f30455 0xe242c4482d83e6 0x117e234845e905f) (w 0x1112418c2c10561 0x18cc32d4833867a 0x2ae1e080aa906b 0x14aa41bc4130b19)) (q (w 0x11ec230483983e6 0xb4c16d85a888f7 0xb2415f848085a7 0xfd402382ea85b7) (w 0x14842a3483b87ee 0x48c1a945218412 0xa4c148844b089e 0xd4e2de86188247))) (q (q (w 0xba227c4c30959 0x111200cc019058a 0x1bc2017c3970f3e 0xd241a645bd879e) (w 0xb6406383e48693 0x824108824e869b 0xee43a685548c33 0x5b40e746f1890e)) (q (w 0xfc192416d89e6 0x1e0c220474d808e 0x20d4318483d87c6 0x20fe0f98524906b) (w 0xcee244833b09ed 0x1102420c25704a5 0x13da308c6110e92 0x65c41647498666)))) (q (q (q (w 0x21161dc84409087 0x8a2423c0890eb5 0xa32424c15b0476 0x1d542aa45fb8bf6) (w 0x11ca425c48708e6 0x16842cc476d8eda 0x18563198614909b 0x213e1d380230751)) (q (w 0x15ea18fc32b063d 0x110431886330d0a 0x1cdc30084f68c63 0xacc1d347378666) (w 0xad41914851909e 0x209a429c597086e 0x59a42ac5a3078a 0x59e11182250042))) (q (q (w 0x215e18183010895 0xa3431b86770be9 0x18de24384728beb 0xe5242cc1750451) (w 0x11f242dc62d0f1a 0x17dc146485d82ba 0x13dc3f885748bef 0x2186108825090bf)) (q (w 0x128a431c4eb0b31 0x14b42bc486582e6 0xa362fc828c90cf 0x11022fcc74b0a9d) (w 0xf1442848698202 0x21b62ce859890d7 0x21be18887b30885 0x1ed4222487180ba))))))) (q (q (q (q (q (q (w 0x1886319862090e7 0xff2319c4e30b31 0x41c017487581ae 0x1241744877813e) (w 0x18fa43cc4b7096a 0xa7c187463f8dd6 0x21ee0a884748dd7 0x21f611280210445)) (q (w 0x95443fc04705d1 0x21c04d48818976 0x26e09e845e810f 0x151a0fcc13b03f1) (w 0x11bc2a4445f88de 0x118e09e84628a8f 0x1a420ccc1390331 0x11bc2a5454988de))) (q (q (w 0x137623684dc8a97 0x128a250c46b0941 0x11ac25344a388d6 0x138623684e0894f) (w 0x202a252c46b0949 0x10dc15546918866 0xb3623782cc8557 0x1e2a3aec46f0eb9)) (q (w 0x11bc290478b827a 0x202e1c588288a43 0x54a099c13303d1 0x4c40c2412f825e) (w 0x61609a845a82a7 0x81a09ac13508b9 0x2a442441e989e6 0xb8e21a82e2840f)))) (q (q (q (w 0x48a117c235045d 0x1ae43e34123883e 0x6060988180883f 0x1e92144c28905a5) (w 0x16bc00042d38286 0x11762d8800088b7 0x22d5c5ab0001 0x175409f40018b5a)) (q (w 0x4fe2eb813e8b5b 0x171215ec5fd0579 0x17cc2e445af8be6 0x17162f985ca8b63) (w 0x16aa2e4c6770bbd 0x19e409f45ab8cf2 0x172e33485f6827f 0x16fa000c64f0001))) (q (q (w 0x189c22d45bf8c4e 0xa36313828c88b7 0x11722eac5e90bcd 0x4dc007445d8bd2) (w 0x5160a2800e826f 0x3a09ec13d001d 0x4ec00741398272 0x50e0a1800e8277)) (q (w 0x3a2ebc6b9001d 0x1aa400745df8dce 0x1e003814e801f 0x53a005c00b029d) (w 0xa2c0c2400d801a 0x4d61458134829f 0x4d20a7c465029d 0x11a4231413588ca))))) (q (q (q (q (w 0xa2e234878a830b 0x202a231c3830a41 0x167c41b446588de 0x179e16c86ea8a43) (w 0x4ea2f4c61b0c05 0x17622f9c00b000e 0x123c2ec42bb8576 0x1140cc448f891a)) (q (w 0x17f60d1826c8bef 0x189e29283830a55 0x193e2c681ad09b9 0xd32334c78507c9) (w 0x16dc14346778812 0x149c2a482248b6f 0x13ec3f885768cf3 0x3400386dc8d53))) (q (q (w 0xd6c29346b98016 0xabe15783ae8dbb 0x1464373c6630c09 0x16415083128dd7) (w 0xa261b2828880b3 0xc42150c5e907c1 0x18f21b2c51b0dce 0x1e141f146e78cfa)) (q (w 0xf8c3dc83948f0b 0xd841db809f0f17 0xf8431086428f4b 0x1f1e16c829f08e6) (w 0x96c06587850af1 0x146425585748197 0xc52255c67d07c2 0x17c4143480b8c0e)))) (q (q (q (w 0x166241bc6871053 0x173c07b484989d2 0x220e00e81368b9f 0x9742dac5b50aa5) (w 0x184a442c52f0812 0x11641c984ad0c96 0x221e1b082d9053e 0x11643a887df089d)) (q (w 0x1743c748898a5e 0x1024065478f853e 0x132c26485d88197 0x17660f3851a8997) (w 0x1622445c43110c5 0x222a327c5410c9e 0xa7c239488b8b46 0x223e20483e2911b))) (q (q (w 0x198c30e4891818e 0x225614c83ae9127 0x1ae244bc01f075d 0x109c14b46b98dde) (w 0xe1c4174425884a 0x1bbe2618574884f 0xeb41d3808d06e5 0x144c164850e905f)) (q (w 0x226e29f85249133 0x103e2e58625081d 0x1102157c0b1055d 0x18962bc85cb8ef6) (w 0xfe2377c52f0ddd 0xfea44ec0d705ce 0x117a44fc0d705ce 0x18341ca48a18412)))))) (q (q (q (q (q (w 0x120c161847c9147 0x9541348198914b 0x216e42d8440914f 0x65c454c0d104a5) (w 0xfe404883709157 0x16941a48450915b 0x22be14f839288a3 0x13da458c2570af1)) (q (w 0xfe2264c32d0992 0x7cc11142eb85d6 0x22d63de83109167 0x7e245bc60109f5) (w 0x7e611582290406 0x22e61b180a10731 0xefe1e483bf052d 0xf461eb83d1052d))) (q (q (w 0x1ce245dc38b1035 0xfd239cc38705fe 0x8e42b543f5915a 0x1632456c59b0a86) (w 0x22f62cd854304ca 0x17262d685c902a5 0x13da45fc1f10455 0x18bc3eb8575104a)) (q (w 0x15b2412c62b0cfa 0x7ac12848c18472 0x8442a348c384c6 0x231e11e8570918b) (w 0x5242a348c98932 0xd7414448cb8946 0x11043c183e48513 0x22be1b088ae8f07)))) (q (q (q (w 0xa5a466c77f0889 0x7cc12848cf85fe 0x4d62fa813491a3 0x128a0b3c1f302cd) (w 0x150441345f582ee 0xe0c17148d38522 0x193c14b42e38716 0xcf408a84428c9f)) (q (w 0x235e41a84fa91ab 0xa9614882a5105d 0xeba3a5c74b0881 0x75c2d948d986b6) (w 0xb9419241d583aa 0xdac05783a891b7 0x237e10d83ac91bb 0x149a458c52d1161))) (q (q (w 0x7cc33c48e18a5a 0x17962f281328cf3 0x22c612888b10a4d 0x238e27b88350889) (w 0x1112472c37f06e5 0x185433345f98bf2 0x23a6180829691cf 0x13f2475c29309b9)) (q (w 0x23b619e8833106a 0xe4a477c3610729 0x10441fa48f186c2 0x17ea1fac5bd078a) (w 0x1ce42b444118baa 0xb6415085e68bab 0xcfe19f85bc8543 0x151a318c40d0c61))))) (q (q (q (q (w 0x235c41947398712 0x103431248d7867a 0xd7c10a813291e7 0x178c0a785190a36) (w 0x132c2d985ad0c72 0x85629785b4829f 0x96c2498491029d 0x153c3a8826104be)) (q (w 0x15e437785750aa6 0x19f431486890a5e 0x53e31687450c56 0x96e010808d026d) (w 0x97e25d85050395 0xeb21afc19104a5 0x9521e3c595078e 0x165446d44918326))) (q (q (w 0x1a419244938b26 0x1462265c5930b2a 0x34c12945ad8a5e 0x18e6203883c8bc7) (w 0x72a3a8c0650399 0xd843dd48db83ba 0x18343f347bb91e2 0x23d61ca84850fcf)) (q (w 0x1ee61f387b90725 0x12fc25b82fd05d1 0x23e616887aa91ef 0x9423d9c7b30621) (w 0x1d5423b48fb83ee 0x5640e447558aaa 0x94c047824e82b3 0x23fe18184ba91fb)))) (q (q (q (w 0xc605d81790061 0x209a05dc8bb0ad1 0x146240dc81b1196 0x7743e748278cc2) (w 0x198428d48bb828e 0x69c102826c9197 0x240e10f82549203 0x4ea472c8e50759)) (q (w 0xe0446749058116 0x233e15f83fd07f2 0xc9a483c50b0b31 0xd9c29542f985f2) (w 0x1634154841686cf 0x146c1ad852d075e 0x8a2154c4590a3e 0x1f64332490982c2))) (q (q (w 0x242e18184e08fb3 0x233e19488cf0649 0x111a486c64b0965 0xeb2223c80d106a) (w 0x18f2487c2cb0586 0x244623c84b30c8e 0x244e3fa866d0aa1 0x15ba48ac5851189)) (q (w 0x7c40349178946 0x1382403c3af0752 0x7c2414919835a 0x229c128491b803a) (w 0xdc41c083f8914f 0xffc1fc491d90ea 0x19b63368576923f 0x205a490c08d0a4d)))))))) (q (q (q (q (q (q (q (w 0xe2c2b6481782a2 0xcfe2d18343067e 0x137229cc539107d 0x163412781a50842) (w 0xbf425f49238b16 0x1843454925896e 0x16c347405f80be 0xc4a02dc05f0d8a)) (q (w 0xccc347405f853e 0x1a3e19b84fc80c3 0x1112471c33311c5 0x24a619989278f66) (w 0x1a32495c4ed0dd9 0x24b638686c10216 0x24be27184cf096d 0x1cda498c1cb0dd9))) (q (q (w 0x1b4436286cb053e 0x21fa39bc6c70daa 0x92c49284bf07e6 0x12dc48c825287e7) (w 0xfce1f9887f924a 0x9d437687890391 0x116c2f0491984fa 0x16fc2f0445b82a6)) (q (w 0xd601a8153009a 0xf94026c5e90621 0x4e409b81c88b7f 0x20f22f4c00b000e) (w 0x13cc41d49338766 0xfc441483b8b2e 0x23f4441c1cb0392 0x17a600685e8926b)))) (q (q (q (w 0x61c49ac93504a5 0x1d9a49bc6cf0bd2 0xc5c22647538ea6 0xe241c587ab1102) (w 0x19e4293809b0526 0x11362c985951072 0x113436b86811225 0x1bb436a85a7090e)) (q (w 0x1b643cb86bf0ea6 0x1b1a226c6d10db6 0x16541d883b30752 0x16d447086d68ecf) (w 0x11da2dac409110a 0x1e0439f83e30722 0x1a2c0ec82870bd6 0x113424380f9024a))) (q (q (w 0x1b2c36385a50daa 0x16d41d887670752 0x35404886c90812 0x1b4412a80c51106) (w 0x5440b0821d0432 0x6b436d86a70392 0x9a432c82670346 0x8b449b85e904ae)) (q (w 0x1afc11d82370dda 0x1d4c11f86d90f2e 0x164c2ca86c10d9e 0x340d382d2824b) (w 0x23e418841a3800a 0x130c3d8844d8da6 0x44c14386a90bd6 0x11322dac33704ba))))) (q (q (q (q (w 0x19943eb8607101a 0x34c36483610a3a 0xcdc29785b50d4e 0x246c14f86d0889b) (w 0x12ec3d881850626 0x24a441982d10c52 0x167c3658767023e 0xebc363844d0db6)) (q (w 0x15436b85930b2a 0x1ac3628337003e 0xfac1c083728b6b 0x11341e386c687d7) (w 0xfac2c886db0b4e 0x1ac36285b508c6 0x73c36b8055003e 0x1a2c36a81e703e6))) (q (q (w 0x774127815f0152 0x6840d482d303b6 0x1b0411f86d9045a 0x164c09281a303a2) (w 0x8ec3cb86bf0d9e 0xf1e3768753046e 0x1b3c003800b0bad 0x69c1e382528b6b)) (q (w 0x4940d185b50342 0x8ec11b86ed0b26 0x1b3c3cb86bf0ea6 0x94c0c385b4824b) (w 0x1d1a0d1c6cf0346 0x1b443628487066e 0xc421e3c91b00d6 0xb6440687478c02)))) (q (q (q (w 0x68c35f4767866e 0x1b3c00685b48347 0x102441b88028b6b 0x16e241bc25d0226) (w 0x1b24333811f080a 0x10bc219851b0d96 0x11341e386c708ae 0x1b1419b80550a5e)) (q (w 0xe2c22f43c780d6 0x1b6c226c58f0b16 0x73c36b8599078e 0x93c0af81e703e6) (w 0x1b5436c822d05a6 0x76c0ee81a30d16 0x7440d081a70352 0x4d20d1c5b50d7e))) (q (q (w 0x1a0429b83390986 0x154427e84f9056e 0x1d143eb847708ea 0x17ac2f685ef0e7e) (w 0x99c3538113050e 0x1b0c2b9893704ae 0x1b4424381510d9a 0x16d40c381c902c2)) (q (w 0xb4a09ac1d90db2 0x19a440142b784d2 0xa4c33c433985b2 0x1b4c25b888108c2) (w 0x24436484090672 0x1a9c12a80c501aa 0x24dc12b8267035a 0x19c03186c50bae)))))) (q (q (q (q (q (w 0x57c0e581350d16 0x16d40c381c902c2 0x6b449b41358db6 0xadc09a86d50f9e) (w 0x58410e821902be 0x1b3c11681a30392 0x4d635f85b5030e 0x1a040d1c7eb0aa1)) (q (w 0x79c0f986d70f36 0x19b42a843c78db2 0x1a0429286d68a6f 0x93c12b85370a5a) (w 0x1b4c36d84c3078e 0x1a2a2dcc6d9090e 0xa7c032876d066e 0x201c01f86c70bae))) (q (q (w 0x13040d483eb038e 0x1b44362858b0b1a 0x17b629681a28bd7 0x86436b879b0bd6) (w 0x94c0f381f30436 0x16e4134824f11fa 0xa2c36886d5090e 0x13b427984f109ce)) (q (w 0x16d40c381350b2e 0x1afc36c86c1024a 0x8dc3768797045a 0x4963a9823b047e) (w 0x79c11580ad0e11 0x11cc28d8151053e 0x1b8209ac45908ea 0x61c0c88091000e)))) (q (q (q (w 0x20e40f9824f04a2 0x1e2438a81350e32 0x1c440d984ed0516 0x17ae00686e0826b) (w 0x1c440c38191000e 0x146c25b88208bdf 0x4d444184610352 0x1544335873f0d12)) (q (w 0x79c1298471090e 0x1c6438888fd0be6 0x4d62f7824f03e6 0xcdc28d84850fb1) (w 0x1a3438384570902 0x76c035891b003e 0x73c15b866d83a2 0x4d438984f11106))) (q (q (w 0x94c11f871b045a 0x23f42f9821903ce 0x93c0f987190e22 0x1bb411b823b0bde) (w 0x9d43a987970de6 0x1da44944679824a 0x1eac386892d05a2 0x1c1c0c2859f07d6)) (q (w 0x1ac48d858b0b22 0xadc0d481db00aa 0x1bb42788883039e 0x8640f9825311fa) (w 0x1d4c3cb86f3049e 0x24b43b487fa856f 0x167c1ff83eb0e1a 0x76c2c585910d1a))))) (q (q (q (q (w 0x1db23ecc6ed0352 0x1a343848337053e 0x1164032801f0156 0x1c5437084c109b6) (w 0x164c276803f0b16 0x7240e389190b2e 0xadc38984870fb2 0x17cc38c86790a5a)) (q (w 0x23f412981f30432 0x1c6c388822d049e 0x8dc11d85ef047e 0x9d437986ed0ea6) (w 0x17aa055c797024a 0xade38880070016 0x17ae27381dd1105 0x2ac47e82530e2e))) (q (q (w 0x1e5c37985ef04d2 0x49413a82b70dda 0x2ae3a982370476 0x220c0e7866d05a5) (w 0x1c5c09a871309e2 0x86438c852f0bd6 0x93c12981e703e6 0x17bc11f871b045a)) (q (w 0xadc37687970de6 0x1c743a982370476 0x4d609282750156 0x19b60af80a90455) (w 0x11e41b082991025 0x9d43c0873f1122 0x17bc47e81348cf3 0x8ec37687970de6)))) (q (q (q (w 0x49413a8753046e 0x130c2438536826b 0x18a43b488688a6f 0x1c2c33c870d0812) (w 0x35404885950b4a 0x1c5c27385eb1176 0x1c4429784590a6e 0x19e613a87130e36)) (q (w 0x1da629286270a91 0x12a404d86790e32 0x95413a871d045a 0x14b433485788cf3) (w 0x1c2c29386698812 0xb4423080d50122 0x13b43d584b71106 0x95406286790e2a))) (q (q (w 0x5440b0821d0432 0x1c6233cc2750e3a 0x14dc296852f107e 0xa2c38a87130e2e) (w 0x72427684f109ce 0x99c0d686ab0cf2 0x1c7409a8257034e 0x1c6c2f782b70156)) (q (w 0x8ec09282750de6 0x1bb43a98237047e 0x722055c22d0f2e 0xc0426f412589ce) (w 0x1c3209ac50f0a2a 0x224c1f2423f8b4a 0x1d2c2a945378a36 0x80c105881c8cf3))))))) (q (q (q (q (q (q (w 0x24e04983fc8e97 0x1f6619a82d910dd 0xd923f5c8a50561 0x12dc25d845705a2) (w 0x1c4c14f870886cb 0x204e105824e8ff7 0x72240ec0910a4d 0x11d2410c17502de)) (q (w 0xd8449948698e7e 0xc0c27384dc90df 0x1dcc2c6858b0332 0x101c3ec47738b26) (w 0x220627388ba8fb3 0x22960c3865904a5 0x204a45dc4ed0b31 0x5bc0e342038406))) (q (q (w 0xcf4390481382ea 0x101c35a4721866a 0xabc40348e1880a 0x23e609b822a855f) (w 0x18641980610889 0x1292489c28b0a49 0xd2428a4919921e 0x24e619a88729267)) (q (w 0x46e08d833d0de1 0xeb401383c90061 0x24ee27888088063 0xc3a405c80b0c3d) (w 0xf9c19b861f0c0e 0x24fe0af822a927b 0x24f638b82d91279 0x23da4a0c3350889)))) (q (q (q (w 0x103439748f789da 0x1cb2356c8e10d5a 0x198c28e472d8a5e 0x1844477472f8c3a) (w 0xc4c3d882bc8c23 0xaf6198802b091a 0x13f2198c80b07c9 0x1ec432d83130572)) (q (w 0xac03985c10b86 0xc0c26e42b9866e 0x19ec3cd8644891b 0x26c26188030a56) (w 0x954248817f0da6 0x1b44044808d0116 0x45608a87d88923 0x174a2e0c19311ed))) (q (q (w 0x14b436e45c389da 0x191626087aa8ba7 0x23ea36ec6ad0e51 0x19143694729903a) (w 0x1f6626186d28c8b 0x12362c5848d0b19 0x73240ec42f0d95 0x1d420b1c91b02c6)) (q (w 0x64409c85b502ae 0x18c09b4751830e 0x1d440e581c900ca 0x19403185d68ea3) (w 0xf4136825291c3 0x71c0b88077009e 0x77c0a3814900c6 0x1de03281c6807b))))) (q (q (q (q (w 0x175a0abc1df02ae 0x113a01ec157007a 0x191427d41718c8e 0xd3c14b4645901a) (w 0x840e6434b8696 0x23de2cb834f8036 0x15ac0be83010599 0x12740aa85710a1e)) (q (w 0xb362cb8595047a 0xb3409281a50b69 0x23dc48242cd8a0e 0x16d247bc2290446) (w 0x24da47dc1e103ba 0x6a427681470296 0x19a43644943835a 0x1a9c36d80d50a4e))) (q (q (w 0x9a406288830122 0x95412b81a704ce 0x2192334c1f3049e 0x25162b5856d0596) (w 0xe2414888650ae1 0xaea4a3c9450a8e 0x67c0b581ff05ea 0x13e42bb857509ee)) (q (w 0x67e23a86d082d7 0x7fe1aa828f06ad 0x82430c81b50445 0x1d4c37686bf11f6) (w 0x11412842bb84de 0xd5610482110c32 0x7221abc1610f45 0x6962cb81a50352)))) (q (q (q (w 0x95c13488030db5 0x1a2c27987509293 0x74e0e981d90d76 0x178a4a5c3330885) (w 0x1e5c35f45e384d6 0x150c132858a929b 0x15b411c8752929f 0x10ec1ee8429070e)) (q (w 0x17dc337495181b6 0x1454273856b0406 0x25443c386ca8bef 0x105c21286c90d4e) (w 0x150c36785f70936 0x253c26688bd0606 0x14042ea45f78b3a 0x22b43a945d58d9e))) (q (q (w 0x253c2ea85f70a06 0x150e2ce8543117a 0x166428782cd0a29 0x1bb427381e102aa) (w 0xb3624e859d0ea6 0x16d22eac3a70d8d 0x2534166c543059a 0x17de16c86c88a87)) (q (w 0x21bc1ad85290dad 0x1e6c3684529907a 0x1b241f48598917b 0x1f7425784570a52) (w 0xedc08e84410c52 0x14a606286d307fe 0x3640da80890455 0x148420e84231266)))))) (q (q (q (q (q (w 0x5fc0c885290d96 0x139c0f5824f04a2 0x133436086ed0ea6 0x9942c6858b0982) (w 0x167436786c7129a 0x148634c85430db2 0x10bc0f1812708a5 0x1edc20e84231266)) (q (w 0x13d42b986cf102a 0x1dcc0cc84d70b1a 0x13341278251008a 0xf920ccc59d0b16) (w 0x1e0436286c905b2 0x1664314843707d2 0xffc360811d0882 0x66436583b9018a))) (q (q (w 0x93c12880450ee6 0x163434c85430db2 0x16742c584cd0da6 0x15c20ccc52104ca) (w 0x1eea20ec5a3079e 0x23141d882090e86 0x15cc20e85710a8e 0x1b4436b829f0b46)) (q (w 0xd2440d441d8d8a 0x24ac43c44538b46 0xb242ad84530526 0xf742b986cf083a) (w 0xd8415086d308c2 0x102436286d10dae 0x10bc43542a18656 0xa8406586be883b)))) (q (q (q (w 0x14b420e86c706c2 0x114c1c1855d0dae 0x51c3ed86cf0ab6 0x222c2b982c90946) (w 0x102442f84c30da6 0x1b54242852d0656 0x9840c0845a8197 0xe41b181fd0486)) (q (w 0x146428d85770546 0x19f436384ad095e 0x194c1d387dd0d12 0x1db427b82990ca2) (w 0xb8c369879b0986 0x1b0c35b80cb0d92 0x1214296832b0d9a 0x5a41c184310ab6))) (q (q (w 0xd1436a82c90946 0x14ec36b85410db6 0x60636886cf0686 0x217a0fec0d307ed) (w 0x130c256851907be 0x218c36b86d30f36 0x1f7434481fd0d92 0x9bc27e86bf0ca2)) (q (w 0x60435386c103b2 0x150429d83830db6 0xd0c19f86d50d16 0x1b3c2188345068e) (w 0x121429685a30656 0x1db20c0c6d10aba 0x21e4369879b0986 0x1a9c3ed81230b2e))))) (q (q (q (q (w 0x1b5425180cb028e 0xa4c1ee85a30656 0x11842a086db079e 0x1b1c14f84850a76) (w 0x1b141488383083a 0x11ca065c6d10302 0x1b4c3cd85e70c7e 0x209c2394123853e)) (q (w 0x12e40c586ba8487 0x140427f805b0b6a 0x15140658351093a 0x13b425a40cb8302) (w 0xa5c02d83010d76 0xc4c16880cb0696 0xb2419586cf061e 0x16e23081810d8a))) (q (q (w 0x27410b82270d79 0xd8428e839903ce 0x1415940cb82a2 0x10bc1c18373105e) (w 0x32c23b4217883a 0x18143f4878d0ce2 0x16c09140cb8c06 0x85c363829f0196)) (q (w 0xf74296832b0dae 0x156c164855d090a 0x16e0c086c50da2 0x32e2d187870c9d) (w 0x96435380d30d7d 0xb2c253412384ba 0x8a20c0c56702f6 0x165c19142178ac6)))) (q (q (q (w 0x15c436c42278642 0x145212cc3b10766 0xedc38d426f89ca 0xb8e16484a68543) (w 0xc861d983b70d45 0xc8435283b50e61 0x1c941dc86a08643 0xd8437585e68647)) (q (w 0x24f438a433f88b2 0xd1627684e70f12 0xc8619083230e4d 0x15da191c0af0bad) (w 0xb0c42843478efa 0x1b9c23a434b874e 0xf7e04d852a86c7 0x1b52020c0410391))) (q (q (w 0x139c36286d30672 0x1b1a20ec4f309da 0x6543b84453815a 0x10602081cc893b) (w 0x147a028c30700a1 0xc1e1b088ef11ce 0x12d60bb81730399 0x1d34022850b0395)) (q (w 0xa3c176873a8973 0x7be0f78250899b 0xc8227fc29f005d 0x2412280c3b10ae2) (w 0x142e12882530322 0x14861ff83f70db9 0x14a636b87c50445 0x30401282c50059))))))))) (q (q (q (q (q (q (q (q (w 0x47c36542c5875a 0x1862084c1090d16 0xe2c48a411f8326 0xfae04883ea8a77) (w 0x1eaa2a1c46b10c9 0x424496454589da 0x18fe271886c8ac7 0xd22f9c00d0be5)) (q (w 0x10d44314035833a 0x5662788158833b 0xa92327c0b1127d 0x165c49d42a5886e) (w 0x1276276849c8d43 0x21da351c29511a5 0x4c422d46a5876a 0x116e3e889448263))) (q (q (w 0xaba35dc5a51265 0x13b441d42af8036 0x1b9e21a88ce8d7b 0x123a375c59f1245) (w 0x139c2cc446788ce 0xaf614d82bc891f 0xfd225cc5950971 0x6cc1a243f5879e)) (q (w 0xa961e482a4868b 0x1ca2350c4f30d41 0x166c35141f783ee 0x5360a688808d47) (w 0xaf2392c1d9106d 0x139425c42bd8776 0xfd621683f48973 0xbb2154c4330551)))) (q (q (q (w 0x1492176c04707da 0x225a272c6270a96 0x13c43e1454b8036 0x1afc13a86f28e4f) (w 0x1aee0f186ba8e53 0x1ae2398c3610c71 0x144c23581ad0bd2 0xa3c26f45e98a2a)) (q (w 0x1ae6202886e89bf 0x11ae235846d0a1d 0x1f3a39dc2b30759 0x1d0e273816102aa) (w 0x1b4a26fc4df0949 0x24e4346476d8672 0x1df60b0845a8ee3 0x1a4a3d5c0910a55))) (q (q (w 0x18622280610e42 0xe5a349c0451105 0xa7c24387218fce 0x1f0e19984fe8f6f) (w 0x11823e2c01b0165 0x10d436445238a46 0x4be2ee812e8fa3 0x1ee22eec4070f05)) (q (w 0x1a42eb478386c2 0x8c48247b980d6 0x13cc03587f28fcf 0x206e48282228fe7) (w 0x892413c4870db1 0x1b42104c56b0412 0x20be14c829f0f82 0x20de25b892509c1))))) (q (q (q (q (w 0x120a41dc80d0e39 0x118425b47eb8fd6 0xc16182805290a3 0xf9a42fc4c311ad) (w 0xb64259486385b2 0x21ae1c183a890cb 0x22d2437c08901b1 0x1ba243bc0f705b2)) (q (w 0x89235cc5df0d72 0x114c34c4879815a 0x1a0447983b90766 0x1b6435386cb0dae) (w 0x7cc3b444538db6 0x222e21985989103 0x130c22c83630aed 0x31c20487a486c7))) (q (q (w 0x225e16e81308f4b 0x22d60e38219049d 0x3409e48c5807e 0x11a623480070016) (w 0x151a467c1eb0be5 0xcdc39148d38706 0x1f9427c46958d2a 0x1c8e22c84870a36)) (q (w 0x1b5c362833706c9 0x11c06c43658d16 0x22323f2c8fd04a6 0x223636386d10f36) (w 0x24e06a809304a1 0x1eba48ac3b70f6d 0x97436047af89e6 0x248e315867d1006)))) (q (q (q (w 0x110c496c1170d81 0x1d440ed85b49267 0x8a40f581551277 0x964363493d844a) (w 0x13e42ca80ad090a 0x87c12a81d10e9a 0x175c20f819103d2 0x1a0c3eb893d0152)) (q (w 0x1bb412e84f31006 0x24b422087d50d82 0x24cc19583330d8a 0x130c49188d50d16) (w 0x2ac3cb86bf0ea6 0x89c29e847a9247 0x1ccc01f87db0926 0x12ec111824f04aa))) (q (q (w 0x13ac0cb82e5097e 0x87c20f86ec8927 0x1b1c1d986d90926 0x15cc05480ad0bae) (w 0x2ac3a987d50762 0x1bb2249c7970d7e 0xb9425f846102c2 0x1e5c35f81f309d6)) (q (w 0x14f60af86ec89d7 0x2ac3ea89338bae 0x13aa49fc7970d7e 0x894114893f032e) (w 0x1afc05587530926 0x58442844938f2e 0x1182428c6ed1286 0x7cc467883702ba)))))) (q (q (q (q (q (w 0x7cc367857310a2 0x1e5c35f81970ea6 0x13d4369892b10a3 0x1a6405587d51266) (w 0x24ae3cb86bf0ea6 0x199c14f86150731 0xd84424851d0da2 0xe2c44f86c90872)) (q (w 0x15b429685471002 0x1b5c36287970d7e 0x1f5c322493f8d8e 0x110c0e880430c5e) (w 0x1bb408b81c9039e 0x1b6449f85930d82 0x175c36381970766 0x8a404e80a9015a))) (q (q (w 0x79c0f981eb1256 0x1d4c3ea83b10ae6 0xccc3cb86bf0156 0x248c36984930d8a) (w 0x18be365869909ea 0x584147811f122d 0x1bb4270826d02aa 0x15cc2c984bb0e66)) (q (w 0x59c4a3411f8ea6 0x21240b9821109da 0x47c12c856d0b32 0x95406b80470872) (w 0xecc0cb86d9049e 0x21e405486c70bae 0x124c31782250446 0x1d4c2b983b10faa)))) (q (q (q (w 0x13d406d80ab0d9e 0x1b2c34c89230da6 0x1b5a249c7970d7e 0x18be1ad83610a4e) (w 0x4c2d585c70149 0xe4c1f080370192 0x1e04306863910b6 0x93a009c4410c52)) (q (w 0x22c412b80d9032e 0x1b5c29688f30faa 0x4c1ad83610c5e 0x1adc361821307ba) (w 0x1b1c3cb86bf01b6 0x1d4c34c80ab10f2 0x24b4220862b0cfa 0x65c12a80d70d92))) (q (q (w 0x1f5411280a90bae 0x248c36980ab0ea6 0xde3cb86bf0d32 0xf02052c2e710e9) (w 0x8a41d4847b124a 0x1b1c064c0ad075e 0xd6c05286c906c2 0xf060cb86d70d9e)) (q (w 0x1b0c109892d0025 0xfca009c7530d6e 0x13ac1bf83ad08f6 0x2b4064822906e6) (w 0x1b3c1ee80130d8e 0x13d41e0819703e2 0x7cc2ca85930ae6 0x2ac49186d3006e))))) (q (q (q (q (w 0x1d4c3cb86bf0d32 0x1ccc48584ba8027 0x35c173889d04a6 0x15cc0cb80130d92) (w 0x1a6449186d309ea 0x164c2ca87970d7e 0x2a429e82288027 0x1a6405580130bae)) (q (w 0x1afc3a9803703e2 0x5944a340138f2e 0x2142064c0a90452 0x1b3c2b9894709d2) (w 0x1e5c35f81eb03e6 0x23fc1e843c18ea6 0x227c052893f0b2e 0x1b241ad819d05ce))) (q (q (w 0x2b436388ef10b6 0x65c1e08229013a 0x183436c80c90bae 0x24b42208629029e) (w 0x7ac0f886d70026 0x124c01b81e703e6 0x15cc27a89230da6 0x1b3c3cb86bf0ea6)) (q (w 0x1b2c36686b70d86 0x2232009c6990156 0x10c24283cd0a8a 0x143c2b681610d8a) (w 0x1a0409281e90396 0x7cc0f586d711f6 0x1bb40c884e70156 0x1d4c29687970d7e)))) (q (q (q (w 0x35c36440378ae6 0x27442d82550c5e 0xdc43c82250d8e 0x18a4260852d0e7e) (w 0x1d4c220863111e6 0x1b0412e81170156 0x1e5c35f86ed0322 0x1b1415d81e8806f)) (q (w 0x19ec39f8477053e 0x12142b6852d0af2 0xecc12c86d10db2 0x88c363815102c2) (w 0x2ac3cb86bf10f2 0x1d4c1d886ed0d82 0xb41488086814b 0x55409580c1017a))) (q (q (w 0x23ec0928751043e 0xdc1d880a503d6 0x1d4c00180090322 0x36c05587970d7e) (w 0x139c360825d0d96 0x1d842eb402d8dda 0x11c2a240378faa 0x14940b082550136)) (q (w 0x1a0436b852903e6 0x18c447984c10a5a 0x2ac01b81910ae6 0x1e5c35f87530d32) (w 0x55409582c48183 0x1b1c0568229127a 0x1b6406083b10766 0xdc01685950b42))))))) (q (q (q (q (q (q (w 0x45c12e84e70faa 0x4c36a86c10dda 0x1e5c35f875301b6 0x4e34c80ab0d96) (w 0xccc060c7b51295 0x15436386d5105e 0x2b436288fb02ee 0x8a420f81c9039e)) (q (w 0x7ac13388cf02aa 0x1b3c2c9825504a6 0x34400480030156 0x3263cb86bf0322) (w 0x1b6433e88670ad9 0x1b1c4a583b30c56 0x8a420f80ad0d8a 0x2400180ab0f2e))) (q (q (w 0x1b4a0a7c7530762 0x1a04455848706c6 0x1b5c4a382670db2 0x8940f981eb119e) (w 0x5540b086d11206 0x15cc36a814f02a2 0x64406880ab0d9e 0x1d4c06487970d7e)) (q (w 0x233c1338252829f 0x23ec0928155033b 0x1b3c0a780a503d6 0x1e5c35f819101a2) (w 0x34442087530192 0x2963cb86bf0322 0x32640187f11019 0x53e27381e30395)))) (q (q (q (w 0x210c276846110fd 0x53c36a80c90da6 0xa1414080630e4e 0x29421e86c10ac6) (w 0x1b2c3a985730322 0x1e5c35f80d10d32 0x29637680130d4e 0x10c12cc72708c1)) (q (w 0x151442184ed10fe 0x235c22384c10da6 0x1a2c2b1833d03b2 0x1b0436587530ae6) (w 0x1e5c35f86ed0322 0x67412a42818daa 0x24367803d033b 0x93201ec19101a2))) (q (q (w 0x672162c26303d6 0xa0447d812502aa 0x1bb40c882c50d9e 0x1d4c3cb86bf01a2) (w 0xa04090803c8503 0x1d4c2b980a50dda 0x1a9c34c87970d7e 0xdc3a9403d8026)) (q (w 0x1a6405587970d7e 0x12ea01ec6ed007a 0x33c12640a5897a 0x115c44086d68243) (w 0x1f7433e84af0dde 0x1d4c2b986290c56 0x130c36c87970d7e 0xd8e01182288503))))) (q (q (q (q (w 0x7cc45980210449 0x56c46782248783 0xa04220415b8042 0x8e432783210503) (w 0x1afc3a985b5119e 0x2d436586cf0f2e 0xa021e6c6ed007a 0xf3411e86d90772)) (q (w 0x5fc0c381910bae 0x1b2c3cb86bf0ea6 0x1b42140c6ed007a 0x56411e828b0b72) (w 0x1d4c2b9882102ea 0xf3611687970d7e 0x80c1e8c0b50481 0x111a1f0c7970d7e))) (q (q (w 0x1a2c41281d90762 0x1b1403283331296 0x23143dc85930bae 0x80c26188b5126e) (w 0x1afc12987530d82 0x20d440643f38f2e 0x76c345833d0886 0x74c362443d83a2)) (q (w 0x17c43bf82871296 0x95c4a486870d0a 0xf84360843d07e6 0x1e5c35f82030b6a) (w 0x1b4c14083cd045a 0x74e376803d0d96 0x1b1419987b31295 0x118439380550f72)))) (q (q (q (w 0x151425b82d10cd2 0x80c41085b51286 0x1d4c0e9819309da 0x1bb436587970d7e) (w 0x6c02185d683a7 0x19a423089090e4e 0x250c2a284b705a2 0x13b43cb86bf0326)) (q (w 0x166408f85a68503 0x11c293839b0742 0x2cc13185d708c2 0x93c12a815f02c2) (w 0x233c30c8223044a 0xf405a86cf0b6a 0x64c3a98281106e 0x1bb427687970d7e))) (q (q (w 0xcf4060403d8ae6 0x120434586c50532 0x5dc0ef80550f72 0x22cc0e481cf08c2) (w 0xa0441b803d02aa 0x1d4c2b9819309da 0x1bb436587970d7e 0x1b2201ec1d309ea)) (q (w 0xb4416c85d710ea 0x12b4058839b073a 0x1afc39f87dd111a 0x17ea05ac4a90f2e) (w 0x13dc27c832f03aa 0x8e411140c18992 0x47e36785b5119e 0xb4424185450309)))))) (q (q (q (q (q (w 0x15418983110532 0x61c0e481cf0352 0x126449d41d389e2 0x88c2b581eb03e2) (w 0x7220eac16109e2 0x8f408f81db030e 0x1a2c36585a303aa 0x58427883370666)) (q (w 0x15ac11c88fa83ab 0x1b542d084950a2a 0xcac37684f103aa 0xb4a0eac7970d7e) (w 0x61c3938481003e 0x74a169c16109e2 0x7440ea868f0c02 0x69c3b181db0d16))) (q (q (w 0x61c0b084f10392 0x9320eac7970d7e 0x1ee40f888bf0112 0x12140ea86c5065f) (w 0x23ec0d386d505a6 0x13c40b087270392 0x8f411c85b5030e 0xcba19ec7970d7e)) (q (w 0x13cc0e481cf034e 0x48c414432f830e 0x1d9c40686c90cba 0xcfc36343cd866e) (w 0x157c1f483ab0d92 0x162c2cc83eb0a5a 0xf3436d859b0b1e 0x2ac12086990232)))) (q (q (q (w 0x6c00f8229045a 0xfc25b806d0da6 0xcdc3b186d70d82 0xcfe02a86c50d16) (w 0x51c0a581cf04a6 0x1bb21f0c187065e 0xcbc36243f391f6 0x7563cb86bf03aa)) (q (w 0x1cfc2b688df1119 0x19442cb859309da 0x1184347824f07c2 0x6a40ed87630d16) (w 0x1b140c381d1034e 0x1b443cb86bf065e 0x2384345443d83aa 0x190c3048313066e))) (q (q (w 0x243c363888d053e 0x1e5c35f81f10436 0x111e02a86d1090a 0x22423bc03f0bad) (w 0x11ee11582550036 0xa2c2b6883f088e 0x71c2cb859309da 0xb2c161843d0392)) (q (w 0xcbc0ea86c50946 0x1afc24286ed030e 0x7560a386d50f2e 0x10f63cb847b0d7d) (w 0x46436d85b71019 0x95c134833703b2 0xfc03182530d16 0x111e3cb86bf030e))))) (q (q (q (q (w 0x1a2444688d90a3d 0x76427e86510e7e 0x7c032868b066e 0x7c410d84470bae) (w 0x1e6c34c843d03ce 0x1b0411680ab0dae 0xa2c2b586d3107e 0x71c2cb859309da)) (q (w 0x1b140c386d10392 0x111e3cb86bf065e 0x215434c87650d95 0x223405583b10792) (w 0x1cfc3bf856b0ad2 0x194432d859309da 0x1a2c230868f07c2 0x69c0d481db0ec6))) (q (q (w 0x1b54367844703a2 0x1b140c386d103aa 0x111e3cb86bf065e 0x1b6c22781230bed) (w 0xa1c28d852d0b16 0x19442f887dd0d12 0x104c365447b8cba 0x1dfc2f384430d92)) (q (w 0x199433386c70c0e 0x14b42af851b0752 0x163c2c583ff07d6 0x46423d880d0db6) (w 0x2ac120821b0d32 0x1b040a3814b045a 0x1b5c22c81e70ea6 0x1084065447b866e)))) (q (q (q (w 0x1dfc21f86cb07a6 0x15c428d83b10cce 0x162c36c83ff0a5a 0x1b6c24284870b1e) (w 0x1b54367880d09fa 0x15aa065c6d308b2 0x14b42c5868103aa 0x32c32886890a36)) (q (w 0x79c22c833708f6 0x94c36986d10d8a 0x13b427884f3049e 0x6a40e885970b26) (w 0x1a2c0a583f30daa 0x1d4c3b186d703b6 0x1e5c35f81a7030e 0x175c0af83e08843))) (q (q (w 0x4c403f825301ae 0x12bc16c82dd0d92 0x1b0c3cd8059089e 0x1bc0d481d10336) (w 0x1b0413986ed066e 0x6843a98763030a 0x1ec43cb86bf034e 0x1b5436d84c30fba)) (q (w 0x166369814b07e6 0x252a098c16103a5 0xffc2cf86cb0212 0x146c29685910b16) (w 0x1e6c02c824f03ce 0x1a243bf81310da2 0x6a4328865b0f62 0xfcc36a833700de)))))))) (q (q (q (q (q (q (q (w 0x1b5c37686c10296 0x69c0d087530ec6 0x146a098c7970d7e 0x1b640f3859b0cfe) (w 0x16427e8487049e 0x76419b81310f36 0x61c3b186d70d82 0x1e5c35f87530dda)) (q (w 0x118425b81a90d12 0x1d4c37681870ec6 0x6a423887970d7e 0x1640dd842080b3) (w 0xabc36340598dda 0xfc18985d7053e 0x11d2098c30b00aa 0x22d40a8845b104e))) (q (q (w 0x14b41ad8131038e 0x1e6c0f3851b0a3e 0x13b4127825311fa 0x11c427a85970b26) (w 0x1e5c35f87630dae 0x1cfc3448059126e 0xcdc0a3814b0f62 0x1afc37681870ea6)) (q (w 0x11ec00340598f2e 0xfc06585d7047a 0x10f412988fd03ce 0x13d436781c3038a) (w 0x164c2cb84fb0982 0x14e436b8485115a 0x13b4369880d0db6 0x1b64376828b0ea6)))) (q (q (q (w 0x1b040ec84fd090e 0x32e3cb86bf066e 0x154428c837902d5 0x198c328867b0a9e) (w 0x12bc32487dd0e8a 0x1adc361879b090e 0x1b5c36984c30d9a 0x5ae0f882228263)) (q (w 0x11f448d817b0282 0xedc14c87948377 0x8f40bd86d90f82 0x19bc296809b0b6a) (w 0x22436385270a56 0xd3c2eb80af011a 0x1d4c0f9882b013a 0x1bb40c881870326))) (q (q (w 0x1a6411687970d7e 0xedc39041c38156 0x2bc36c809d0d8e 0x175c14c811f117e) (w 0x246c24181bb090a 0x8b43cb86bf08fa 0x19ba0ddc0ab0d32 0x8ac1a785d70112)) (q (w 0x64436785b5119e 0x1e5c35f8753030e 0x167428741d38dda 0x130434084870daa) (w 0x19ac25785530aaa 0x1b64309860d0c96 0x15fc10a86da855f 0x95c2cc83f707fe))))) (q (q (q (q (w 0x1b243628251086a 0xabc1cb88ef105e 0x22404e86c7076e 0x7c445f80af011a) (w 0x1a6411686d302fe 0x1b443cd86d70156 0x6440e681850376 0x1afc0c98753030e)) (q (w 0x1b640e186ed0f2e 0x1f8216ec1d302f6 0x1b241ad86cb085a 0x20bc45783931272) (w 0x1bb40c881930ea6 0xde636287970d7e 0x1b2419a8289124d 0xebc21784330d96))) (q (q (w 0xa2636686b706b6 0x121c2c5859d0da9 0x1554260852d0d02 0x192c33584af0aa6) (w 0xa2428f86650d12 0x1b1434582bd0232 0x1543dc801f00ca 0x193c0e681e7048a)) (q (w 0x175c008834f02be 0x1b4c0c8817f0d82 0x1bb43cb86bf0326 0x1b640558699045a) (w 0x10cc04942898ea6 0x1afc16882d90d92 0x66436a40938f2e 0x154c2aa8681090e)))) (q (q (q (w 0x2ac11687970d7e 0x104215ec20d0db2 0x147c28c81330a62 0x10dc19441338f2e) (w 0xa6416880930d8a 0x1cfc3ee84790966 0x16d410582bd0cd6 0xb740a88155037e)) (q (w 0x61c0bf828903e2 0x1e5c35f81930da6 0x1b42049c7530dda 0x6143a980930eee) (w 0x1e5c35f81930a2e 0x1cfc0cf40938dda 0x74c335815102c2 0x1d4c242817b0aaa))) (q (q (w 0x67e36c822d0dda 0x16d404d820d0a49 0x7cc0e1815502c2 0x1bb40c381930ea6) (w 0x24a0e1c7970d7e 0x5542da8239033e 0x584368879b030e 0x1e5c35f81930ea6)) (q (w 0x4ca049c5170dda 0x1b2431e82d70fd2 0xd6c1b484791222 0x10bc1d683a90532) (w 0xec41dd83b90d96 0x8e43cd86d90126 0x16d4368807f03f6 0x5540b0821d0bae)))))) (q (q (q (q (q (w 0x1b34361815102be 0x61c0bf86c104e2 0x1afc0c986d30322 0x2ac34c86ed0f2e) (w 0xeb2049c7530a2e 0x7c1d883b9103a 0xb742eb8289069e 0x1e6c05586990db2)) (q (w 0x6140e681bb0da2 0x1d4c0c381910126 0x1bb43cb86bf0326 0x8f408f41338a2e) (w 0x1d4c049813304e3 0x1e5c35f86ed030e 0x1e5c13886be8127 0x46412583788267))) (q (q (w 0xabc1a7868b0456 0x5ec2eb87b90ea2 0x74c16e83b70292 0x1b443cd81330db2) (w 0x1b040e680550376 0x6440c3817f0ea6 0x2ac34c822d0da6 0x1afc0c98517030a)) (q (w 0x24c36386ed0f2e 0x1d0c2ca83288377 0xb4426086d50d8a 0x12bc2438299105e) (w 0x1f7423a84790966 0x67c15e866b0e7e 0x8e43cd86d9076e 0x6fc10c85b50da2)))) (q (q (q (w 0x6ec0a8815502c2 0x61c0bf87530d9e 0x1e5c35f81930da6 0x145c05586990dda) (w 0x1bb2049c0930d8e 0x1104365419f9042 0x118c1f5858c8377 0x1b5c340813083a7)) (q (w 0x233c09987690db2 0x1b3c0bf81870382 0x13b42b987970d7e 0x1b4427386d50516) (w 0x1b2a138c6ed09e2 0x20bc22286c7102a 0xb54406830f050a 0xec42fd82ef065a))) (q (q (w 0x122424585690b66 0x1dfc32880c1090a 0x12bc32687dd0c12 0x1b5c3cd85330a6a) (w 0x1b0c367852d107e 0x1bb436086cd0d6e 0x1afc2dc86d30986 0x30611685730f2e)) (q (w 0x15dc0f38257049d 0x1f74331867b0a36 0xa1622c84af0c92 0x35c2eb815f00ed) (w 0x76416c868b0d92 0x17c43ee82870962 0x1a9c343867b021e 0x99c0d380910aee))))) (q (q (q (q (w 0x1d8c416883904ae 0x1afc06082850dae 0x2ac34c822d0f2e 0x1b4414585930d82) (w 0x130c27986c509e2 0x139c36a84ed0da6 0x71a03bc19b0dda 0x223c36440c1887a)) (q (w 0x3040af85d701ae 0x15dc353867b0f02 0x69c062835b0122 0x20b441c825704ce) (w 0x1e5c35f81f30ec6 0x13b436984c30516 0x37a144c4e70daa 0xd412a8097018a))) (q (q (w 0xe416a81e70b92 0x12b428d81d703b2 0x17143ee8689050e 0x1a1c33d810f0be2) (w 0x95c13385770d4e 0x1e5c35f86cd0d6e 0x9cc0558699045a 0x1a2a01ac19b0986)) (q (w 0x1f5c2eb80cb00ca 0x10840e38665118a 0x23f40f382190a36 0x1e6c01a824f04a6) (w 0x1e5c35f82890dae 0x1b4c27386d50d82 0x1b1427886d109da 0xd603b86ed09e6)))) (q (q (q (w 0x1a2c08c81d90799 0x231402a85d700ca 0x23f410c8421038e 0x1e5c35f824f04a6) (w 0x1b040558699045a 0x13b436984e70daa 0x1de37684f30d8a 0x17ec36582ef0b79)) (q (w 0x122c1d885b30c62 0x75422385690912 0x1adc36186cf0432 0x130c36886ed0d9a) (w 0x1a64087819b0daa 0xce204bc6c10156 0x3542eb40df8812 0x57c06f86c901ae))) (q (q (w 0x25c12a80c1018a 0x95c13381a70d4e 0x1b5c299853500ee 0x16d401a852d107e) (w 0x1b1413882030b72 0x13cc36a86d30da2 0x139c276828b09e2 0x8b43cb86bf0b26)) (q (w 0x1b2201ac5730dda 0xfc06f85d701aa 0x9543cb86bf018a 0x1afc13386a704ae) (w 0x35412a40778f2e 0x19c34587250d92 0x1b0403b86c50f72 0x99c35386ed030e))))))) (q (q (q (q (w 0x118203bc7970d7e 0x1ccc25b82d10cd2 0x69c0e48161035a 0x25e3cb86bf030e) (w 0x2441a883ab0871 0x175c03682b301aa 0x9542cc803f0632 0x17a42b387970d7e)) (q (w 0x1b542d0850f1132 0x87404b86d300ee 0x72400e81610432 0x61c0d381ad0cb2) (w 0x1afc10585b50482 0x1bb4055822d0f2e 0x1de01a86c104e6 0x1afc169855d0679))) (q (q (w 0xf8436a40978f2e 0xfcc0d481db0432 0x118449b824f03a2 0x9043b180970da2) (w 0x1e5c35f814b030e 0x1dc01a86ed0156 0x23bc09186c883af 0x19ac2f8860d050e)) (q (w 0x1b1c1db85530cea 0x175c345864f0232 0x1b5404e808903c6 0x7440da81310456) (w 0x220436b80930d02 0x1a6411686d10136 0x1b642b986c10156 0x1afc0c9819102fe)))) (w 0x91c6ed0f2e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,702641815480746012),(9,8264704345554848817176),(12,109412682498185),(22,5192893613339254409997860468932637),(23,29319698144468883111936022),(24,41376724596111582761792540675497115783),(26,8818376933780818468894),(27,56524071293057988377526302),(30,581899523697039430041563562014),(32,1071953480082833547),(38,1562793056464879630),(40,1067447679351627914),(44,1022595298346328407529436200977),(45,5050926655077125077272603241701406),(47,12322888959833724805134),(48,106394327491063442544721952),(59,6973702526409863307294),(66,121508115734677),(67,116560246309013),(73,8781483441785309913118),(75,616563961967011159997517504542),(77,15705358563),(82,1090000867967975594),(85,1515673),(90,37727709716868790370236652285654467521941812666398),(93,633901471628318969762189910232),(96,55314924080989278437687326),(100,37783101309053563100954672),(101,7464518526307382927440030441127953),(111,309519165923762284773637333018),(112,529900599740840194489595379726),(132,123154966519841),(138,32342344752912628822712334),(141,36574175471427282584936465),(143,75262532177547534582202398),(144,6936818042713054355603),(145,41210895652326398800321087097438969886),(146,1085464278964977830),(151,14462490573459618586630),(153,9187311815255278272542),(154,633901471333153051284107296940),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,14499591230488700059682),(160,92918531571846),(161,95117554827398),(162,99515601338502),(166,77380403125894095123636397),(167,1085463728873414798),(169,10994520702001000833034),(171,788223404620783751),(172,1040428282691272873),(173,68915671629080378624761991),(177,8781690634856295686279),(179,73450729886136926427529384),(181,842274297670320275),(182,932341341543014542),(184,15385147569556775780426),(192,131957033476281),(193,13872496542212319518776),(194,16242262243),(196,8781442908839042203787),(204,42041784871398479021154815372195725342),(206,68915671624569631903293594),(207,130854300237993),(209,36574286205938771480215602),(210,1067475718978773158),(221,12987516684791496048670),(225,8966189578250794393630),(233,633901773822880373724507693211),(234,616567892894602463990108176414),(235,6826119561123374014494),(244,932347939015483531),(247,846779546430816403),(251,1099011912359174291),(252,8929061901822569136274),(254,8191345281055680061597),(255,1080987069898670224),(257,102816753819818),(259,100616656593031),(260,77380439978821255440015510),(266,37783396492987540009615416),(267,9482747978299311702166),(275,936862535504150670),(279,747680009636225049),(287,141303418191936),(289,35063091988392191936053318),(300,8929246549407895470222),(301,116009685147786),(303,636374026755025878766524383374),(311,9445818460806795878576),(315,1523886),(320,71031181128433539816243230),(322,3793231533279431424127201975263274),(324,4929217324340947711801869342769182),(325,16040878255),(326,14942313105852063088706),(336,1116941641694314521),(338,9187568539678377894089),(340,33800080203066184667471997697472494563501152198706),(341,1040449725382910154),(347,98967590600768),(348,279798327856874156190974746638),(349,9039990064794825138206),(350,511825890622937902013159709788298550116382),(354,6899906541816393212058),(358,9335174030107950284830),(365,1071983718934585510),(368,2028463814962558657141726528421898),(369,1117024664621293736),(373,579423041886100374585972310154),(374,1053963822531436699),(380,4827792908710909820252891741536394),(386,995390086119030925),(387,34760233285634986286137366),(399,8781650092016033906769),(400,1117015867252736089),(401,7932924193449306013726),(407,62568811071595577850773534),(408,27808651514382943346966542),(413,13577312604388663763017),(415,802155509466876339648008099527912893038584017519787859433466725007390),(417,1026944424327389391),(418,591788232640696666499959701521),(419,1670904189016703036),(420,1085492869623087313),(421,70428415494743934782554318),(422,104576031414278396255133725),(423,1071953480082710663),(425,1562817797422809148),(426,134702725243019),(427,69823694177381255864508555),(428,4868367632043137972941084997845134),(431,846779546028163211),(433,896317493198766215),(434,2698714157052506885537596282923730577136009230),(435,1094498968963571890),(479,1121521666105204940),(480,1094477526137757831),(483,41875712484219018030674546376369963038),(485,140752388219055),(488,1116994424494424089),(495,1094503367748239538),(496,178114303187985267666973199806001272694901035602673694),(501,133055739748507),(505,132503232192542),(506,75264561522086766345658570),(519,2515266406971510306941989988876316),(523,1139536064883155144),(526,591788233895120311053086605338),(527,62568368273160669619503134),(528,8818340900586088874014),(530,1139536064882999453),(531,1153060608667230421),(550,77380587624863328548389044),(551,13356005721448725102666),(552,72846193360510996046315680),(553,41875712504037241222968509138829836318),(558,15089733908562725388294),(559,1117027414004367540),(560,16242229475),(562,136355885326525),(563,2454431560583041301546289728946210),(564,124806650757288),(565,1153054011731779760),(571,698138216188919838),(582,77380587606847830393061548),(583,140753663410351),(584,38219098122736870331833049337699991582),(590,1062978716488294539),(592,1117024664621465768),(593,1080992019110232232),(594,1117020816129196200),(595,1117024664621220008),(597,69293514628534381390676508779802746962),(602,1071984816164249742),(604,77682376173224793014911115),(613,9482563316422213492875),(614,589330189051624733917454647434),(622,1080994218401956012),(623,623996741945458426917663637672),(624,1135039063399170220),(626,9298276039463032750258),(639,255044967790932805512935505942),(640,77379812753510445037584473),(645,6936818041062713122950),(646,5192910949640875522083311016607944),(656,76170591776981236353024093),(657,126459072635059),(667,287236849347498364010905354266),(669,134706416558269),(670,12282290311),(673,1080992019110232231),(674,1062978718233223343),(675,1135041812513849524),(676,1135043461982617785),(677,999917328870269063),(689,15033565217),(724,2028448957264014187361744988487686),(726,13651153631026661310546),(727,3547409),(728,3547417),(729,15089887040847405711394),(730,98967590600734),(732,343045836670818756239423834386959838937118),(733,3547423),(734,1121521666642092236),(735,27808651518889292021841934),(736,71032730812578761746538634),(737,1058448728514674830),(740,2028384577127457100133599765872650),(741,1715924790516842528),(743,12654610566797003505678),(745,133602609111123),(746,8191327261708562120734),(747,80273610948638),(748,1666430276203339874),(749,8781582527024694870155),(750,29319808829433623911571482),(751,1089951383434608754),(753,1139531114798727325),(754,14757656497436332810258),(757,8892118868581959295122),(758,74051171081433012991623218),(759,6899893027719043416128),(760,3547457),(761,1026919683100868776),(762,1080992019110232241),(764,36574286156395326617550880),(765,15052993570294320398402),(766,1135011022027186332),(767,77380034150464827499085888),(768,3023183),(771,3481935),(774,3383639),(776,284755528881373903497283764246),(778,3514711),(780,134702725243050),(781,3416411),(784,3514715),(786,37783211944482009621430304),(787,133605831123122),(792,37782916796574629366071325),(793,140753663516894),(795,13208413754460270772294),(796,29319808829438021958082586),(797,3023207),(799,139104396075230),(800,3481959),(802,61149315519776098861420077071406071838),(803,3416427),(805,3481963),(807,968374537145409671),(810,36574175493949131160223792),(811,13577312602189237452817),(812,1071960626908471438),(815,1860050425496748082),(816,3039591),(817,3449203),(822,824256600088977543),(823,102816753819802),(824,3449191),(827,104576695564619044209549341),(828,36574286124867380446691360),(830,3416445),(832,1135043453391888414),(836,3383667),(839,13577312602188029493265),(840,1094495120404332698),(841,8781442908837834277003),(842,8929151952371149840465),(845,684627416971264024),(848,8818512056613516525702),(849,9335174029561080512725),(850,3579060207452397232153),(852,37783212016548399215509552),(854,1135026963334570077),(860,343044837964751978963703097362079220498458),(861,596759038582136557562831954065),(862,8818534579561804955823),(878,1135030266030686301),(880,80273610948672),(881,963850593868234838),(882,981864992377716826),(883,71939498968770178855420046),(884,1134987379708313724),(885,626471413208890032879679529138),(886,174),(888,299615645461932312132019552281),(913,2454458798891753094050231674617904),(915,1040432130981970062),(916,1523770),(918,8929205985121787617370),(919,1562812850090164274),(920,284755528844466903997535723546),(921,1071985917487980717),(923,4868347825002214209357479223574558),(924,1135041812513890484),(925,569519521424225365398324953222),(926,1612398074985767010),(927,3383655),(928,16643981377),(930,3449209),(931,1661872248267030542),(932,13577312604388730871887),(933,833265447201144890),(934,8781650092566124912779),(935,36574286124865180886564896),(937,182),(938,36573843430029008950460454),(939,36574286196931022469922886),(940,1914086473058533414),(941,8486326530506415587462),(942,1117027414004408500),(943,1094477526137757846),(944,828762948495417479),(945,1094478076094898346),(946,12987016787981636935697),(947,309519165923762284772831928334),(948,9298276039463032791218),(949,9482666894264565645481),(950,4746393366419861239166219151720474),(951,309521583996834513706558095408),(952,356556051012297953759079956494),(953,76473561178222231981219978),(954,995363693812990016),(955,8781695141208057634991),(956,851266649557827642),(957,3121505),(958,633900564749477784462659281063),(959,3514721),(960,3383643),(961,34759975017706604842237978),(962,1715922041670615066),(963,1139536065151606984),(964,131396874534958),(965,27808651554922487624187926),(966,3449175),(967,2089306092920087586909012038434833),(968,3088727),(969,1697905443869343766),(971,59),(972,2810191),(973,1089999759597133854),(974,1153060607593250933),(975,2892119),(976,103366643826827),(977,8228094636420488282251),(978,309521584070549423607439925273),(979,824241204979908742),(980,8781708627814328426662),(981,1094498966211616915),(982,15200680133218263564344),(983,140752589545647),(984,3383631),(987,299615645461891783585207615510),(988,932341339932188702),(989,34760011924706101771681818),(990,2744607),(991,31435871735624143372337174),(992,1044962120432017583),(993,279805582297415733729370046486),(994,963853893275631759),(995,2170475350252355925755882562535503),(996,1157548806339616832),(997,1089921143441875008),(998,13208413754460270542886),(999,5192910949640875522083311016345768),(1000,122609438769182),(1001,842274297670189203),(1002,842274297670213779),(1003,3481969),(1004,1053911039865626654),(1005,1135039063399211180),(1006,3383659),(1007,3088747),(1008,70730351788228314701971594),(1009,846779546565034131),(1010,8043694750228364476572),(1011,109413420687498),(1012,3416435),(1013,71939609680763667063554182),(1014,1612380482732572742),(1015,589328980125787104889837568134),(1017,8191291231260732743815),(1018,14020088512500852293692),(1019,1071985919098314891),(1020,1071985919098216587),(1021,1035945567341568064),(1022,9335137999664885547178),(1023,8191345281055680061587),(1024,1103514963975757970),(1025,14020088508102268911676),(1026,9445795936210246402112),(1027,69521425950599287017750671),(1028,69521425950599287017750662),(1029,1562792506373488654),(1030,13577366650333239574576),(1031,9445777919612445196352),(1032,77379812717432715254587456),(1033,833262149740863630),(1034,1026944424662982860),(1035,100615380688935),(1036,1116994424494465176),(1037,6789226069126523469958),(1039,13872496542762007986201),(1040,1071958427885191337),(1041,9445831962807973642304),(1045,1094477526070509718),(1046,1094477526070542490),(1047,70124449834157238676676638),(1048,977398780709625990),(1049,12987016787981636993041),(1051,76171182144862937689718954),(1052,1094498968359362743),(1053,111230473072524620821168176),(1054,29319845736440270149648410),(1055,1099011914909311159),(1057,8966176068551893532811),(1058,12987052816778924392473),(1059,69519986937908556828139654),(1061,36574175471427834488602680),(1062,136905372844254),(1063,999917878962176135),(1065,569519823360496332880223518854),(1067,9445800442560935297229),(1068,824256049930616982),(1070,8781695141208057634985),(1071,309519165923789311318398599185),(1072,1103484725191131290),(1073,12765628834200420999194),(1074,13355924648408021327914),(1076,1860043827621675046),(1077,9039904513996642492566),(1078,139104396099806),(1079,981870491076845706),(1080,240188175867049786649616834577),(1081,29319698112943135964528654),(1082,8191340772507713495179),(1083,2170443156859309796560849382588430),(1084,968375087236792473),(1085,1612380482799722594),(1086,101167352135815),(1088,76171477315281164759933111),(1089,8781442908838840983698),(1090,309521584070549424159477661725),(1091,284758853980834210783664201807),(1092,309521584070648513799190675530),(1093,140753462059223),(1094,886438216774531133957932179486),(1096,12765709898993713274909),(1097,3039579),(1098,999917328870326343),(1099,17780026939692893590912096205661159430),(1101,1139544311555596466),(1104,1117027414004367539),(1105,1860035030454779926),(1106,8781492448434943377550),(1107,76473192009122789901680778),(1108,846779545692643467),(1111,103367400792108542938767439),(1113,1094477526137757862),(1114,465521978879489530049099808910),(1115,1508768004824498224),(1116,12618090908207934595091),(1117,140753260757167),(1118,1089999768119959582),(1119,842273746773524627),(1120,9445854496201421283509),(1121,842273747780214938),(1122,3813556050980778230162225634697355),(1123,9445854489604351516841),(1124,9445854489054595702953),(1125,1616856045618741298),(1126,1932097572362125344),(1127,8412557571359201657000),(1128,1094478076094898330),(1129,1135041812513841332),(1130,12987016787981905403921),(1133,8892402596458196713614),(1134,8966117537701804040339),(1137,34156139369260888915304480),(1138,599230082440861471039386992786),(1139,3039575),(1140,1067478470241165512),(1141,1080994218402029740),(1142,34155991763778151360233489),(1143,12618090910408166268950),(1144,12618090910408166268998),(1145,37783211944479808718897181),(1146,70424393500982588605923350),(1147,67404403669590202182320266),(1148,6752310054184538947718),(1149,1085466478122491934),(1150,103366643761299),(1152,1135011021960126620),(1153,6899906535768877908119),(1154,98416425255046),(1155,1085498366979874993),(1156,1040432681274695830),(1158,1914088672081821738),(1159,1049460773398061206),(1161,1099011915781652655),(1162,299615645461887275585989976086),(1164,74961998034795331998515350),(1166,4908892835657731691631724427624587),(1167,999919527356743773),(1168,1099011911687790739),(1172,34155733468823776722681870),(1174,53328528785437),(1175,1085496717980573866),(1176,130853696258190),(1177,824250550828744734),(1178,8781496958631842013354),(1179,589316285113255926692261986334),(1180,29319698108434585984573454),(1182,4827676530861130291938585771909150),(1184,12986944725439192760337),(1189,12987016787981905813536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1091955,get4 s1091955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1091955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c6335835b1145 0x12140c285550a4e 0x1b1c3e08483076e 0x2242eb864f0046) (w 0x48c0b0822b013a 0x93c12881910326 0x1a6411687970d7e 0x48e36c86ed0156)) (q (w 0x48a138c3b711dd 0x233c2da8239041a 0x1b3c01a807703ae 0x1b5a01ac7970d7e) (w 0x70403bc1c30126 0x1bb4127822b036a 0x1b52049c7970d7e 0xfcc0d481db067e))) (q (q (w 0x7ac49b81cf03a2 0x233c0c38253065e 0x1e5c35f86ed0d9e 0x70e13485b48247) (w 0x16432841d78416 0x175c032868b0196 0x108436a88b5118a 0x1b44230812309ce)) (q (w 0x61c04b86c504a6 0x8644678241065e 0x1b3c0f981eb03e2 0x1b6c0eb86ed0156) (w 0x25e3cb86bf006a 0x66428485030b15 0x103a065c7970d7e 0x110417a80dd06fa)))) (q (q (q (w 0xa1c05b88ef072a 0x16c4306877f0de2 0x19d433586730be2 0x128442582bd053a) (w 0x61424186d10f36 0x8b436686c30dae 0x47436a86d9076e 0x16d410686eb0d96)) (q (w 0x1e5c35f86db03ae 0x1f0206ec0ab0d32 0x149c04d835b11ea 0x74406580dd1136) (w 0x1dcc36381cd076e 0x193c00d80230db2 0x16d42eb8133041a 0x64c044809d043a))) (q (q (w 0x94404981870322 0x1b6c0eb8097049e 0x1afc36086ed006a 0x2ac34c822d0f2e) (w 0x5bc03b81c8806b 0x1de01a86ed02ea 0x193c049c9150d8d 0x8ac044809d0bae)) (q (w 0x8b43cb86bf04a2 0x1b640b780ab0d32 0x1b4427386d5047a 0x1dc27986c509e2) (w 0x1dca04bc0350dda 0xf1c36b879b0bda 0x64404b81e703e6 0x13b411687970d7e))))) (q (q (q (q (w 0x1b6427886d1090e 0x1dc27386d5047a 0x1e7204bc0350dda 0x79c26e81a30606) (w 0x93c22686d70f36 0x1afc04b85b90ec6 0x51c0a4822d0f2e 0x121c14584ed0b26)) (q (w 0x8f436c84f10da2 0x1bb403b84e70daa 0xf642254097806a 0xdcc16c88070e6e) (w 0xc0417e83f90d92 0x13742c3828f0526 0x121c36286d30982 0x32e36a86d90da2))) (q (q (w 0x3761db829f1095 0x104c3bf894b0d95 0xe0428f83730cce 0x374363880706b6) (w 0x14b4065858907fe 0x1b5c3cd810f0346 0x7c410d82470d4e 0x71c13581e703e6)) (q (w 0x1e5c35f85b90182 0x51c0558699045a 0x165c360817502de 0x1b1414584ed0b26) (w 0x13c4368848709e6 0x139c36a823d0db2 0x25c01a86ed00ee 0x24c32783228183)))) (q (q (q (w 0x644122822b013a 0x1b4436280970182 0x139c27884f30daa 0x8f437686d900ee) (w 0x1e5c35f803502de 0xd60558699045a 0x123422688eb08bd 0xd601a875280ef)) (q (w 0x15b2049c3ed0fc9 0x25e2cd8541070e 0x110414c83910ba9 0x18843bf847307c6) (w 0x146c33286670c82 0x1bb2060c6d70f36 0x1b12065c7530e4e 0x110c1f28853061a))) (q (q (w 0x1dfc31080c108e6 0x146c33286670c82 0x121406586d10f36 0x1d4c3b186d70ae2) (w 0x1afc01a892d03ce 0x22f428d40c18f2e 0x1b1c36286890556 0x11041b082d90c52)) (q (w 0x3041d886390bba 0x162c29680a50da6 0xbfc4968003007e 0x24c36480d90606) (w 0x109420b82970d4e 0x79c36b859b0d9e 0xffc47e80c5049e 0x1afc129876307d6)))))) (q (q (q (q (q (w 0xd43a980970f2e 0x18a43cd865e8183 0x24b40498441014a 0x1d8c36b825301b6) (w 0x1afc12781e70ea6 0x20f2049c3ff0f2e 0x1b241b086c1023a 0x160404986a70836)) (q (w 0x15ac36386990a5a 0xec416583c907ae 0x1d8c36b859b006a 0x1afc12980c50ea6) (w 0x32e06083ff0f2e 0x76c0af842107c1 0x175c0d886ed03a2 0x1e5c35f80d101c6))) (q (q (w 0x2a405f40db8ea6 0xe9c36383b50d32 0x24c06b83e90bae 0x233c06d86a70852) (w 0xb3c29685810daa 0x15b424d849f0586 0x1b4423080cb0ae2 0xfac47e859b0d9e)) (q (w 0x93c0f580850ec6 0x25c3cb86bf04a6 0xa3c21d80350ea6 0x1f0437640858182) (w 0x24e24b85710582 0x1d4c01a80c1010a 0xb6429b40858b36 0x29436286d30f36)))) (q (q (q (w 0x14b42c086d1044e 0x15b416484970586 0x3641e9803f0ae2 0x1e1c21186c90fca) (w 0xffc04286cb0826 0x1b5c2cd80350d9e 0x93c0f387530ec6 0x1afc47e8253018a)) (q (w 0x24d437640858f2e 0x112c46785970352 0x163c12782c9093e 0x1e8c37640978b36) (w 0x135c216854301b2 0x94c04b829710ae 0x16342a0858f11fa 0x1b1205fc59b0ae2))) (q (q (w 0x1f5c44184f30e92 0x30628d86650dda 0x233c36a879b02ee 0x1b3c26d84d709a2) (w 0x1b5c3a987970d7e 0x32e24284c103ce 0x6a4269879b0181 0x126c24f86d5119e)) (q (w 0x2fc36580cb052e 0xd43678571090a 0x1d4c3b186d704a6 0x14b447e824f03ce) (w 0x163c260858d0a82 0x166c3cb86bf010a 0x12fc26e40bf8da2 0x24d415d83f10352))))) (q (q (q (q (w 0x1b0437686bd0b32 0x1e5c35f8253006a 0x1b1c40087310d92 0x1b5c47e828f0792) (w 0x94c06287530ec6 0xec4042858f0b1a 0x1afc353859b125a 0x102c17040c18f2e)) (q (w 0x110401c8333080e 0xcec25684af088a 0x199c3eb864b0efe 0x1b4c3cd851b0cca) (w 0xbbc26b84d10daa 0x1b3c49680c1052e 0x79c36b86cd0d86 0x16342a0852d049e))) (q (q (w 0x166c042858f0982 0x1d4c3b184610da2 0xec435387970d7e 0xad41134039817e) (w 0x221c001803f0d8a 0xfd436986c901b2 0xbf426883010d8e 0x1b2c2de83c507a6)) (q (w 0x1b3c05f83b10072 0x1d4c3b186d704a6 0x2142c784c111fa 0x1b442cd87970d7e) (w 0x1b1414f83988073 0x1b1c113861506c2 0x6c05880230cce 0x1e6c114851b013a)))) (q (q (q (w 0x136c268830102b6 0x1e5c35f86cf05fa 0x2fe36b8753006a 0x7600e801b0451) (w 0x30616482c70ae1 0x1a2a065c2a7044d 0x6bc328807b00b2 0x233c36587490352)) (q (w 0x127c16780970daa 0x13042b884850936 0x2fc14b80c1003a 0x1b2412980d10bae) (w 0x14b436880390bc6 0x1d8c12781e70b1e 0x16342a088fd0d9e 0x166c3cb86bf010a))) (q (q (w 0x147202cc0350ea6 0xd84457807b91ce 0x1641d883bf0d8e 0x175c05f86d70d9e) (w 0x1b2447e825301a2 0x14b436880390bc6 0x166c042858f0b1a 0x1afc3b1824f03ce)) (q (w 0xf9a02cc7530f2e 0x1b1c16883610e5e 0x16436282a50196 0x2fc14b801d0182) (w 0x178c06886c90bae 0xd436786d10072 0x79c3a987630dae 0x23f412980c5049e))))))) (q (q (q (q (q (q (w 0x16342a0852d0b1e 0x1e5c35f859b010a 0x89c16d88e88073 0x175c0b2801d055a) (w 0xb4420386a701a2 0x199c31083e707c6 0x1b1c36483610a3a 0x10c421b84350d96)) (q (w 0x1afc36784ef0b32 0x3143a980350f2e 0x1b3c049829680b3 0xac2049c753006a) (w 0x8a423f8023073e 0x61424c88c902ba 0xa3c26d84d1119e 0x150401c80590126))) (q (q (w 0x2142c6858f0a5a 0x94c47e86d703ce 0xd43678763049e 0x166c3cb86bf0ea6) (w 0x12041ce88308073 0x23243dc801b0b32 0x166c39384f10932 0x55411182290116)) (q (w 0x99413485b50dda 0x1d4c3cb86bf0072 0x16c0ff4059806a 0x18c1fc83090d92) (w 0x6c2eb80430076 0x7240e3859709e6 0x5dc2c18585052e 0x15c42b686a3093e)))) (q (q (q (w 0x22cc166859b0d9e 0x88c114808b048e 0x9a42da86ed02aa 0x1e5c35f803904ca) (w 0xee02c80350ea6 0x223441983c50d95 0x194432d873f0efe 0x1a2c0ec81130d1e)) (q (w 0x6c36285d700c6 0x7240e384f309da 0x1a9c360848502ee 0x22cc16686d504d6) (w 0x55411182290116 0x99413485b50dda 0x1d4c3cb86bf0072 0xec1d88059006a))) (q (q (w 0x1b2c1e286c680b7 0x1dfc1898833105e 0x146c33286670c0e 0x1a2c3cd83370226) (w 0x15402180630a8a 0x1b5c3a987970d7e 0xf5405940858762 0x20cc3658093878a)) (q (w 0x146c08986670efe 0x170c0ef879b0d16 0x1b042eb8085038e 0xb3436a826b0d4e) (w 0x8a404588b30dae 0x1bb40aa822303ce 0x1afc13282690b6a 0xec402c86d10f2e))))) (q (q (q (q (w 0x15ac2c1852d0076 0x166c3a9803500b6 0xfdc36440858072 0x20042cb879b060e) (w 0x2c40e785c30d8e 0x1afc45986d7003a 0x8a4045809d0f2e 0xd43a9822303ce)) (q (w 0x107c04286c4812f 0x16c2b58585012e 0x164368803b0762 0x8a4111808b048e) (w 0x9a437685b502aa 0x1afc2cd803904ca 0xe63a980350f2e 0x18c32d81091199))) (q (q (w 0x74402183330c8a 0x107c3628041039e 0x1b2c2eb87970d7e 0x168c36a86c10dda) (w 0x1ce42b585930b42 0x1afc459822303d6 0x1b6c3a980350f2e 0x1ce201dc3b10072)) (q (w 0x2cc112820903e6 0x168c1e283d50ad6 0x7cc0f5854680b3 0x95401f865880b7) (w 0x16d43b18289010b 0x16c29686db0e72 0x1afc3a980390712 0x175c2b586190f2e)))) (q (q (q (w 0x1d4c01d86ed02aa 0x25e3cb86bf006a 0x44401e87d90c61 0x34435386dd0026) (w 0x1e8412a825701ae 0xe436d87970d7e 0x4e2d086d50d96 0x42436981d910bd)) (q (w 0x233c49e82810d16 0x1b543608013043e 0x1b2c04b85930b42 0xec376815500b2) (w 0x1e5c35f86cf0bae 0xe436d8753006a 0x57c0e740138762 0xf62c986ed0077))) (q (q (w 0x16c0a5815b0445 0xf42b583890e72 0x1b3c00983c1003a 0x1d4c01a87970d7e) (w 0xfcc2fa40138072 0x7ac3768727038e 0x1afc00e853d0446 0xb2c3a980350f2e)) (q (w 0x23ec092403d8026 0x13dc05a865080b3 0x1e6c34584c3066e 0x71c27680630da6) (w 0x1b4425181770392 0xd445982cb090a 0x1b543cb86bf0ea6 0x25c24c85b4812f)))))) (q (q (q (q (q (w 0x107c362805903aa 0x4c2ad80390db6 0x7ac114803d0bae 0x1afc3a980350446) (w 0x144a04bc6ed0f2e 0x16f41e7834909b2 0x1b2c0848940816b 0x11d4321877f016a)) (q (w 0xa040f4879b0d8a 0x7ac467868b11f6 0x1b3c112893d03e6 0x1d4c01a87970d7e) (w 0x2d636084e70762 0x1afc2da85eb04a9 0x34416240bf8f2e 0x2cc1ce85988183))) (q (q (w 0x304353840d005a 0x1e5c35f86cb017e 0x87c27380390db6 0x1df40b086d1016a) (w 0x5cc376855b006a 0x158401e85d702a2 0x25c3a98013090a 0x58436880b50126)) (q (w 0x5440b986ed0efa 0x158401e85d7012e 0xd400984850ab6 0x95435f40138ea6) (w 0x87c02c402d8f2e 0x1d4c2da85eb005a 0x1e5c30c86be805b 0xd400985a10ada)))) (q (q (q (w 0x1e6c4658474807b 0x24e0f381f30dae 0xb41408151044a 0x1afc01e85b500b2) (w 0x15b429684850f2e 0x16842b884950da2 0xb63a980350026 0x73a01ec01d0075)) (q (w 0x57c0e3811f0842 0xd43cb86bf003a 0xa242a340978ea6 0x14b430c82910b6a) (w 0x13c42b8856d0946 0xd43cb86bf0b26 0x2d601c86db0ea6 0x102042c085049d))) (q (q (w 0x5841ab80bf834e 0x21402d82910946 0x1e5c35f85570b32 0x2d404b85d70072) (w 0x32e3a98013005a 0x113c2ba82f10519 0x1f5c325867b0676 0x54c33286890bc2)) (q (w 0x1b443cd82850a36 0x1b5c0c283770eee 0x1b2c0f381f300b6 0x32c2b885a3010a) (w 0x1e5c35f86cd0d86 0x25c2eb80330366 0x130c0cd8013016a 0x1d4c01a82810da6))))) (q (q (q (q (w 0xb436a80390db6 0x21404986d080b7 0x754242815102c2 0x1e5c35f805b0ade) (w 0xb405a80970bae 0x1d4c01a82810026 0x19440ec865680b7 0x11d449e873f0d16)) (q (w 0x1b440f9821f0f36 0x5440b080850d96 0x7542d186c1090a 0x16c296856d0ade) (w 0xd43cb86bf0502 0x25c2eb86d50ea6 0x16e009802d016a 0x1b2425d876d0d89))) (q (q (w 0x11c3a6840d09c2 0xa3c16480c501ae 0x128c12a86cb04ae 0x15bc2ca85a30f42) (w 0xe436d80350ada 0x1a9c36788cf0daa 0x1afc3a985b50182 0x47c0b086190f2e)) (q (w 0x175c05a805b0b6a 0x1e5c35f802d012e 0x1f62016c0130ea6 0x95c27086a906ca) (w 0x151c19b82530526 0x15bc345803f0a5a 0x5dc0ef86c50bae 0x1543dc801b03a2)))) (q (q (q (w 0xe436d81cf0392 0x1afc45981470026 0x88c0f382290f2e 0x55402c86d5006a) (w 0x16e01681490ea6 0xd2c33286411119 0x151c3cd83830a36 0x1b4436284850a5a)) (q (w 0x13cc27685710ada 0x16c2cb859309e2 0x22cc11186d703ce 0x1afc016814902aa) (w 0xe43a980350f2e 0x952009c6ed0026 0xe6112802d8112 0x1afc009805b83e2))) (q (q (w 0x4e3a980350f2e 0x24e20487850fe9 0x25e36d82650385 0x1d4c0f880350071) (w 0x24a01cc7970d7e 0x344499409386c2 0x2d63a987970d7e 0xd4a065c01b08ed)) (q (w 0xd6c2a283e30982 0x36e29285270136 0x1a6411a810f050d 0x1b1c34388790be2) (w 0x36c36b80930fea 0x16d40e886190d82 0x102420e80851106 0x31412b80130db2)))))))) (q (q (q (q (q (q (q (w 0x1b2402380b50d4e 0x89401085d701ae 0x1e5c35f82550072 0x88c376816102aa) (w 0x55404b80350ea6 0x1e5c35f82230dda 0x12fa04bc753006a 0x18c34540b589da)) (q (w 0x36e0e881d9038e 0x170c084c4ed0ff1 0x1a3c19b87468223 0x47e02a80630d16) (w 0x12b411884c70b91 0x17c43ee82870966 0x44c347865d0ca2 0x47c0e381df0d16))) (q (q (w 0x4c36c86cd0d6e 0x1b1401981690366 0xe43cb8003083e 0x47e3a9815501b6) (w 0x77c029841907f1 0x73c0e3804b0b2e 0x8d405686988247 0x17c439f8287111a)) (q (w 0x44c347865d0ca2 0x1b2409180630d16 0x1e6c08f82d105b2 0x1b1406d81110da6) (w 0x1a9c01c8003083e 0x5543cb86bf0d82 0x1b4424384610ea6 0x372089c0130db2)))) (q (q (q (w 0x1b1c11a86c50f36 0x2c434c816d0b86 0x44c2eb8037003a 0xe400986d90da2) (w 0x8a43cb86bf0d82 0x3763a98155006a 0x151418984c1116d 0x10c0c28299066e)) (q (w 0x175c3bb87c10d16 0x7440bb81df0d8a 0x56402a87b90036 0x8a406e872709e2) (w 0xe401a87970d7e 0x16436a875302aa 0x9ac13488cf02aa 0x7ac0f982570d9e))) (q (q (w 0x1afc04b82470ea6 0x7ac13640dd8f2e 0x130c05286d28227 0x1a2c19b86a90982) (w 0x1b1406d804300c6 0x175a052c0390f72 0x1b0405280db803a 0x1a0436d8257006a)) (q (w 0x4c0f986d701ba 0x25c0f580590daa 0xe43cb86bf0ea6 0x1b4c2618722814b) (w 0x71c2e186d103a2 0x16436a80a50e4e 0x1b6c0f581e70db2 0x7cc36b80dd0d02))))) (q (q (q (q (w 0x1e5c35f8753012e 0x16940a640598026 0x121c20686d50d96 0x190433d84750fea) (w 0x1e6c28d86650d12 0x1b4414081ad0d4e 0x5540b088cf033a 0x1b6c340805902a2)) (q (w 0x1b6401a86cf01ba 0x79c12b80390026 0x25c0f986d7048e 0x1bb43cb86bf0ea6) (w 0x1afc47d893480b3 0x1bb427380590f2e 0x1afc0f5824e812f 0x25c02c87530f2e))) (q (q (w 0x1b6424386d5012f 0x16412740a58026 0x113206ec7970d7e 0x12da03bc0770352) (w 0x73a08fc8370352 0x11c0aa85d7003a 0xa0427680b5119e 0xe43a980350d9e)) (q (w 0x1643cb86bf04a6 0x4fc09741238dda 0x11d431b84c7002a 0x8c411986410e46) (w 0x146c0d186650506 0x9cc09186d30f36 0x1b5406e81e70d82 0x11c423080a5012e)))) (q (q (q (w 0x1b6410986cd0d6e 0x1643b186d70026 0x563cb86bf0ea6 0xd439380cb1211) (w 0x36a04bc0390ea6 0x2963a98035007e 0x1b4412980970dd9 0x1e5c35f8059002a)) (q (w 0x1b241b087c6802b 0x175c40480d70d8e 0x71c1ff815f043e 0x1dc2c681d30d8a) (w 0x165c2c984f3014a 0x13d40f5852d0072 0x1e6c36986d9090e 0x1b4412784610246))) (q (q (w 0x1a0412986ed012e 0x1d4c3b186d7002a 0x1643cb86bf0026 0x1a2c32886568197) (w 0x87c23a893d0e7e 0x29436581cf02a2 0x220c0e880770b3e 0x121c091879b0196)) (q (w 0x1bb404b86d108c2 0xe436c803509ea 0x1a0412781eb04a6 0x4c3b186d7002a) (w 0x1e5c35f875300b2 0x1bb427388828027 0x7ac00986d507e6 0xe402c824f04a6)))))) (q (q (q (q (q (w 0x4e3a987970d7e 0x89401080890bad 0x1afc022824b0446 0x4c3a980350f2e) (w 0x860e086ec802b 0x4c3a980350446 0xb441fe86c88073 0x12cc1ad836100b3)) (q (w 0x18f430a86470732 0xa7c24284730c86 0x5c3cd86c702fa 0x1b4c36886c50162) (w 0x13c4279850b119e 0x1bb40c381930372 0x1b5c0108229013a 0x5401c81f3048a))) (q (q (w 0x1e5c35f86cf0b2e 0x4c0bf8753006a 0x88c25a88ce8043 0x175a01cc15f003a) (w 0xd436780390fc6 0x6440c380210ea6 0x4c3cb86bf0dda 0x1f8c3a94039802a)) (q (w 0x25e00a87970d7e 0xffc22483b10375 0x166c2c785990ae2 0x12bc26084c30db6) (w 0x1994333864b0efe 0x84009817f006a 0x168c1ac87e0814b 0x15bc2b586c90b2a)))) (q (q (q (w 0x147c296835b06c2 0x8401a80a50a36 0x1afc0c986d30322 0x1b5400a80130f2e) (w 0x1dc2cf86ca802b 0x121c11a83c70236 0x1a2c08c80150db2 0xfcc0ef86c70daa)) (q (w 0x7ac46780b10046 0x88c11481cd03ce 0x25c2eb815f003a 0xe43bb86d10f36) (w 0xd436780370d32 0x61c36080210ea6 0x64c0c286d70322 0x4c3cb86bf0dda))) (q (q (w 0xd40af8222802b 0x5412286ed0ea6 0xe63cb86bf0026 0x12ca03bc4df0269) (w 0x18343ee827100b2 0xedc3d6801302fe 0x64c36986c1046a 0x5412486d70dda)) (q (w 0x16600987970d7e 0x168c36a85210921 0x166402c86d90b42 0x175c12482570042) (w 0x64c3cd84710072 0x64412d80370d32 0x1b6c1318225013a 0x88c0aa85b504ca))))) (q (q (q (q (w 0x61c3a98035048a 0x1afc00a80130dda 0x23bc3e840218f2e 0x190c14f86150d8a) (w 0x12141d884750f7e 0x165401a856b0ada 0x221421686c880b3 0x1b642298235076e)) (q (w 0x1a9c087802100b2 0x99410882630db6 0x5440aa809d0b6a 0xdc11182250d32) (w 0x61c3608753006a 0x91412b86d70322 0x1bb40c9879b002a 0x8600987970d7e))) (q (q (w 0x88a01bc0af0449 0x84368805982c2 0xe42eb80370d8e 0x1d4c01a8015048a) (w 0x1afc00986ed0322 0x96c1ef40158f2e 0x7cc459822502c2 0x1bb40c88193002a)) (q (w 0x1d4c01a87970d7e 0x174c2bc40138026 0x1dec3fa401587c6 0xd1c28d40218882) (w 0xe63f38222806b 0x20fa04bc26504a1 0x12434840a590c2 0x165c0b140cb808a)))) (q (q (q (w 0x3760aa822881b7 0x4e208cc18711f9 0x88a091c00d000e 0x138c3fe412f83da) (w 0x4d6449851e8267 0x65c25f852304a9 0x165443a80d70b26 0x12dc282811e827f)) (q (w 0x2414490411f8b26 0x54e13a8012829b 0x1c1a0acc27d0025 0x7cc293415b82a6) (w 0x5960a5881882c7 0x178a0b7c1610349 0x33c0f741738326 0x2160c8808482fb))) (q (q (w 0x6220ccc0cf04a1 0x72a0c4c59300c6 0x6be2c9819500d2 0x73209fc2e7027d) (w 0x762c9801d02be 0x15b20d8c2030481 0x1e5c37b41b987aa 0x14ac313836e8377)) (q (w 0x19f430d80148387 0x756273886c802b 0x12ea0ebc3330de1 0x24120d0c1a10352) (w 0x24241118041069e 0x10447b41d982c2 0x7be22c851e83db 0x21720ffc0a70dc5))))))) (q (q (q (q (q (q (w 0x82c111420982f6 0xa6c2394205840a 0x89e04e82288427 0x1ad20d0c0430341) (w 0x233a118c6b30a5e 0x57c0f64233830e 0x9260c888a8848f 0x23e2139c0d10339)) (q (w 0x233c00680070016 0x9442fe825484fb 0x5b6034816c8503 0x12ea141c4050af1) (w 0x73a0c7c18f09aa 0xd54005428580d6 0x61c0ed81ca850f 0x77c0aa81cc8513))) (q (q (w 0x55442c81cc851b 0x48e0058122851f 0xa5e006800b01b1 0x21f412787a10271) (w 0xa9643486288537 0x9f2153c2e50975 0xa9a11bc23b046e 0x89211dc597032e)) (q (w 0x4dc1114237846e 0x8de4678236854f 0x9a4156c18d04a5 0xc00280d8855f) (w 0x2c467809681b3 0xab613382ac8563 0x662153c13b054d 0x10042fd419983e2)))) (q (q (q (w 0x9a415b42bb8806 0xb0e06786e0857b 0x952162c1010d55 0xb7c1f342c781ae) (w 0x34437040cd819a 0x21f405381368593 0x1a7a165c2250446 0x1a62083c10d020e)) (q (w 0x1c02166c10d023a 0x121c38942cf8772 0xb3e167869c85a7 0x39c074838d0131) (w 0xebc01288088133 0xb041ed40258452 0x117a073c3a9075e 0x21a074c75d10d6))) (q (q (w 0x21e41d480bd070a 0x5dc23e4087815a 0xbec17640bd82ba 0x56e218815a82bb) (w 0x6220bec26302f9 0x344156418983b6 0xb062788776855b 0xa1a0dcc5a30371)) (q (w 0x13cc142428788de 0xa3e2cb828e850b 0x292123c597048d 0x140a640a583d6) (w 0x76627881d8829b 0x1f3a0f6c59703d9 0x1a425c42d588d6 0xb76021891c85b7))))) (q (q (q (q (w 0xdc41c0829305d5 0x4ec12a42df8fc2 0x152c00f88e485c3 0x186c3f484aa85d7) (w 0x17e19b805e85db 0x1ea2177c0c70b9d 0x1792178c15509da 0x14bc47940018002)) (q (w 0x1de03b82d485eb 0x15ec2bb84090461 0x11e2118c5770e5a 0xcac14c880d0c76) (w 0x8c216ac3250652 0x8c62618803123e 0x1a5429784590069 0xd6261848709ee))) (q (q (w 0x1474395835b10e9 0x1c7c358852f0cee 0x1a243eb80350e6a 0x8c433d86830f02) (w 0x8c60638876806b 0x9c217ec2d10095 0x205c23c42ef85de 0xeb41ad82990a3e)) (q (w 0x7c401b42ff8752 0xc060858832806f 0xc2605980890a15 0xc3611181b5049d) (w 0x48a187c34f0611 0x5540204123830e 0x149c1c480e68647 0xdac46e81f5015e)))) (q (q (q (w 0x7d6308871881cf 0x41e08382cd0d81 0x1a72166c2670499 0x186208ec6f3023a) (w 0x220427288b30382 0xcb60f9828b1226 0x26c197c0a509c9 0x1bd219cc1f31086)) (q (w 0x8d437883330796 0x1bcc37e86fb0d3a 0x10ec2d3879704ee 0x1e2418f8706846b) (w 0x41c18fc8e30bf2 0x11643ab82d10532 0x121c261852f1112 0x1c7438c87150772))) (q (q (w 0x9d434f87130e2e 0x1bb40d988bb0026 0x1d6a19dc43b0b4e 0x1bb219ec1f1015e) (w 0xcec196c599065a 0x1ca219dc43b0b4e 0x6a43ed433f8f2e 0x1a40e584bb064a)) (q (w 0xd1e276819505ca 0xcec3cb811d0469 0xb4414c831e823b 0x222422c84c30eae) (w 0x1c6438a84870a5e 0x6cc0a987130e3a 0x8d621d85a71176 0x8d418fc1530e2d)))))) (q (q (q (q (q (w 0x13c17e42358dda 0x64406880631112 0x1c6437087150d56 0x9d408087130e3a) (w 0x1f5445d80130ac6 0xc7c11a80ab0876 0x47421d85a70dda 0xa641ad8242809f)) (q (w 0xea4243852f08b2 0x1c6438a80ad075a 0x9d438487130e3a 0x1bb418f88bb0026) (w 0x169c02783b10766 0x1e9a027c11d0876 0x2204153411d815a 0xcb40274235827a))) (q (q (w 0xa0a027c43b0b4e 0xcfa121c4050b96 0x16141fc404f809e 0x26c024883f0386) (w 0xa0e421825104aa 0x16cc39f82130bf5 0x131c31482010a62 0x111437885f9098a)) (q (w 0x1c1c22c833311c6 0x4440b4816d0e2a 0x954134821f119e 0x1c3c38887050a16) (w 0x4460c884870dbe 0x1e2439f887b039d 0x211422c82d90c52 0x2d42ee84070e2a)))) (q (q (q (w 0xfc02386ab0e16 0x44406280d101ae 0x44624381b30322 0x46c0e680670d19) (w 0x554111822d02ea 0x1f0c2f787890e0e 0x22404b870904aa 0x4443708905015e)) (q (w 0x1c1a088c1b3013a 0x5540b6822f03ae 0x94c13482b082d3 0xebc39f873c83af) (w 0x1c241ad84590c52 0x1cc431c8715108a 0x1aac38580b5080e 0x31406880d7008e))) (q (q (w 0x1c440c8816903ae 0xc9c3834169890e 0xcac19981c1037e 0x1d5437882030532) (w 0x5440aa822d0482 0x1b840f888bf044a 0x1a7c243811102d2 0x101c3084111820e)) (q (w 0x1fbc02381d682d3 0x6fe383806902da 0x1a3419980670e0d 0x5d408d86f1039a) (w 0x8060aa8221045a 0x84e12a80970bdd 0x33c38587310d55 0x8be10980c501aa))))) (q (q (q (q (w 0x6fa088c1110e25 0x1b843e181910f12 0x27405680a70e12 0x6fe38987110366) (w 0x1c5422084590549 0x1aac38580b5080e 0x75c06880d7008e 0x644388815102aa)) (q (w 0x55411742a58452 0x7c401b82210e12 0x1c4c0df82a50dc2 0x664370422f8156) (w 0x4420ccc26b0492 0x4463898487045e 0x75c134818903a5 0x55409585ef0016))) (q (q (w 0x1f5404381eb0276 0xea405582250452 0xee4384869f015a 0x1c4421d83b10766) (w 0x40400940878332 0x1aac04381110257 0x21e23087190332 0xa5c0aa88131165)) (q (w 0x99413480d7007e 0x7cc0c8876304aa 0xc242be814c8223 0x24429f81628313) (w 0x1d7c10082130482 0x1f0c3c485990312 0x1b840738709013e 0x10ec34f80130222)))) (q (q (q (w 0x66438987110366 0x892073c1f302a6 0x54c07380ab037e 0x2ac43c40e783e6) (w 0xecc1dc87090d3e 0x6cc09580e68367 0x66404386ab03e6 0x1ca402786ed02a6)) (q (w 0xa0a027c31f0f2e 0x634158408783e6 0x33c16440e783ae 0x40636081010d56) (w 0x4e2043c009010d 0x4ae129825103e2 0x6ea0c6c0ad03fd 0x6fe1d883b30752))) (q (q (w 0x1a6a0e9c2c50d81 0xb3a0c6c089031a 0x75e056869904f2 0x22fa0ffc4f30651) (w 0x47434d4201815e 0x8be0f88254823b 0x5141e842498326 0x50608e82a70282)) (q (w 0x74c08b810d0d4d 0x43608685d6822f 0x218c38341d38dc2 0x432135c7150e16) (w 0x43608b8101019e 0x13e02787410e35 0x1cea13cc0870671 0xa0e1b9829106fe))))))))) (q (q (q (q (q (q (q (q (w 0x954129892f0225 0x1cc2089c1970266 0x1c2435583b3018e 0x9e414bc2750e32) (w 0x117414e82ba854b 0x28c05088f10882 0x1c6438483b311de 0x1c1438786df0e26)) (q (w 0x16b2050c77f0c2a 0xd8422c871d0cce 0x1c2438a81990142 0x1bb413a87130e32) (w 0x72a050c2790066 0x11b400586ed03c2 0x12dc3fc892f0182 0xa9405084e3032e))) (q (q (w 0x9e42308013009e 0x28e13a870a8143 0x14a050c0130142 0x12c0a781dd0682) (w 0x1c1c03481e9064a 0x64427382d105b2 0xbfc056869e80a7 0xec41dc86410cc6)) (q (w 0xf942ee861f0c3a 0x116420380c700a6 0x1c4c38c86ab0e2a 0x1bb4230811304ea) (w 0x14e0508013009e 0x95c34485d90499 0x101422082430c52 0xa640a887588227)))) (q (q (q (w 0x146c1d682290cca 0x1a7c0f380ab015a 0x44c1d883b90366 0x66422c871d0a5e) (w 0x9d438987190e2a 0x53e031814e8227 0x64405081130025 0x24c2029c0530dda)) (q (w 0x65c0998599023e 0x14c27184610ff2 0x6443764053809e 0x28c02981f304aa) (w 0xbb431540538026 0x6cc1b0852f0882 0x1c6438487150e3a 0x28e19e81408143))) (q (q (w 0x1c740f884050141 0x4a050c1530dc2 0x2840a98199052e 0xada050c6ed00a6) (w 0x2ac0b282750cde 0x22fc01b801302aa 0x14c0508141015e 0x64c17040a18dda)) (q (w 0x1bb405081138492 0x1674197405380a6 0x139c0c985990136 0x14c37681f304aa) (w 0x54c3854053809e 0xa0c404405380a6 0x14e029833e8143 0x6bc26585070975))))) (q (q (q (q (w 0x6560ca84e305ca 0x13920cbc1e10645 0x4e40a2813b0266 0x9fc33c4133827a) (w 0x1c0c29784050486 0x4f63cb86f30dfe 0x7220a2c7970df1 0x6be27381e102aa)) (q (w 0x12602480091239 0x2432121c35f0255 0x14640d7866502fe 0xfe41ad82b705a2) (w 0xffc0fe826704c6 0x95c47986250d56 0x1c5422c86ed0486 0x7f6389804f0e32))) (q (q (w 0x92408982e71239 0x44c05142798dda 0x138c13c888b027e 0x14bc029804f03fa) (w 0x1fb411441138e32 0x146433280ab0c82 0x7f6389871508b2 0x1b840fe813f0c65)) (q (w 0xea414c835b06d2 0x1c2434f80ad075a 0x44c1d883b30772 0x13c38c871d0a5e) (w 0x94a089c15300a6 0x1bb2024c12b0092 0x13c089812b83aa 0xce411a4113867e)))) (q (q (q (w 0x7f63fd8706827f 0xfdc1b6813f067d 0x58a13cc0530226 0x4fc128836d08ca) (w 0x9e4029833f03e6 0x32c043413f8226 0x7cc4168633114e 0x4fc02782770b3a)) (q (w 0x4fc0ea80530226 0xa5c3854053809e 0x119a043c1530026 0x153c130835d05ae) (w 0x1fd441e83e503f6 0x1c5415b86ab0a5e 0x1c4c38c870b0e3a 0x18a43c087050dbe))) (q (q (w 0x18b43a2862b0cfa 0x9d4065c6ad0882 0x3440cb85eb0026 0x14c0628009008a) (w 0x44e02786ed09ce 0x4fe37286b90dc5 0x31409f80cf010d 0x2ac0b280ca827f)) (q (w 0xdc115815502a6 0x5040478089019e 0x14c0628113027e 0x9d434f40cb8dda) (w 0x21c1d48013015a 0xee41d8805301a2 0x6341d440138196 0xec40298013027e)))))) (q (q (q (q (q (w 0x4e06583b90766 0x17ac46781530365 0x47414a8045032e 0x4c048837506e6) (w 0x139c02980cb0772 0x512009c04f0dda 0x282043c013027a 0x6ec2cc82db03ae)) (q (w 0x2404383b30772 0x13c37684e700a6 0x2440df40cb8026 0xee40dd811d031a) (w 0x4c06580870766 0x9d4370401380a6 0xcfc06a80d70bae 0x72a009c0530026))) (q (q (w 0x47c05a83af0636 0x64c2e080890122 0x1fdc05181411176 0x13c27187f7027e) (w 0x21e02984610026 0x97420683b30041 0x177c37486e10dc6 0x34c06a800f0282)) (q (w 0x118402987f7010e 0xcfc027801309c6 0x3c095804e801f 0x4e0478846801f) (w 0x186427281110dd9 0xdbc0a0804501a2 0x20fc313809108de 0x3c02981f31072)))) (q (q (q (w 0x1eaa010c33f0136 0x35c11a4087811e 0x14c04d8087067e 0x8400786ed03aa) (w 0x80c0b34021809e 0x1e84399826d0292 0x8d4023804501a2 0x9dc27181f30c7e)) (q (w 0x3c010804f00a6 0x97a009c0530026 0x138c023803f008a 0x12ec18b82e88147) (w 0x133c0c581cb0a22 0xa4c23484a503ba 0x8342a481550522 0x21c112822b0a4e))) (q (q (w 0x4cc04780890122 0x4c45d863f0146 0x8402784e300a6 0xcac28840cb801e) (w 0x12940ee84cf0e9e 0x15240aa829108d2 0x6fc296822d041a 0x21c29382250456)) (q (w 0x23c044809101aa 0x22ec0ea80a30266 0x8427180cb0026 0x3e0278053001e) (w 0x4e08b80d10219 0x158c0a78191067d 0x2ac3ea40218876 0x8419f810703a6))))) (q (q (q (q (w 0x3e027800f0dda 0x862d2817503c9 0x7340e781750245 0x21e00282ea80a7) (w 0xbec18182ab0a19 0x7c00d83ac811f 0x4360f1868c8197 0x1aac34f80fb0d81)) (q (w 0x3fc082869681f7 0x44616c844e820b 0x1b2a089c4e70d75 0x45c38686af01fe) (w 0x1a6408786a681ff 0x21c207dc0fb020a 0x4e44414105866a 0x442087c0d1019e))) (q (q (w 0x2a08bc61f0c96 0x42c082411d855a 0xc0c17d8544820b 0xe041c581628217) (w 0x48e16b85a8823f 0x11646880450ec5 0x8ac32780af0271 0x233c10182248257)) (q (w 0x2084114413384fa 0x4ce2cb813302aa 0x165414388c10015 0x231c0bb8040827b) (w 0x165c2ca813d02aa 0x4ec00d81ce827b 0xea09fc1f1043e 0x2fc3d1403b8036)))) (q (q (q (w 0x1f9405a40bf8b2e 0xbc40c241418326 0x59446781750412 0x58427889090456) (w 0x71c11e8232828b 0x57c327822903f2 0x71a002c0050162 0x59e0c880d71206)) (q (w 0x128a0c5c3ff1005 0x7c4090418d921e 0x6ee27388da8243 0x2ca0dfc0d30339) (w 0x1e20e9c0030012 0x24349407981c6 0x16442cd88a081c7 0xccc43941d78b1e))) (q (q (w 0x88c09f822883f3 0x826276819302aa 0x3c407a880b04d5 0x3cc13540f18616) (w 0x183c303861b062a 0xc2c07883990c26 0x12a416c86c101e3 0x1dc2119c3dd053e)) (q (w 0x58c38c423583fa 0x834029425d86b6 0xf0441c81630516 0x166401081cc84bf) (w 0x17c38b4021885a 0x98627884e70e26 0x8438983210f1d 0x1bc05580230906))))))) (q (q (q (q (q (q (w 0x181c13080530472 0x1b0402e80f70ba2 0x1e5c37986ed0e12 0x1d4c11587530e22) (w 0x13040ae85908043 0x1c7432a843503fe 0x1edc3b784870e0e 0x4c40b1406f8e2a)) (q (w 0x4c624281850aaa 0x1bc38987c10906 0x1b8404f822b0046 0x1c6c06a8709076e) (w 0x19bc10587170256 0x78c4678239041a 0xa34029819103a2 0x1c440e78289039a))) (q (q (w 0x1bb42e187530d82 0x1bcc055869f045a 0x23bc385406f8f2e 0x19ac0f2860d00de) (w 0x121c3c48555039a 0x1bb40ac87170f6e 0x2ac34f809f045a 0x204091415d8d82)) (q (w 0x3340c1802b0052 0x19ac05c80b70966 0x18342d8864b0c36 0xc1c30b86130c1e) (w 0x40c04f836111de 0x25417985a88103 0x12bc0c180570056 0x3dc05c80b70966)))) (q (q (q (w 0x16ec2d8864b0cd6 0x40c30b86130c1a 0xa6448383268057 0x4421a802b072e) (w 0x1e3c35586e10e0e 0x19bc06280d301aa 0x1a3408180810e16 0x7340bf819103c6)) (q (w 0x11640ae84e7039e 0x83438d883f0e32 0x1c3c0a4814b0472 0x1c543a987050dbe) (w 0x170c04d8713045a 0x27c3cb86f30dda 0xae36080ab0d3e 0x1a3406281030f1d))) (q (q (w 0x71c0d381db04a6 0x1c6c11e82b70bde 0x139c3c487170f6e 0x1bcc388802b00a6) (w 0x1d4c37681590f2e 0x1a7c04f8713045a 0x17a015c6c10156 0x40c02e80f70f7a)) (q (w 0x76c129868d018a 0x1e240e38717034e 0x14c15b85ef09ce 0xedc38d8239047a) (w 0x1bcc388809f0056 0x1bb40ac86c10f2e 0x1c4c055869f0ea6 0x46403686588057))))) (q (q (q (q (w 0x15e1d486a1086e 0x7c402b809104a9 0xdc11c85ef056e 0x1e5c379815f026e) (w 0x15e3a986ed02aa 0xdc11c85ef045d 0x1e5c379815f026e 0x17e3a986ed02aa)) (q (w 0xacc0d582bf00f9 0x10bc21b89350252 0xeac1d486a10032 0x76c02f80cf0122) (w 0x8e415b85ef00ae 0xdc055815502c2 0x1d4c376815f026e 0x94200cc7970de6))) (q (q (w 0x1c3421783a90122 0x1c6c12081b30416 0x7c40aa83b10032 0x57c09b80370156) (w 0x1e5c37987530dda 0x17e3cb874a80af 0x55402f85ef04a9 0x57c09b803703e2)) (q (w 0x1e5c37987530dda 0x11e421b889480bf 0x1c541a684590e0e 0x18a40c787810e7e) (w 0x101c2ee844105a2 0xf140b1870d0e32 0x59400c855f077e 0x1c4c0a886c10e22)))) (q (q (q (w 0x1c2c062805702c2 0x33c07d86ab01aa 0x1e5c37980370156 0x4dc02f80910d42) (w 0x66376875302be 0x177421b82d90e0d 0x1142036c71b001e 0xd0c0478113024e)) (q (w 0x1c441e18815077a 0x1f2438b83a9085e 0xebc14c8755090e 0x54421789191012) (w 0x33c02b81610e26 0x24435080ab045a 0xadc11c871b00be 0x4dc01b81550032))) (q (q (w 0x1bcc3a986ed02be 0x50438a407d8f2e 0x118403e870d00da 0x8e4106820b02c6) (w 0x1aac07d8019056e 0x33c04880ab0e16 0x17c01b80c501aa 0x1e5c379813700ae)) (q (w 0x1bb40aa816102be 0x1d8c23040198ea6 0x4cc25f81ad02de 0xb6438a81930a8a) (w 0x15e2cb871105a2 0x143a02fc0c70bb9 0x4b438b809900a2 0x5d402a80651252)))))) (q (q (q (q (q (w 0x9142f9805302f6 0x8a409c824b03d6 0x64400c82010456 0x1e5c37987110266) (w 0x165421d87530dda 0x24a2028c1070b2e 0x17ac0e7871700aa 0x99c0ce80190232)) (q (w 0x1440a38187055a 0x1c4418580570872 0x1d4c37687970de6 0xf7408385970876) (w 0x50c0af828480a3 0x61c15682670232 0x7ac035805280db 0x22fc11582290272))) (q (q (w 0x230a03ec1910b2e 0x5540da82b7021e 0x1b4099807d02be 0x1bb43cb86f30e22) (w 0x62040c5970ea6 0x1bcc0c88139015e 0x1bb43a9815f0f2e 0x1c741dc82f4811f)) (q (w 0x1a7c38d87190d56 0x95c13182650026 0xe84056856d02c6 0x18641278255073a) (w 0x233c04781330406 0x1c440af8155056e 0x1d4c37687970de6 0xb4c47640138b2a)))) (q (q (q (w 0x65c0bb87170f82 0x1c6c34682b70772 0x1e8c09e8063040a 0x744370869f020e) (w 0x6c1ce83a5015a 0x1c4409981cf0392 0x4c10085970dda 0x23e3cb86f30ea6)) (q (w 0xee408a80510d55 0x19434f871b0d1a 0x14c103823d00aa 0x2c40f585f30452) (w 0x64409c812b0e2a 0x4c100808f0326 0x1bb43cb86f30e22 0x10dc38385970ea6))) (q (q (w 0xffc20288048027 0x2c43468057020a 0x7243708065034e 0x8040d280bf039e) (w 0x165c2ca87530d82 0x4c0c384370e0e 0x1463cb86f30dda 0x1a34047c0630511)) (q (w 0xab43558407020a 0x1e5c37980570032 0x165c3a986ed0d82 0x14400984370e0e) (w 0x87c0428142812b 0x1440af8095015e 0x1bb43cb86f30026 0x952009c5970ea6))))) (q (q (q (q (w 0x61c036808510de 0x58c0fa40518b2e 0x230c1da82110dba 0x1a7c0838309012e) (w 0x4dc12d82cb0112 0x87404e815f0e12 0x10e410f8051056e 0x1bcc386870b0026)) (q (w 0x1d4c37681550f2e 0x5a412e863880db 0x208a04ac7970de6 0x31404a83b10766) (w 0x9cc12a86ab01fe 0x1440368191050e 0x1c4404e821d043e 0x1c242ca87970de6))) (q (q (w 0x1c3438580130872 0x1b63a986ed02aa 0x116404bc6890a3d 0x1c541b080998c52) (w 0x8ec0f3871911aa 0x21438b87630d1a 0x6ec32c82890352 0x64403481e90266)) (q (w 0x1bb43cb86f30e22 0x4c38485970ea6 0x2be04086ab080e 0xadc04d87330231) (w 0xb441ad820d1072 0x17c31c80950e32 0x1a7c04f83b502d2 0x4dc0f882250156)))) (q (q (q (w 0x1aac07f80c7015e 0x554389806d0102 0x1e5c379815f02c2 0x165c3a986ed0d82) (w 0x1c2c00984390e12 0x1a409d405f8e1a 0x1f40f58053050a 0x165c1158229117e)) (q (w 0xe543cf830080db 0xd841da87170d1a 0x17bc34f81e103be 0x4fc3b081ed0e32) (w 0x86c48281f303d6 0x1bb436087970de6 0x4c38485970ea6 0x4c438d407d813a))) (q (q (w 0x8e410687c10906 0x8c0c980530056 0x2742cb82850036 0x1bcc376875300da) (w 0x20611687110f2e 0x9bc389811b0e2d 0xc643e0871b0d1a 0x8f40ba831d00ce)) (q (w 0x814006805302f6 0xed404086e10612 0x14411680ab0d3e 0x165c2ca807d0446) (w 0x1b438580130e12 0x1e5c37986ed0ea6 0x10e402f85db0e22 0x1e5c379870b0026)))))))) (q (q (q (w 0x4e38685970dda 0xfbc010825f0309 0x8143378309018a 0x1bc02981070d1a) (w 0x1d4c38882230156 0x10d438384330e1a 0x73c0c385c30026 0x1e5c37986ed0b2e)) (q (w 0x17449c4021813a 0x120c346850103fa 0x61414684b5020e 0x7ac2f987610046) (w 0x8410d890503e6 0x16543a986c10e22 0x10d438384330e1a 0x6440c385c30026))) (w 0x1e5c3798597039e 0x218dda 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,5050919223204984701856975389048967),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,74961887318280646809296993),(9,123160269373504),(10,1032515441575152628765896966170),(12,968365739173036096),(14,9482455216835272237191),(16,8265145739008382451776),(18,569519521387309359251695526038),(21,8486335531106452561984),(22,842270998262898835),(23,29319698144468883111936022),(24,41376724596111582761792540675497115783),(26,849337884592191289815297101709070925040564744739648051863038101700639),(27,968376736571383955),(28,7342632904284292964490),(29,8781474434036232544391),(30,8781478942034242125959),(32,1071953480082833547),(34,1094478076094898315),(36,4908892835657731628581331590660230),(38,1562793056464879630),(39,74962256289212361784475745),(41,589328374371474593181169139854),(43,4523440386503828520148109581967424),(44,1040432681274720431),(45,842274297670353043),(48,106394327491063442544721952),(55,71939166774231920939221056),(59,42540407646428534201753206248237793448),(60,547232367410423296172934414472),(61,1544798451580682290),(66,8781492450084345192587),(67,73148203422956718444896391),(71,8781492448434943303819),(73,309521584070549423609386082330),(75,1860049874599952434),(76,13023919288826876018738),(77,15705358563),(80,4908912643605202254936924618899590),(81,9482711950601267404939),(82,8966135536155247419546),(85,1515673),(90,1058470170803429546),(93,633901471628318969762189910232),(94,8781690634856765464745),(95,8228090126223656927371),(96,6899906541816393212043),(100,37783101309053563100954672),(101,999917878961627271),(102,12765628834200420605963),(108,119857237680263),(109,8523413698176957669511),(110,828762948495548566),(111,309519165923762284773637333018),(112,529900599740840194489595379726),(113,1071953480082743435),(115,76472970648196653763477643),(116,74962440810696296556298390),(120,4746623615408781503474842926055455),(125,10470228001),(127,15033663521),(128,6899780415183403876385),(131,10201341985),(132,1058470168991228043),(133,1058467422225785007),(134,1085464828719923216),(136,109412398870107956041179215),(139,104878927046553096636031055),(140,846779546028318867),(142,8412557569709195894923),(143,1094496219781619895),(144,6936818045461833425043),(146,1085464278964977830),(149,64986515114354248252702858),(151,828762948898177171),(153,564568062428483459448483168406),(154,1562812299193499698),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,5050884559372764348197385964716171),(159,589315982734222566295573029002),(161,95117554827398),(162,5030636814508507029508163267395734),(166,1099011909875818634),(167,1085463728873414795),(169,65),(171,788223404620783751),(172,47),(173,15101321294),(177,1099011913835569335),(178,136351858401432),(179,542274261241364605049249054859),(181,842274297670320275),(182,932341341543014539),(184,15385147569556775780426),(185,9335110967618539217053),(190,102816485187731),(192,131957033476281),(194,16242262243),(196,349852314959246866952738847154856589869190),(197,14020520860263969022012),(198,72544146395566073649102998),(202,9482711950603415052427),(204,76471457997163812285890624),(206,68915671624569631903293594),(207,130854300237993),(208,8781708622316568699019),(209,36574286205938771480215602),(215,1085468127255675049),(216,9150427335406491336856),(220,1121530462734844057),(221,1085463729074946190),(223,68916852234211894783967389),(225,8966135553199758000274),(233,117657945956491),(234,139104395968687),(235,76473487377727443290259635),(236,1040432681274704047),(244,932347939015483531),(246,8228076619823022727334),(247,13651108587333000773682),(251,1099011912359174291),(252,34155733468823776454246414),(254,1035945575864393792),(255,8191286724913870004366),(256,968376736504135827),(257,102816753819818),(258,103916131229862),(259,100616656593031),(260,71031291813405979881840778),(265,76471457974645814887399488),(266,37783396492987540009615416),(267,9482747978299311702166),(275,101167352037399),(280,2170443156859309796560849583915022),(281,32342566113845914941120576),(282,38219645824546333897602688105429860366),(283,68915671624570731414888598),(287,141303418191936),(289,6936818045462168944774),(291,8228076619823022727303),(292,8670811988390866796691),(300,8929246549407895470222),(301,116009685147786),(303,4929190097820775482731085324992647),(304,827016186017108280126732378126),(312,103367622207080622914215958),(313,68915671624569631903293579),(320,9298001285247925452954),(322,932341341542989959),(323,1103484724587069579),(324,8781492448434943303822),(325,16040878255),(326,8781474434036165386382),(327,8228072111824878878862),(333,6936818046012461826194),(336,1116941641694314521),(340,33800080203066184667471997697472494563501152198706),(343,1139513521673027723),(347,98967590600768),(348,279798327856874156190974746638),(350,9334903784443024310336),(352,1044962122311065775),(353,6899789433930282745920),(355,986391134678106251),(358,6899884019420209848474),(362,2654090883764841736485696058265257141871181862),(365,9482711935208104616075),(366,4908892835657731624059587538313355),(367,4908922547125553426963671872061578),(369,1117024664621293736),(375,20106906138682654987015912187284865038),(376,8670811988390934077609),(380,4827792908710909820252891741536394),(386,995390086119030925),(388,64684468167423723425685638),(390,56826413432934087280435375),(391,589324143168008435126708142231),(408,27808651514382943346966542),(418,591788232640696666499959701521),(419,76171182131344990706983051),(426,134702725243019),(433,896317493198766215),(435,1094498968963571890),(480,1094477526137757831),(531,1153060608667230421),(551,13356005721448725102666),(560,16242229475),(562,136355885326525),(583,140753663410351),(590,1062978716488294539),(595,1117024664621220008),(602,1071984816164249742),(614,589330189051624733917454647434),(639,255044967790932805512935505942),(669,134706416558269),(674,1062978718233223343),(677,999917328870269063),(689,15033565217),(724,2028448957264014187361744988487686),(727,3547409),(733,3547423),(735,27808651518889292021841934),(736,71032730812578761746538634),(737,1058448728514674830),(753,1139531114798727325),(757,8892118868581959295122),(759,6899893027719043416128),(761,1026919683100868776),(767,77380034150464827499085888),(768,3023183),(771,3481935),(781,3416411),(784,3514715),(795,13208413754460270772294),(803,3416427),(805,3481963),(812,1071960626908471438),(816,3039591),(817,3449203),(822,824256600088977543),(823,102816753819802),(824,3449191),(827,104576695564619044209549341),(836,3383667),(850,3579060207452397232153),(880,80273610948672),(883,71939498968770178855420046),(886,174),(915,1040432130981970062),(934,8781650092566124912779),(937,182),(943,1094477526137757846),(944,828762948495417479),(945,1094478076094898346),(946,12987016787981636935697),(947,309519165923762284772831928334),(948,9298276039463032791218),(949,9482666894264565645481),(953,76473561178222231981219978),(954,995363693812990016),(956,851266649557827642),(958,633900564749477784462659281063),(961,34759975017706604842237978),(964,131396874534958),(965,27808651554922487624187926),(966,3449175),(968,3088727),(969,1697905443869343766),(971,59),(972,2810191),(977,8228094636420488282251),(978,309521584070549423607439925273),(983,140752589545647),(984,3383631),(987,299615645461891783585207615510),(989,34760011924706101771681818),(990,2744607),(991,31435871735624143372337174),(992,1044962120432017583),(993,279805582297415733729370046486),(994,963853893275631759),(996,1157548806339616832),(997,1089921143441875008),(998,13208413754460270542886),(1001,842274297670189203),(1002,842274297670213779),(1006,3383659),(1007,3088747),(1008,70730351788228314701971594),(1012,3416435),(1013,71939609680763667063554182),(1017,8191291231260732743815),(1018,14020088512500852293692),(1019,1071985919098314891),(1020,1071985919098216587),(1021,1035945567341568064),(1023,8191345281055680061587),(1025,14020088508102268911676),(1030,13577366650333239574576),(1031,9445777919612445196352),(1032,77379812717432715254587456),(1033,833262149740863630),(1037,6789226069126523469958),(1039,13872496542762007986201),(1041,9445831962807973642304),(1045,1094477526070509718),(1046,1094477526070542490),(1052,1094498968359362743),(1053,111230473072524620821168176),(1055,1099011914909311159),(1062,136905372844254),(1063,999917878962176135),(1074,13355924648408021327914),(1082,8191340772507713495179),(1086,101167352135815),(1096,12765709898993713274909),(1097,3039579),(1099,17780026939692893590912096205661159430),(1106,8781492448434943377550),(1113,1094477526137757862),(1116,12618090908207934595091),(1117,140753260757167),(1119,842273746773524627),(1121,842273747780214938),(1127,8412557571359201657000),(1129,1135041812513841332),(1150,103366643761299),(1152,1135011021960126620),(1154,98416425255046),(1156,1040432681274695830),(1178,8781496958631842013354),(1180,29319698108434585984573454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1091955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x84115828f119d 0x1bcc38881cf030e 0x165c3a986ed0f2e 0x36c03282348043) (w 0x6440db8139030a 0x1c1c3cb86f30326 0x16ec07b405180aa 0x184062863500bf)) (q (w 0x69c0ed81dd04a6 0xed402881330392 0x2ac34f8107013e 0x1c444158229117e) (w 0x1bb436087970de6 0x10d438685970ea6 0x15400984330e12 0x9a414040518042))) (q (q (w 0x6fc47e813f0112 0x51c0c380bf0286 0x1e5c37987110296 0x1862cb87530dda) (w 0x1fea016c1f10059 0x1c6a033c2990f82 0xbc1d883b3027a 0x17cc19a817700ce)) (q (w 0x88c102868d0ac6 0x1b8405587a300c6 0x1c440e4802d0166 0x1d4c37687970de6) (w 0x10cc384870d0b2e 0x18404e84350e0e 0x4c02880210036 0x1f619585fe80db)))) (q (q (q (w 0x5ec033802f03f2 0x41c33783b5001a 0x7b405380890d3e 0x1b40c881b70272) (w 0x14404e801b00c2 0x1bcc388802100aa 0x16543a986ed0f2e 0x10cc384870d0b2e)) (q (w 0x3600984350e0e 0x16543e1807d09fd 0x23c37040218b2e 0x1f5411b802f8d1a) (w 0x3d434f89390156 0x1bcc388809d013e 0x1c342cb86c10f2e 0x5540af87070e12))) (q (q (w 0x1bb4006816103fa 0x4c21a84330ea6 0xcd4086802080a3 0x1f0c27f84850e2e) (w 0x1c2438680510f7e 0x7f438981510e0e 0x1d4c376800d02c2 0x8600984350866)) (q (w 0x14ec02188d307f5 0x90c45282af03e6 0x64406b828704aa 0x1f542b686e106aa) (w 0xecc34f871b0156 0x1e5c37983b1076a 0x1c2438685970b2a 0x5540af80130866))))) (q (q (q (q (w 0x1463a986ed001a 0x230c030c5ef037d 0x14401080ff0202 0x4c006815f02aa) (w 0x1e5c37987110e1a 0x3ea006c7530dda 0x4e33788c30faa 0x33c044823701f5)) (q (w 0x64409c85ef0026 0x1e5c3798711030e 0x1c62009c7530dda 0x183c3dd8021802a) (w 0x1aac38e83970812 0x95c131826503fa 0x7ac101824f00b2 0x1d4c37687970de6))) (q (q (w 0x1c2c21787090862 0x3b4075800d085a 0x1f5401740518d82 0x1aac07d80fd0156) (w 0x1bb436087970de6 0x672017c5970ea6 0xadc01782730586 0x1bcc388801300a2)) (q (w 0x1a7a017c7530f2e 0x194055868d0206 0x1b0401d81cf0452 0x1bb43a9815f0b2e) (w 0xb8c03c845480a3 0x1a343e081e30302 0x8c00b81030056 0x1a7c07d830f0036)))) (q (q (q (w 0x19b411582510472 0x17bc467820510fa 0xbc0af8051030e 0x1b043cb86f30e22) (w 0x165c2ca87530dda 0x3e4006842f0e12 0x1a34032828c802f 0x165c103869f0206)) (q (w 0xe5c3cc8314805f 0x5ec16c806700a3 0x1bcc17881ed0e2a 0x10bc384815b0f2e) (w 0x3bc006842d0e16 0x5c0aa86c101da 0xc4a036c7530dda 0xcdc03cc6130c0e))) (q (q (w 0x19c38b868d072e 0x1b40bb81e103be 0x56c3a986ed002e 0x3bc006842f0e12) (w 0xe6200bc6c101da 0x2044033836100f6 0x1c740f381770e32 0x66411181ed1166)) (q (w 0x3f434f86ab0156 0x16543cb86f30206 0x1c2c217870902b6 0xec4076800d085a) (w 0x1d4c0178155002e 0x1a7a017c6c10dda 0x2ac11e806d8542 0xbc34681df03da)))))) (q (q (q (q (q (w 0x1c243a986ed02aa 0xbe00b800d085e 0xadc2f782671269 0x3ec1db871b0472) (w 0x1e5c37980ab0d3e 0x1c242cb87530dda 0xbc00b800d085e 0x18c02d86e080f7)) (q (w 0x1ec12380130396 0x1d4c37687970de6 0x10aa03dc02f0b2e 0x115438c810b023e) (w 0x1c6c03a87150126 0x6e4061871d01be 0x83c13280b30d56 0xb412b82630422))) (q (q (w 0x21f4112830d0026 0x10bc384815b0b2a 0x3e4006842d0e16 0x5c1d886c101d6) (w 0x1bcc3888753119e 0xbc0ed82b70f2e 0x1bb403d81e30e2e 0x2ac11c806c80eb)) (q (w 0x1ec0ed82b700ea 0x10bc38487530dda 0x5e0178017001a 0x1d84370801304e5) (w 0x1a7c35580ab0faa 0x5c346810301fa 0x1e5c3798711005e 0x4e3a986ed0d82)))) (q (q (q (w 0xd84301861b07cd 0x7f402b8719062a 0x2140b0821f03e6 0x1bb43cb86f3017e) (w 0x10c40ad85970ea6 0x10b4385842f0e12 0x24c0104017801a 0x1c6c38e85cd0812)) (q (w 0x6e412b826501ee 0x8dc143829b013a 0x31c00b88cf056e 0x1b840c882730d56) (w 0x1bcc38887d50ec2 0x1d4c37686c10f2e 0x10b4385842f0e12 0xcc2009c013001a))) (q (q (w 0x31c204871505b2 0xb4355871d0326 0xc24059826304ca 0x164112887d03fa) (w 0x1b043cb86f303d6 0x56c21787530dda 0x34216870b0862 0x5c06386aa805f)) (q (w 0x1e5c3798711023a 0x34216870b0d82 0xf43704017856e 0xbc2f7805b002e) (w 0x1bb43cb86f30026 0x18f2009c5970ea6 0x10243e680930042 0x6e438e87170e36))))) (q (q (q (q (w 0x9940c8814f0d56 0x2cc12b82630422 0x1e5c379829b026e 0x894216870b0e12) (w 0x1c4c111815110fa 0x1bb43a9805903fa 0x5e0068431085e 0x26c11980a50f95)) (q (w 0xb404481930e2a 0x1641128713002e 0x1a3414488cf056e 0x4c02a805d01e6) (w 0x1b043cb86f30e22 0x56c2cb87530dda 0x10b4385842f0e12 0x7f43c14013801a))) (q (q (w 0x2240fb81450e32 0x1bb43cb86f30e22 0x10b438584310ea6 0x1c2438d83b7018a) (w 0x5e34f800d085e 0x115c2aa87df10c9 0xac3e08483090a 0x57c115801b0046)) (q (w 0xedc16c80170dc2 0x64c0c8871b0e2a 0x8e4106866f02fe 0x1bcc0f582030416) (w 0x165c3a986ed0f2e 0x1c2c217870902b6 0x1a7c116800d085a 0xec05940178156)))) (q (q (q (w 0x2fc10c80848043 0x1341f3402f8b2e 0x94c1b08337018a 0x15438c868d0e2e) (w 0x20ac0ed81dd034e 0x1b840af81c900a6 0x165c388802100ae 0x1c2c217870902b6)) (q (w 0x17bc055800d085a 0x4c00b82b7005e 0x1e5c37986ed0ea6 0x7f420483308043) (w 0x58402a86ab0e3a 0x99c1348057018a 0xb412a822b0cb2 0x17bc01081f10232))) (q (q (w 0x1bcc0098017056e 0x165c3a986ed0f2e 0x1c2c218815b085e 0x142009c00d085a) (w 0x27c38a83b705b2 0x64c033871b00aa 0x5ec11e80530d3e 0x1bcc38880ab033e)) (q (w 0x56c2cb86c10f2e 0x10b4385842f0e12 0x4c0aa8149001a 0xe6200bc7530dda) (w 0xd8419b805d00f2 0x1c6403387170d1a 0x5dc0f081df013a 0x5c0f682291166))))))) (q (q (q (q (q (q (w 0x1c24385801302aa 0x34217842d02b6 0x1bb436087970de6 0xcdc346400d8ea6) (w 0xbc40d781df0e2e 0xc4c16c87150326 0x1bb43cb86f3062a 0x89c1cc40138ea6)) (q (w 0xd8400986050f1a 0x1bb40aa88b30e32 0x4e3cb86f30ea6 0x1fec033817703b1) (w 0x1c5416c80f0802f 0x5c00980550b86 0x1c241b083dd0d82 0x1bb40aa88b30e32))) (q (q (w 0x4e3cb86f30ea6 0x882010c2f903fd 0x5b437081f1005a 0x1d4c3768155050a) (w 0x1b82017c7970de6 0x6443a9806b02d6 0xf63cb86f30dda 0xad2026c6610c6d)) (q (w 0x133401082c106c6 0x64c0c2803d096a 0x1c1c3c4802f0322 0x340ac83dd0026) (w 0x1d4c37681551166 0x1d4a009c7970de6 0xe2010c6ed01ba 0x843a986ed02aa)))) (q (q (q (w 0x1bb43cb86f30322 0x1c742cd871a8043 0x194427e880d090e 0x1c5c16884b30fba) (w 0x7440f086e70656 0x4ec00e806b0fe6 0x8a42cc808b0496 0x5fc00687110446)) (q (w 0x1c6422c84f30322 0x1d4c37681551166 0x120c38987970de6 0x4c38584f30042) (w 0x55445981850e2a 0x1bb43cb86f30ea6 0x7c412582de803b 0x35404687e08043))) (q (q (w 0x7401082228073 0x554459800d0322 0x1e5c37987530dda 0x203a00ec0130e16) (w 0x5dc07083b1076e 0x71c34f805d066e 0x6c054868d0b26 0x55436081570076)) (q (w 0x5c0d787170e12 0x1bb43a9802f0e0e 0x18dc407403d813a 0x181407086710762) (w 0x116402e8261066e 0x5dc0ef87130d1a 0x73c0e387270b26 0xf437080d705ba))))) (q (q (q (q (w 0x34360809d005a 0x1c240aa88b30e32 0x1e5c37980130e16 0x5c0d787170e2a) (w 0x1d4c00e802f0e0e 0x1bb40aa82290dda 0xb9c10440178ea6 0x194427d84c10a8a)) (q (w 0x1a3419b83130f62 0x77c38b870700ce 0xbc02a81d102ee 0x64c2e182f1035e) (w 0x1bcc009870b002e 0x1d4c37681550f2e 0x13ec30083128027 0x1f0426083370532))) (q (q (w 0x5dc23085450d1a 0x154021806303a2 0x13b42e182f10ff2 0x1c5c0b6870702aa) (w 0x1e5c3798191035e 0x16a200bc7530dda 0xbdc014808306f6 0x1cc28f851b09f6)) (q (w 0x1fa432880f700e2 0x180c3d885bb0b5e 0x1c7200ec1030c16 0xffc2bf82570192) (w 0x1c2c1fc85990486 0xae400e831105b2 0x1c4c19b810308b2 0x15401f80430d1a)))) (q (q (q (w 0x73c0e881df017a 0x1c1436f870f0392 0xcc0aa800d0d82 0x6bc38b816d0e0e) (w 0x1bb43cb86f30322 0x39418240298ea6 0x35c1fc82430096 0xc4416882d90e16)) (q (w 0xcdc08182b9003a 0x6f40ef868d00ba 0x1c1436f870f03a2 0xcc0a3800d0d82) (w 0x6bc38b816d0e0e 0x1d4c3cb86f30322 0x1bb4278871308b2 0x19ec3fa8774803b))) (q (q (w 0x15b4344871b001e 0x14ec1ad839b0a3e 0x1c2c1fc887507fe 0x1c4c22c8593001a) (w 0x90c12b804309e2 0x64400e81c7007e 0x5c38a81850052 0xdc37080ad0d3e)) (q (w 0x1c6411181e7013a 0x2c43cb86f31166 0x4c37681550452 0x5c43bc402f8ea6) (w 0x8c418886ab0c06 0xcdc081802f05b2 0xfc03182430d1a 0x116400e81c700aa)))))) (q (q (q (q (q (w 0x61401484f10e26 0x1c1c38b80170e2a 0x1a7c0c8816d035e 0x27405880ad0dc2) (w 0xdc111822903ce 0x55445987190026 0x1bb436087970de6 0x37c38b40138ea6)) (q (w 0x240412b80c7024a 0x90c10f871d0d56 0x1c4412a80e7033a 0x64400187530d82) (w 0x5e37687970de6 0x53c07b805d0d19 0x37c31187170b76 0x1bcc0c886c10cee))) (q (q (w 0xaf200ec6ed0f2e 0x7438e802984ca 0x763cb86f304ae 0x1a3402e83370461) (w 0x71c2f581db0e2e 0x74127821f119e 0xfc06886ab01f6 0x1b043888017018a)) (q (w 0x1bcc0c880090ea6 0x7604e86ed0f2e 0xd429d839b1045 0x10c03183f910ea) (w 0x4940e385930e2e 0x240412b81d90082 0x39c121821f0e3a 0x1c2c06b81bf04aa)))) (q (q (q (w 0x1b0438880ad003a 0xc2c009800d0ea6 0x1e5c37981910006 0x24040b3402f8dda) (w 0x6fc12a80e705ba 0x2400180d70092 0x1c9c38940338322 0xd8400b8233007e)) (q (w 0xbc38480330e16 0x4c00687530e22 0x1bb43cb86f30322 0x17c31140178e32) (w 0xbe063867701fa 0xada019c7670e2d 0x1bcc06080d1059a 0x17401740358f2e))) (q (q (w 0x44438b814f0d1a 0xbe33b861f0c96 0x1e5c3798029049d 0xbc163870a8053) (w 0xd435580290e3a 0x1d4c360801703ce 0x1e5c37981910026 0x1c2a00bc09d0dda)) (q (w 0x1a340ee871d0066 0x18c46780e710ea 0xe8c02a803f0086 0x1fac393822303a2) (w 0x13c40b081d90906 0x61400b84590e26 0x343a987110952 0x644001830b0026))))) (q (q (q (q (w 0x1c6437687970de6 0x7240d081ce802f 0x13b40c8821f119e 0xfc12c87f6805f) (w 0x1c54276802f04aa 0x4c3a98711002e 0x1bb43cb86f30322 0xbe08b8676802f)) (q (w 0xd6c1b080250e11 0x147c44983e68067 0x1c5422c82d90066 0x35c023870b016a) (w 0x1c4c185800d018a 0x8940f3890908c2 0x1bcc0c88719002e 0xf63a986ed0f2e))) (q (q (w 0x1b0401981350ced 0x1c4c22c830b001a 0xce3a986ed1212 0x1c5c028c84d0e35) (w 0x8a440187f5038a 0x3402583f907fe 0x1c540d582570e3a 0x240446781ad093a)) (q (w 0x1c6411280030486 0x1d4c0738191033a 0x1e5c37980130e22 0x6ec38b404b8dda) (w 0x12c1688043089e 0x1994344864b0cf6 0x127438a84590e3a 0x90c48088cf035a)))) (q (q (q (w 0x6440ce82250006 0x1bcc009871101ce 0x1bb448487130f2e 0x1df2025c7190ea6) (w 0x19640dd81c70b26 0x14bc012871b05ba 0x147c28d835b0a5a 0x1164019870b0096)) (q (w 0x24040d6849d0e2a 0x674121871d0d56 0xc2c006803d01ce 0x242438980090006) (w 0x5c11288cf03ce 0x1d4c37681910e32 0x1e5c37980130e22 0x26c05681c2802f))) (q (q (w 0x1c2c00484a9003a 0x1d4c0f9825501ae 0x1e5c37986ed0322 0x1f24199870c804b) (w 0x74438b847509f6 0x38c05184570982 0x13b445d80b50a8a 0x18f432980250e2a)) (q (w 0x1c4c3858409002a 0x35c02386ab0e3a 0xa40a88161018a 0x95412b8225006a) (w 0x5c02281f31166 0x1bb43cb86f30322 0x56009800d0ea6 0x22441c82490135)))))))) (q (q (q (q (q (q (q (w 0x22cc370816104b6 0xd8411940178782 0x17043848715004b 0x1b843898461006e) (w 0x1e5c379815f02c2 0x5418587530dda 0x1b82019c71907ba 0x1e5c37980370162)) (q (w 0x1c4c2788482806f 0x170c38a8185004a 0x1e5c379801b0046 0x1c2440d87190dda) (w 0x1bcc00b8033006e 0x543a986ed0f2e 0xf41128752807b 0x960128708808b))) (q (q (w 0x1140f980330451 0x1d4c3cb86f3007a 0xf611487528067 0xf40af87d30dc1) (w 0x1bb43cb86f3002a 0x92401c403d8ea6 0x1ef407b403981aa 0x31402e8261008b)) (q (w 0x69c0ed82530d1a 0xec0df81c701f6 0x1b0438888cf0042 0x170c0548709013a) (w 0xe4370815f0036 0x1bb43a9800d0616 0x57c11187970de6 0x5c01b80390dc2)))) (q (q (q (w 0x54019870b007a 0x1bb43cb86f30616 0x56009800d0ea6 0xa140c388cf0445) (w 0x1c1c009871102be 0x1bcc3768753002a 0x6d409740338f2e 0x1bcc37685ef0ea6)) (q (w 0x1da01ec0130f2e 0x1442a6800f047e 0x543c48013001a 0x1e5c379818702b2) (w 0x12e3a986ed03b2 0x1243ff82570315 0x147c15180008093 0x1c2c1b080cd0732))) (q (q (w 0x198c310867b0092 0x192432687dd0f1a 0x12c38b84c3095e 0xf40ec871308b2) (w 0x1b7c0bf85ef03f6 0x1b0413d87530e0a 0x1c543848719001a 0x84c38e86e100fe)) (q (w 0x1bb400987970de6 0x2414044808d005a 0x5c04e80330dc2 0xdc3cb86f30dda) (w 0xec37040018ea6 0x1bcc0008193005a 0x1e243a986ed0f2e 0x1662000c159002a))))) (q (q (q (q (w 0x32200bc347032a 0x1c2c19587170812 0x35c3a6825705b6 0x3412a824f0b32) (w 0x7440c881590f12 0x1bcc38386ed03d2 0x1aac00b87150f2e 0x87c01480350e3a)) (q (w 0x40c88069039e 0x1d4c37687970de6 0x1e243838013001a 0x1662000c159002a) (w 0x56400a8789001a 0x167c027870c802f 0x116416a871d0b36 0x1c5c25b80470e2a))) (q (q (w 0x233c0dd81a9114a 0x1d7c112871908c2 0x7440e78151002e 0xc0c881e900d2) (w 0x343cb86f30e22 0x543c487070026 0x4484871302b2 0x4da009c7530dda)) (q (w 0x8a4112815f03e2 0x1e5c37980010026 0x1c2a000c7530dda 0x354355871d0f4a) (w 0x1664337817d0b3e 0x3436087970de6 0x8e438d80ab0d3e 0x1c6438680010ea6)))) (q (q (q (w 0x83438d883f001e 0x7042f7809b0472 0x343cb86f30326 0x5840aa815f0002) (w 0x6c2009c7530dda 0x2ac3cb86f30a9a 0x99c09040158002 0x168c3d781fc802f)) (q (w 0xed43c6870d0732 0x1bb4448878b0c3a 0x2ac34f8709013e 0xce20486c10002) (w 0x58c14585590b31 0xcc1b087190a56 0x31406a80910e16 0xadc00b86ab04aa))) (q (q (w 0x1c7400a871b0472 0x4dc38480130052 0x57c0b081550032 0x1bb43cb86f30456) (w 0x4e000800d0ea6 0x1c9c2dd805501ed 0x8f401986230bde 0x31c1b0871b1122)) (q (w 0x1c640f586ed0f4a 0x1e5c379875303e6 0x1b0434f809f071e 0x405580fb0d56) (w 0x85c00f87c0802b 0x13c40a2859900a6 0x1c3419b86a4802f 0x1b042d085a30e2e)))))) (q (q (q (q (q (w 0x6600080ab0d3e 0x12b425788b9112d 0x116426186470f1a 0x1c5438b86030c0a) (w 0x166445d848f04c2 0x8f4003819b0032 0x1b043cb87050e22 0x343a986ed02b2)) (q (w 0x207a008c0110002 0x14bc1cb80198f22 0x8b4008871b076e 0x7cc38c81eb0023) (w 0x27c3cb86f30ea6 0x1b0400080ab0d3e 0x1edc0ea8716803f 0x8b400686ed076e))) (q (q (w 0x2ac360869f013e 0x31402240338002 0x1664134825304c2 0x8f42cd80070bde) (w 0x7c38e80330e36 0x19438381fd0d1a 0x1c4c015805500d6 0x343768711002e)) (q (w 0x4ec10c81eb03e6 0x1bcc3a9801303e2 0x1a7c04f838f0f2e 0x405580fb0d82) (w 0x8cc2e08714803f 0x1e5c37983dd06c2 0x27c00840338e0e 0x1b0400080ab0d3e)))) (q (q (q (w 0x5cc01085e28023 0xcc38580110e3a 0x19438381fd0d1a 0x1184015805500d6) (w 0x7ac00686ed0e26 0x7c409d80010432 0x1bcc3a981f30e32 0x5c00f838f0f2e)) (q (w 0x7ac10c81f10276 0x4055801303e6 0x1bcc3768753001a 0x1c72008c7110f2e) (w 0x121c297871703aa 0x3437685550aa6 0x18200fc001045a 0x25c33540218e22))) (q (q (w 0x1c6c38a801f08b2 0x840ba823d05e2 0x21c2a583b106b6 0x1c4c38c81e70196) (w 0x8640f8813b002e 0x2ac00981f303d6 0x1bb43a9800d0002 0x1c2438887970de6)) (q (w 0xa6402640378022 0xd6c013871b0a3e 0x843f08179047a 0x1c5c27981e701a6) (w 0x1c5422c805309ce 0x5c38980370b86 0x7ac10c81f10276 0x1bb400680010156))))) (q (q (q (q (w 0x4c0f987190e22 0x9e3cb86f30ea6 0x9143b9852f0e39 0x90424388130346) (w 0x79c116871b01d2 0x139c38b80110e12 0x170c38a845900a6 0x7c409d80170e26)) (q (w 0x405581eb0432 0x1c6438886ed001a 0x1bcc3a9801303e6 0x109c0eb403d8f2e) (w 0xd6c38e83ff109e 0xa641a287670b7e 0xc4062805d066e 0x6a40ed819d0d1a))) (q (q (w 0x1c2f781d1034e 0xb6401e823d000a 0x1c5438b80270e16 0x170c2c984e70f12) (w 0x1b04388803700a6 0x7cc00686ed02b2 0x4ec000821903d6 0x1bcc3a9801303e2)) (q (w 0x9e00887090f2e 0x1fa432882a91075 0xa6418986030f62 0xc406c805d066e) (w 0x69c0ed82530d1a 0x1c5c00385ef03a2 0x1e2438a823d000a 0x170c01e859309ce)))) (q (q (q (w 0x79c0ac86c100a6 0x4ec00b87130e32 0x7cc0f5821903e2 0x3400080ab0026) (w 0x1e5c37986ed0ea6 0x9c00887090e22 0x1c5c04c8764800b 0x22ec247870d0e2a)) (q (w 0x343768565078a 0xec400080ab0d3e 0x1a240f78714800f 0x7c0ba866b05e2) (w 0xd6c003871b0482 0x1942a583b10d1a 0x4438480050196 0x4ec38c80170e26))) (q (q (w 0x7cc0f581f10432 0x1bcc388801303ce 0x343a986ed0f2e 0x9b2002c0010156) (w 0x19bc1218413082a 0x284012401187f2 0x3c38680110e16 0x1bcc38881450e26)) (q (w 0xc00687530f2e 0x1c1c021803f0012 0x1c6c00286ed00d2 0x1c6400080ab02ca) (w 0x1c542308108801f 0x2ac388800f028a 0x1d4c00086ed000a 0x2ea007c7970de6))))))) (q (q (q (q (q (w 0xfe40c6835b000e 0xbc38582dd07fa 0x1c5c38a871308b2 0x49424e859309e2) (w 0x24040d686ab0082 0x90c0ce81e70432 0xc00686c104aa 0x1a438380430012)) (q (w 0xadc38c80630d1a 0x8f4073871d0472 0x1bb40c8882d001e 0xfc38887530002) (w 0x1e3cb86f3000a 0x116401782d50e0d 0x1d8c1268719008e 0x1b040dd86590e2e))) (q (q (w 0x5443938713001a 0xd435581cb03a2 0x73c10c80290e3a 0x400388130ea6) (w 0x1e5c37980050322 0x80c005400f8dda 0x204c388870b001e 0x140c88001000e)) (q (w 0xb1c37687970de6 0x43a981cf0432 0x1e5c37980050322 0x71a005c0070dda) (w 0x95412182191202 0x1c4406b802101ce 0x1c40980030ea6 0x1bb400281910406)))) (q (q (q (w 0x3e3cb86f30002 0x28438e80150e11 0x20b40738255033a 0x24001800d0e22) (w 0x1c40987530e4e 0x1bcc00281910002 0x1c2c37684f30f2e 0xac3844011801e)) (q (w 0x340f982190142 0x1c9c00480030002 0x140c88753000e 0x1bb427987970de6) (w 0x95c06f4003801e 0xc014824f0e3a 0x4406280d10d56 0x1e2438b800f0e16))) (q (q (w 0x204c0ac800b09ce 0x140c88001000e 0xe37687970de6 0x80c10c8085056d) (w 0xc38a84ed0b86 0x140c880071026 0x1d4c37687970de6 0x69c15b40038002)) (q (w 0x80c127819f0392 0x1bb43cb86f30326 0x1d4c001821b043a 0xfc37040058002) (w 0x1e5c379802d04aa 0x43a980030436 0x1bb401d81cf000f 0x43a98003043a))))) (q (q (q (q (w 0x433785ee8013 0x22437687970de6 0x14bc00c400b8006 0xa643c9400f84e2) (w 0x26c296876b103e 0x3c38c8769029a 0x1404e822d0ae6 0x1664055869f076e)) (q (w 0x1c24005823d0e36 0x64410d821d0256 0x1bb43cb86f30012 0x43a98003001a) (w 0x3ec1778718801f 0x1c743bc81890d56 0x27434f86c1001e 0xc24006859900aa))) (q (q (w 0x1b84005823d0e36 0x87409580ab0e12 0x6443a980010436 0x1bb43cb86f30012) (w 0x1c62007c0030036 0x15fc0a6871d042a 0x1c2c3ff83ff08ca 0x16641848257001e)) (q (w 0x2c11e871b076e 0x3400d86e1011a 0x1c24055869f045a 0xc10d821d0256) (w 0x240c887530002 0x3e37687970de6 0xa4412f806f06dd 0x1424253818503ca)))) (q (q (q (w 0x8c2cc84810906 0x5d411c800b0dc2 0x3c0e680530056 0x61c0c8812b0e12) (w 0x1bcc38880050012 0x87400686ed0f2e 0x43a980030436 0xe3c3e2802a800b)) (q (w 0x1d4c001821d0156 0x1bb400284f10002 0x7400388128013 0xd9c370870b0322) (w 0x23400487090162 0x2ac3cb86f31072 0x43a980030436 0x1c540ac87890516))) (q (q (w 0x2e376800509da 0x35c409801d0e15 0x1b840c88255000e 0x1e5c37982010162) (w 0xc10d821d0156 0x5643c480010ea6 0x1bb400284ed0e2a 0x2401c870a800f)) (q (w 0x1c38481d30066 0xa2c389800b0e32 0xc00284f309e2 0x1d4c00680010156) (w 0x54c3cb86f30dda 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h31 h55 h59 h61 h79 h95 h96 h97 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091955 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1303 18),Z2330,Z3680⟩,⟨(R u1 Z414 1),(R u31 Z1609 31),(R Z2645 u123 123),Z3876⟩,⟨Z781,(R u98 Z1943 98),Z2897,Z4063⟩,⟨Z1027,(R u98 Z2148 98),Z3220,Z1027⟩⟩,⟨⟨(R u65 Z128 65),(R Z1388 u95 95),Z2369,Z3739⟩,⟨Z525,Z1765,Z2695,Z3929⟩,⟨Z814,Z2006,Z2948,Z4110⟩,⟨(R u82 Z1103 82),Z2209,(R u127 Z3295 127),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1446 u96 96),(R (R Z2458 u47 47) u64 64),Z3789⟩,⟨Z616,(R u98 Z1827 98),Z2753,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u82 Z901 82),Z2040,Z3003,(R u82 Z901 82)⟩,⟨Z1168,Z2253,Z3392,Z1168⟩⟩,⟨⟨Z320,Z1520,(R Z2538 u97 97),Z3835⟩,⟨Z704,Z1874,Z2805,(R Z3988 u96 96)⟩,⟨Z961,Z2076,Z3114,Z961⟩,⟨Z1215,(R (R Z2297 u47 47) u61 61),Z3524,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),Z2339,Z3686⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),Z2653,Z3881⟩,⟨Z785,Z1955,Z2903,(R Z4068 u96 96)⟩,⟨Z1052,(R u98 Z2157 98),(R Z3224 u125 125),Z1052⟩⟩,⟨⟨Z146,(R (R Z1392 u95 95) u123 123),Z2377,Z3758⟩,⟨Z546,Z1781,Z2700,Z3942⟩,⟨(R (R Z826 u79 79) u96 96),Z2010,(R Z2963 u125 125),Z4124⟩,⟨(R u82 Z1115 82),(R Z2219 u123 123),Z3317,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,Z2462,Z3805⟩,⟨Z625,(R u98 Z1837 98),Z2767,(R Z3971 u79 79)⟩,⟨(R u82 Z907 82),Z2051,Z3016,(R u82 Z907 82)⟩,⟨(R Z1177 u95 95),Z2257,Z3439,(R Z1177 u95 95)⟩⟩,⟨⟨Z342,Z1535,(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z721,(R Z1900 u97 97),(R u127 Z2843 127),Z4016⟩,⟨Z970,Z2103,(R Z3118 u123 123),Z970⟩,⟨Z1256,Z2306,Z3613,Z1256⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1332 82),Z2357,Z3719⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),Z2664,Z3909⟩,⟨Z790,(R (R Z1982 u47 47) u55 55),Z2908,(R Z4072 u96 96)⟩,⟨Z1063,Z2172,(R Z3228 u125 125),Z1063⟩⟩,⟨⟨(R Z193 u66 66),Z1407,(R u127 Z2416 127),Z3762⟩,⟨Z558,(R Z1794 u97 97),(R (R Z2724 u55 55) u61 61),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),Z2018,Z2968,Z4139⟩,⟨Z1126,Z2223,Z3327,Z1126⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1496 u95 95) u125 125),Z2485,Z3826⟩,⟨Z652,Z1852,Z2787,(R Z3975 u79 79)⟩,⟨Z917,Z2057,(R (R Z3093 u59 59) u64 64),Z917⟩,⟨Z1182,Z2265,Z3464,Z1182⟩⟩,⟨⟨Z377,(R u63 (R u31 Z1560 31) 63),Z2594,Z3861⟩,⟨(R u31 Z736 31),(R u34 Z1910 34),(R u127 Z2850 127),(R Z4035 u96 96)⟩,⟨(R u82 Z999 82),(R Z2114 u97 97),(R Z3122 u123 123),(R u82 Z999 82)⟩,⟨Z1273,Z2317,Z3619,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1369,Z2363,Z3733⟩,⟨(R Z509 u66 66),Z1746,Z2682,(R Z3919 u79 79)⟩,⟨Z794,Z1993,(R (R Z2933 u59 59) u61 61),(R Z4076 u96 96)⟩,⟨Z1072,(R (R Z2196 u47 47) u59 59),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z1072⟩⟩,⟨⟨(R u1 Z213 1),Z1424,(R Z2430 u79 79),Z3774⟩,⟨Z590,(R u34 Z1802 34),Z2749,(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2027,Z2992,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1159,Z2242,Z3337,Z1159⟩⟩,⟨⟨Z307,Z1504,Z2499,Z3830⟩,⟨(R Z666 u79 79),Z1866,Z2795,(R Z3979 u79 79)⟩,⟨Z950,Z2063,Z3110,Z950⟩,⟨Z1202,Z2273,Z3495,Z1202⟩⟩,⟨⟨Z401,(R u63 (R u31 Z1569 31) 63),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨Z777,(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64),Z4055⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),(R (R Z3200 u61 61) u64 64),(R u82 Z1010 82)⟩,⟨Z1286,(R Z2326 u125 125),Z3639,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1316 82),Z2331,Z3682⟩,⟨(R u1 Z424 1),(R u31 Z1611 31),(R Z2646 u123 123),Z3877⟩,⟨Z782,(R u98 Z1948 98),Z2898,Z4064⟩,⟨Z1039,(R u98 Z2151 98),Z3221,Z1039⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1389 u95 95) u123 123),Z2371,Z3741⟩,⟨Z530,Z1766,Z2696,Z3931⟩,⟨Z818,Z2007,Z2958,Z4111⟩,⟨(R u82 Z1107 82),Z2211,(R u127 Z3296 127),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1452,(R (R Z2459 u47 47) u64 64),Z3791⟩,⟨Z617,(R u98 Z1828 98),Z2755,(R Z3967 u79 79)⟩,⟨(R u82 Z902 82),Z2042,Z3004,(R u82 Z902 82)⟩,⟨Z1171,Z2254,Z3397,Z1171⟩⟩,⟨⟨Z329,Z1532,(R Z2539 u97 97),Z3837⟩,⟨Z706,Z1892,(R u127 Z2834 127),Z3996⟩,⟨Z962,Z2080,Z3115,Z962⟩,⟨Z1218,(R (R Z2299 u47 47) u61 61),Z3553,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1325 82),Z2342,Z3688⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z2654,(R Z3897 u79 79)⟩,⟨Z786,Z1958,Z2905,(R Z4069 u96 96)⟩,⟨Z1053,(R u98 Z2160 98),(R Z3225 u125 125),Z1053⟩⟩,⟨⟨Z159,(R (R Z1393 u95 95) u123 123),Z2380,Z3759⟩,⟨Z547,Z1789,Z2706,(R Z3946 u96 96)⟩,⟨(R (R Z827 u79 79) u96 96),Z2011,(R (R Z2964 u123 123) u125 125),Z4127⟩,⟨(R u82 Z1119 82),(R Z2220 u123 123),Z3319,(R u82 Z1119 82)⟩⟩,⟨⟨Z244,Z1490,Z2482,Z3806⟩,⟨Z628,(R u98 Z1839 98),Z2768,(R Z3972 u79 79)⟩,⟨(R u82 Z910 82),Z2052,Z3017,(R u82 Z910 82)⟩,⟨(R Z1179 u95 95),Z2258,Z3458,(R Z1179 u95 95)⟩⟩,⟨⟨Z345,Z1536,(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨(R u31 Z727 31),(R Z1901 u97 97),(R u127 Z2846 127),Z4018⟩,⟨(R u18 Z981 18),Z2106,(R Z3119 u123 123),(R u18 Z981 18)⟩,⟨Z1262,Z2309,Z3614,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,Z2358,Z3721⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2665,Z3914⟩,⟨Z791,(R (R Z1983 u47 47) u55 55),Z2909,(R Z4073 u96 96)⟩,⟨Z1064,(R (R Z2191 u47 47) u59 59),(R u127 Z3250 127),Z1064⟩⟩,⟨⟨Z194,Z1412,(R u127 Z2420 127),Z3763⟩,⟨(R Z560 u79 79),(R Z1795 u97 97),(R (R Z2726 u55 55) u61 61),Z3958⟩,⟨(R u18 (R u1 Z838 1) 18),Z2019,Z2971,Z4140⟩,⟨Z1129,Z2229,Z3328,Z1129⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1497 u95 95) u125 125),Z2486,Z3827⟩,⟨Z654,Z1854,Z2788,(R Z3976 u79 79)⟩,⟨Z938,Z2060,(R (R Z3094 u59 59) u64 64),Z938⟩,⟨Z1191,Z2266,Z3467,Z1191⟩⟩,⟨⟨Z378,(R u63 (R u31 Z1562 31) 63),(R (R Z2615 u55 55) u59 59),Z3863⟩,⟨(R u31 Z738 31),(R u34 Z1911 34),(R u127 Z2852 127),(R Z4050 u96 96)⟩,⟨(R u82 Z1000 82),(R Z2115 u97 97),Z3177,(R u82 Z1000 82)⟩,⟨Z1274,Z2320,Z3620,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1370,Z2365,Z3735⟩,⟨(R Z510 u66 66),Z1752,Z2690,Z3921⟩,⟨Z795,Z1997,(R (R Z2934 u59 59) u61 61),(R Z4077 u96 96)⟩,⟨Z1076,Z2200,(R u127 Z3291 127),Z1076⟩⟩,⟨⟨(R u65 Z221 65),Z1428,Z2435,Z3784⟩,⟨Z611,(R u34 Z1810 34),(R Z2750 u125 125),(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,Z2994,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1162,Z2243,Z3339,Z1162⟩⟩,⟨⟨Z308,Z1510,Z2511,Z3831⟩,⟨Z671,Z1867,Z2799,(R Z3980 u79 79)⟩,⟨Z951,Z2064,Z3111,Z951⟩,⟨Z1211,Z2275,Z3496,Z1211⟩⟩,⟨⟨Z402,(R u63 (R u31 Z1572 31) 63),Z2636,Z3873⟩,⟨Z778,(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64),Z4059⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),(R (R Z3201 u61 61) u64 64),(R u82 Z1011 82)⟩,⟨Z1288,(R Z2327 u125 125),Z3641,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1319 82),Z2332,Z3683⟩,⟨(R u65 Z437 65),(R u31 Z1614 31),Z2647,Z3878⟩,⟨Z783,(R u98 Z1949 98),Z2900,(R Z4065 u96 96)⟩,⟨Z1044,(R u98 Z2152 98),Z3222,Z1044⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1390 u95 95) u123 123),Z2374,Z3745⟩,⟨Z533,Z1777,Z2697,Z3938⟩,⟨Z821,Z2008,(R (R Z2960 u123 123) u125 125),Z4115⟩,⟨(R u82 Z1109 82),Z2214,(R u127 Z3298 127),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R (R Z2460 u47 47) u64 64),Z3801⟩,⟨Z618,(R u98 Z1829 98),Z2756,(R Z3969 u79 79)⟩,⟨(R u82 Z903 82),Z2045,Z3007,(R u82 Z903 82)⟩,⟨Z1174,Z2255,Z3399,Z1174⟩⟩,⟨⟨Z332,Z1533,(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨Z717,Z1894,(R u127 Z2840 127),Z3998⟩,⟨Z963,Z2083,Z3116,Z963⟩,⟨(R Z1234 u96 96),(R (R Z2300 u47 47) u61 61),Z3559,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1329 82),Z2345,Z3716⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),Z2655,(R Z3903 u96 96)⟩,⟨Z787,Z1959,Z2906,(R Z4070 u96 96)⟩,⟨Z1057,(R u98 Z2161 98),(R Z3226 u125 125),Z1057⟩⟩,⟨⟨(R Z190 u66 66),Z1394,(R u127 Z2411 127),Z3760⟩,⟨Z548,Z1791,(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨(R (R Z828 u79 79) u96 96),Z2014,Z2965,Z4130⟩,⟨(R u82 Z1120 82),(R Z2221 u123 123),Z3323,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z270 u2 2),(R Z1494 u95 95),Z2483,Z3808⟩,⟨Z633,(R u98 Z1840 98),Z2781,(R Z3973 u79 79)⟩,⟨(R u82 Z912 82),Z2054,Z3071,(R u82 Z912 82)⟩,⟨(R Z1180 u95 95),Z2259,Z3462,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z348 u79 79),(R Z1552 u96 96),(R u98 (R u82 Z2586 82) 98),Z3859⟩,⟨(R u31 Z730 31),(R Z1903 u97 97),(R u127 Z2847 127),(R Z4019 u96 96)⟩,⟨(R u82 Z997 82),Z2109,(R Z3120 u123 123),(R u82 Z997 82)⟩,⟨Z1264,Z2311,Z3616,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u31 Z1342 31),Z2359,Z3722⟩,⟨Z460,(R u98 Z1742 98),Z2678,Z3915⟩,⟨Z792,(R (R Z1984 u47 47) u55 55),Z2910,(R Z4074 u96 96)⟩,⟨Z1065,(R (R Z2193 u47 47) u59 59),(R u127 Z3251 127),Z1065⟩⟩,⟨⟨(R u1 Z200 1),Z1413,(R u127 Z2422 127),Z3764⟩,⟨Z565,(R Z1796 u97 97),(R Z2747 u125 125),Z3960⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,Z2972,Z4155⟩,⟨Z1156,Z2230,Z3333,Z1156⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),Z2487,Z3828⟩,⟨Z663,Z1855,Z2789,(R Z3977 u79 79)⟩,⟨Z948,Z2061,(R (R Z3096 u59 59) u64 64),Z948⟩,⟨Z1197,Z2268,Z3488,Z1197⟩⟩,⟨⟨Z398,(R u63 (R u31 Z1563 31) 63),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨(R u31 Z741 31),(R u34 Z1916 34),Z2859,Z4053⟩,⟨(R u82 Z1007 82),(R Z2116 u97 97),(R (R Z3198 u61 61) u64 64),(R u82 Z1007 82)⟩,⟨Z1277,(R Z2323 u125 125),Z3632,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1375,Z2367,Z3737⟩,⟨Z512,Z1754,Z2691,Z3924⟩,⟨Z796,Z2002,(R (R Z2935 u59 59) u61 61),(R Z4078 u96 96)⟩,⟨(R u18 Z1082 18),Z2203,(R u127 Z3292 127),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1429,Z2453,Z3786⟩,⟨Z614,Z1824,(R Z2751 u125 125),(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,Z2995,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1165,Z2250,Z3341,Z1165⟩⟩,⟨⟨Z309,Z1516,Z2513,Z3832⟩,⟨Z690,Z1868,Z2802,Z3982⟩,⟨Z952,Z2070,Z3112,Z952⟩,⟨Z1212,Z2276,Z3500,Z1212⟩⟩,⟨⟨Z405,(R u63 (R u31 Z1573 31) 63),(R Z2642 u123 123),Z3874⟩,⟨Z779,(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),Z4061⟩,⟨Z1021,(R u34 Z2126 34),Z3216,Z1021⟩,⟨(R u18 Z1293 18),(R Z2328 u125 125),Z3652,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1322 82),Z2333,Z3684⟩,⟨(R u65 Z440 65),(R Z1632 u64 64),Z2652,Z3879⟩,⟨Z784,(R u98 Z1950 98),Z2901,(R Z4067 u96 96)⟩,⟨Z1051,(R u98 Z2154 98),Z3223,Z1051⟩⟩,⟨⟨Z139,(R Z1391 u123 123),Z2375,Z3756⟩,⟨Z541,Z1779,Z2699,(R Z3940 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),Z2009,(R (R Z2961 u123 123) u125 125),Z4122⟩,⟨(R u82 Z1113 82),(R Z2217 u123 123),(R Z3316 u96 96),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1479,(R Z2461 u64 64),Z3803⟩,⟨Z622,(R u98 Z1836 98),Z2757,(R Z3970 u79 79)⟩,⟨(R u82 Z906 82),Z2046,Z3015,(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),Z2256,Z3424,(R Z1176 u95 95)⟩⟩,⟨⟨Z336,Z1534,(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z718,Z1898,(R u127 Z2841 127),Z4012⟩,⟨Z966,Z2102,Z3117,Z966⟩,⟨Z1235,(R (R Z2302 u47 47) u61 61),Z3561,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1331 82),Z2354,Z3718⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),Z2656,Z3906⟩,⟨Z789,(R (R Z1979 u47 47) u55 55),Z2907,(R Z4071 u96 96)⟩,⟨Z1058,Z2170,(R Z3227 u125 125),Z1058⟩⟩,⟨⟨(R Z191 u66 66),Z1404,(R u127 Z2414 127),Z3761⟩,⟨Z554,Z1792,(R (R Z2722 u55 55) u61 61),Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),Z2017,Z2966,Z4132⟩,⟨(R u82 Z1121 82),(R Z2222 u123 123),Z3325,(R u82 Z1121 82)⟩⟩,⟨⟨Z275,(R (R Z1495 u95 95) u125 125),Z2484,Z3823⟩,⟨Z650,(R u98 Z1841 98),Z2783,(R Z3974 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2055,(R (R Z3092 u59 59) u64 64),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1181 u95 95),Z2261,Z3463,(R Z1181 u95 95)⟩⟩,⟨⟨Z353,(R u63 (R u31 Z1557 31) 63),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨(R u31 Z732 31),Z1905,(R u127 Z2849 127),Z4027⟩,⟨(R u82 Z998 82),(R Z2112 u97 97),(R Z3121 u123 123),(R u82 Z998 82)⟩,⟨Z1267,Z2315,Z3617,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1355,Z2361,Z3724⟩,⟨Z471,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3918⟩,⟨Z793,Z1988,Z2912,(R Z4075 u96 96)⟩,⟨Z1069,(R (R Z2195 u47 47) u59 59),(R u127 Z3260 127),Z1069⟩⟩,⟨⟨(R u1 Z212 1),Z1423,(R u127 Z2425 127),Z3765⟩,⟨Z588,(R u34 Z1800 34),(R Z2748 u125 125),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,Z2977,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1158,Z2233,Z3335,Z1158⟩⟩,⟨⟨Z302,Z1500,Z2488,Z3829⟩,⟨Z664,Z1860,Z2793,(R Z3978 u79 79)⟩,⟨Z949,Z2062,Z3108,Z949⟩,⟨Z1200,Z2269,Z3489,Z1200⟩⟩,⟨⟨Z400,(R u63 (R u31 Z1568 31) 63),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R Z746 u47 47),(R u34 Z1924 34),(R (R Z2880 u55 55) u64 64),Z4054⟩,⟨(R u82 Z1009 82),Z2117,(R (R Z3199 u61 61) u64 64),(R u82 Z1009 82)⟩,⟨Z1280,(R Z2325 u125 125),Z3635,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1381,Z2368,Z3738⟩,⟨Z519,Z1763,Z2693,(R Z3925 u96 96)⟩,⟨Z797,Z2005,(R (R Z2938 u59 59) u61 61),Z4108⟩,⟨(R u18 Z1087 18),Z2205,(R u127 Z3293 127),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1430,(R (R Z2456 u47 47) u64 64),Z3787⟩,⟨Z615,(R u98 Z1826 98),(R Z2752 u125 125),(R Z3965 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2039,Z2998,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,Z2252,Z3378,Z1167⟩⟩,⟨⟨Z310,Z1519,(R Z2537 u97 97),Z3833⟩,⟨Z692,Z1872,Z2804,(R Z3987 u96 96)⟩,⟨Z960,Z2074,Z3113,Z960⟩,⟨Z1214,Z2281,Z3517,Z1214⟩⟩,⟨⟨Z406,(R u31 Z1607 31),(R Z2644 u123 123),Z3875⟩,⟨Z780,(R u98 Z1942 98),Z2891,Z4062⟩,⟨Z1023,(R u98 Z2145 98),Z3219,Z1023⟩,⟨(R u18 Z1299 18),Z2329,Z3661,(R u18 Z1299 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
