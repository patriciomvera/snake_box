import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2569729 : Store4 := (node (node (node (node (node (lf 155655) (lf 129204361732267) (lf 14564270217) (lf 3227907)) (node (lf 122891) (lf 864788446778294416) (lf 7852499029) (lf 3457359)) (node (lf 819738705199775878) (lf 31339772715033) (lf 133606435250403) (lf 136349911810076)) (node (lf 4362346513) (lf 106115557138589) (lf 64329148555315) (lf 4362346513))) (node (node (lf 13355835527) (lf 7315267629) (lf 7315529805) (lf 3473695)) (node (lf 7674638247921714299016) (lf 133603213631667) (lf 1540278906820018198) (lf 3391851)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 1908841) (lf 136351925076026)) (node (lf 56628540153895) (lf 516151) (lf 66528306159701) (lf 56628540153895))) (node (node (lf 2885902347) (lf 25841409253391) (lf 183623811153990) (lf 3408175)) (node (lf 12013756563) (lf 12685090997) (lf 119311441764505) (lf 3539321)) (node (lf 12550627467) (lf 11584834534455803985946) (lf 1630362445917470762) (lf 136355146301546)) (node (lf 127005875298439) (lf 869298094524989600) (lf 1135041812513849524) (lf 127005875298439))) (node (node (lf 95117487743115) (lf 35737416622121) (lf 1522263958689046546) (lf 3473723)) (node (lf 47832447000599) (lf 101717107957927) (lf 1810525) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 8389500973) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 117661167575174) (lf 1711436585662906428) (lf 12416524425)))) (node (node (node (lf 1204363) (lf 129205167055019) (lf 7181279307) (lf 3350935)) (node (lf 3154239495) (lf 63225878454323) (lf 14295916693) (lf 3490135)) (node (lf 48930482233367) (lf 66524279119897) (lf 1892455) (lf 102266795671606)) (node (lf 106113677893777) (lf 139100905906333) (lf 1666395641519816754) (lf 106113677893777))) (node (node (lf 7305658333200028598407) (lf 11611234445) (lf 15906480331) (lf 3195173)) (node (lf 1812127763) (lf 1089971177462849682) (lf 118761685926086) (lf 3285391)) (node (lf 1946378259) (lf 136902151184553) (lf 8121032777) (lf 128655746220096)) (node (lf 10846928735012546469894) (lf 35738222010401) (lf 68727597867061) (lf 10846928735012546469894))) (node (node (lf 10403029131) (lf 11142112669538808283150) (lf 1712209) (lf 3522863)) (node (lf 1220629) (lf 16443220149) (lf 136903762026649) (lf 3391869)) (node (lf 51129505521691) (lf 103916399583387) (lf 130307900137643) (lf 51129505521691)) (node (lf 1035927981531652230) (lf 1745097) (lf 1693419988130267192) (lf 1035927981531652230))) (node (node (lf 112710479126669) (lf 4362477613) (lf 118211795902611) (lf 3408193)) (node (lf 3691175943) (lf 101167352135846) (lf 16980353237) (lf 128652524994576)) (node (lf 2214780943) (lf 35738221912093) (lf 130307900154029) (lf 2214780943)) (node (lf 1400875) (lf 7047028807) (lf 16980484285) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 1053944579064430763) (lf 13758980235) (lf 3547567)) (node (lf 79174434898054) (lf 11289920813158069854226) (lf 16443482325) (lf 3514795)) (node (lf 101715094462601) (lf 94300641436780481642561560) (lf 1612345298024710182) (lf 126456051843126)) (node (lf 160532187676712) (lf 4362592315) (lf 134706483585203) (lf 160532187676712))) (node (node (lf 92919001391241) (lf 12684992653) (lf 14027432077) (lf 3162407)) (node (lf 5570453523) (lf 7852171315) (lf 118211594469526) (lf 3391859)) (node (lf 3959644171) (lf 9150418326558640242840) (lf 136904835915945) (lf 1884262)) (node (lf 96218610196615) (lf 11806208975238779502624) (lf 139104933028083) (lf 96218610196615))) (node (node (lf 11476787339) (lf 96768768688294) (lf 5436448785) (lf 3424565)) (node (lf 117108525703317) (lf 31339772796967) (lf 14832787659) (lf 3383707)) (node (lf 121508719763613) (lf 103366643761306) (lf 129758144315562) (lf 121508719763613)) (node (lf 3825606697) (lf 5839069255) (lf 16712016089) (lf 3825606697))) (node (node (lf 918828891648401546) (lf 97318524526737) (lf 133605092909203) (lf 3522881)) (node (lf 84023517546404981246148614) (lf 100617260679318) (lf 16980353181) (lf 105563317338136)) (node (lf 1288063580436086798) (lf 106115557187757) (lf 7315726385) (lf 1288063580436086798)) (node (lf 32438747488267) (lf 14027399367) (lf 3129406) (lf 32438747488267)))) (node (node (node (lf 11208302727) (lf 1417261) (lf 5436448843) (lf 3244315)) (node (lf 1187857) (lf 133602945179827) (lf 48934106587159) (lf 3424615)) (node (lf 119309428007049) (lf 106115288719529) (lf 127558852821190) (lf 105565599039546)) (node (lf 12081004712) (lf 4228341815) (lf 134156727763122) (lf 12081004712))) (node (node (lf 900812294652502150) (lf 1433647) (lf 8707854109071898132620) (lf 3244331)) (node (lf 14161191059) (lf 12416622771) (lf 66526426882073) (lf 3252619)) (node (lf 102814874558603) (lf 33539064422427) (lf 136355079848104) (lf 2064508)) (node (lf 127004935774343) (lf 12953559201) (lf 139104664576181) (lf 127004935774343))) (node (node (lf 13624500363) (lf 96218677297294) (lf 14027391120) (lf 3522871)) (node (lf 1677910035) (lf 11437260579666835947558) (lf 120960373571738) (lf 3506559)) (node (lf 121508719730829) (lf 35738222026797) (lf 7315742797) (lf 121508719730829)) (node (lf 15637749927) (lf 127008023060679) (lf 2072701) (lf 15637749927))) (node (node (lf 3154255887) (lf 106114751766673) (lf 6241820755) (lf 3293509)) (node (lf 118207768879239) (lf 66524279136309) (lf 63229100089443) (lf 138548666662936)) (node (lf 2214830097) (lf 139100906021045) (lf 202317387923504) (lf 2214830097)) (node (lf 10994736874783114616842) (lf 14564335817) (lf 16913465536) (lf 10994736874783114616842))))) (node (node (node (node (lf 141838208024582) (lf 102815948431499) (lf 15638012041) (lf 3260675)) (node (lf 3154239499) (lf 1466419) (lf 14564368595) (lf 3490127)) (node (lf 963853893275631750) (lf 66524279136297) (lf 15705358563) (lf 138548935098396)) (node (lf 35736342700049) (lf 106115557073053) (lf 64329148424243) (lf 35736342700049))) (node (node (lf 11208417415) (lf 90673421238059478307651596) (lf 7315628109) (lf 3490079)) (node (lf 7674638256168252850316) (lf 133602945163411) (lf 119311441748167) (lf 3457387)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 8121032807) (lf 138550948364346)) (node (lf 30239724199943) (lf 516143) (lf 66528306159669) (lf 30239724199943))) (node (node (lf 5033385995) (lf 11142112670088899674150) (lf 183623811153934) (lf 3440943)) (node (lf 14161240211) (lf 12416622741) (lf 136903762043081) (lf 3187075)) (node (lf 837755303000948874) (lf 11584834533905444192282) (lf 1630362445917274154) (lf 138554169589866)) (node (lf 819750800968704134) (lf 630857) (lf 1135043461982617780) (lf 819750800968704134))) (node (node (lf 95118293049483) (lf 3288719401) (lf 1522279351851835410) (lf 3522875)) (node (lf 3691175955) (lf 101717107957911) (lf 68725718556701) (lf 105562780467216)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 13429788191944845393964) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 126457260597382) (lf 1711436585126035516) (lf 15637881001)))) (node (node (node (lf 9799024774) (lf 129204361715851) (lf 7181262859) (lf 3449251)) (node (lf 385039) (lf 32439284424723) (lf 14832836821) (lf 3244381)) (node (lf 84122774184073) (lf 66524816023593) (lf 1612345848116297798) (lf 105565330604086)) (node (lf 106113677861009) (lf 9298023808194401697964) (lf 1666395641519685682) (lf 106113677861009))) (node (node (lf 84122371432583) (lf 15906218155) (lf 13758980237) (lf 3227941)) (node (lf 3422740499) (lf 1089973376486105234) (lf 972895731106496662) (lf 3375473)) (node (lf 1946378251) (lf 136902151184537) (lf 8121032745) (lf 136352327729216)) (node (lf 10847144907794660253702) (lf 35737953509409) (lf 13724918087124272185396) (lf 10847144907794660253702))) (node (node (lf 11476770955) (lf 97318524510375) (lf 663629) (lf 3162419)) (node (lf 86321931657363) (lf 16443154581) (lf 136903761928345) (lf 3416479)) (node (lf 51131384569883) (lf 102816351084699) (lf 129207851638955) (lf 51131384569883)) (node (lf 1384489) (lf 1745101) (lf 1693419988130136120) (lf 1384489))) (node (node (lf 112711552868493) (lf 4362477609) (lf 16309199059) (lf 3440961)) (node (lf 5838659591) (lf 101167352135830) (lf 14832803997) (lf 138548129792016)) (node (lf 1812127759) (lf 68723839311901) (lf 138554371817676) (lf 1812127759)) (node (lf 32438747504683) (lf 5973352521) (lf 139104664395965) (lf 32438747504683)))) (node (node (node (lf 2617434119) (lf 1053937981860438154) (lf 129206375243915) (lf 3383707)) (node (lf 95667176464522) (lf 11289920815357093109778) (lf 14832803989) (lf 3162467)) (node (lf 101715094446217) (lf 106115288719541) (lf 128108608643271) (lf 128655075131446)) (node (lf 1417385) (lf 4362592311) (lf 133605898215603) (lf 1417385))) (node (node (lf 110511187435657) (lf 15906349229) (lf 15906611405) (lf 3211559)) (node (lf 10134659219) (lf 4094107701) (lf 1777753) (lf 3424627)) (node (lf 10404224881745549475850) (lf 1531963) (lf 128108608430249) (lf 1917034)) (node (lf 127005338443943) (lf 11806208975238511067168) (lf 136905641320661) (lf 127005338443943))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 5436416017) (lf 3424567)) (node (lf 954862087250813074) (lf 31339772796951) (lf 14832787611) (lf 3408255)) (node (lf 103914386137229) (lf 102816283967642) (lf 129207784521898) (lf 103914386137229)) (node (lf 11879653543) (lf 6912925767) (lf 16712016057) (lf 11879653543))) (node (node (lf 918828892453707914) (lf 106114751783081) (lf 16309182611) (lf 3547567)) (node (lf 100615582834835) (lf 1515577) (lf 139103053717661) (lf 117657945423896)) (node (lf 1288063580033433614) (lf 106115557187741) (lf 7047094321) (lf 1288063580033433614)) (node (lf 58827831894059) (lf 14564270279) (lf 2072825) (lf 58827831894059)))) (node (node (node (lf 13355786375) (lf 3288703019) (lf 6241755211) (lf 3326235)) (node (lf 97316510998665) (lf 102816485367955) (lf 1540279456911474758) (lf 3457383)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 127558852821158) (lf 1523770)) (node (lf 1368103) (lf 4228341807) (lf 133605831098546) (lf 1368103))) (node (node (lf 1138699) (lf 26941189349415) (lf 5436432399) (lf 3309867)) (node (lf 10403111059) (lf 12685058227) (lf 66526426865689) (lf 3375481)) (node (lf 10537361547) (lf 32439015923739) (lf 1925227) (lf 128658296356966)) (node (lf 100617059360903) (lf 12953526449) (lf 134706483601589) (lf 100617059360903))) (node (node (lf 7453250302387237781643) (lf 1450033) (lf 1728595) (lf 3211577)) (node (lf 1677910023) (lf 11437260579666835947542) (lf 14765670554) (lf 3539327)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 7315742765) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 118210990497927) (lf 68727329366109) (lf 12416589993))) (node (node (lf 139279) (lf 106114751733905) (lf 7852433491) (lf 3342661)) (node (lf 118209782161559) (lf 35737953558569) (lf 194620672491619) (lf 100066027552796)) (node (lf 4362346525) (lf 103916399599773) (lf 202317119488048) (lf 4362346525)) (node (lf 10994736881380184383498) (lf 15638077641) (lf 3162371) (lf 10994736881380184383498))))) (node (node (node (node (lf 1138823) (lf 129205167038635) (lf 8560262142083443769480) (lf 3293443)) (node (lf 3154239495) (lf 32439284441139) (lf 14832804051) (lf 3342675)) (node (lf 963870385950048390) (lf 66524279136281) (lf 16242229475) (lf 105564793733166)) (node (lf 88521223381137) (lf 139101174472877) (lf 63228563054643) (lf 88521223381137))) (node (node (lf 13355901063) (lf 11879686315) (lf 14027432139) (lf 3522847)) (node (lf 7674638256168252850312) (lf 133603213598867) (lf 119311441748119) (lf 3539307)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 7047274569) (lf 1572928)) (node (lf 56628540203047) (lf 1581121) (lf 68727329415221) (lf 56628540203047))) (node (node (lf 5033517067) (lf 11142112670088899674126) (lf 183623811121166) (lf 3457327)) (node (lf 14161436819) (lf 16443187381) (lf 119311441666201) (lf 3219847)) (node (lf 1286173) (lf 103916399648939) (lf 1630361895557480490) (lf 138555109113976)) (node (lf 1035923583082487942) (lf 178126521466952) (lf 2039929) (lf 1035923583082487942))) (node (node (lf 112710479093899) (lf 4362477615) (lf 14430150867) (lf 3350935)) (node (lf 5838659603) (lf 100617327796375) (lf 68725718491165) (lf 1179664)) (node (lf 2214813719) (lf 35738221977629) (lf 139104127639757) (lf 2214813719)) (node (lf 15637749897) (lf 1646665) (lf 16980549853) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 129205167022219) (lf 1486246156249423882) (lf 3482023)) (node (lf 96216999387275) (lf 63225878470707) (lf 16443449557) (lf 3342685)) (node (lf 101715094462613) (lf 66524816023577) (lf 1612345848116297766) (lf 117659958689846)) (node (lf 105563922071704) (lf 9298010295745849426076) (lf 1666395090623021106) (lf 105563922071704))) (node (node (lf 92919001325703) (lf 12685025453) (lf 14832771277) (lf 3309861)) (node (lf 3422773267) (lf 1089973376620322962) (lf 118761685926038) (lf 3457393)) (node (lf 3959660571) (lf 136901614182553) (lf 13282196222757367775272) (lf 138551351017536)) (node (lf 10847144912192706764806) (lf 11806208975238779568176) (lf 13724936101522781667380) (lf 10847144912192706764806))) (node (node (lf 13624254603) (lf 96218744414351) (lf 663625) (lf 3277107)) (node (lf 117108257235091) (lf 9002857885867424759956) (lf 1117012018962530504) (lf 3539325)) (node (lf 103914386186389) (lf 103366643826858) (lf 129758144512202) (lf 103914386186389)) (node (lf 3288670247) (lf 14228750536) (lf 1693419987324829752) (lf 3288670247))) (node (node (lf 112711552966797) (lf 4362477585) (lf 16309215443) (lf 3473729)) (node (lf 5838921751) (lf 828762948696850582) (lf 16980353229) (lf 85772107743256)) (node (lf 1288063580436119574) (lf 68723570810909) (lf 138554371817644) (lf 1288063580436119574)) (node (lf 58827026571307) (lf 7047094345) (lf 139104127525053) (lf 58827026571307)))) (node (node (node (lf 4765048839) (lf 1053944578930204810) (lf 15772246155) (lf 3293453)) (node (lf 95667176464518) (lf 102816619602099) (lf 16443416725) (lf 3309923)) (node (lf 119307280490633) (lf 101717107974297) (lf 128108608643239) (lf 136351656640566)) (node (lf 1482921) (lf 4362592303) (lf 134156727894226) (lf 1482921))) (node (node (lf 110512261243017) (lf 15906218125) (lf 14832738445) (lf 3309863)) (node (lf 10403094675) (lf 7852204085) (lf 66526426882133) (lf 3309941)) (node (lf 102814874558611) (lf 33539064487979) (lf 136904835670185) (lf 1982578)) (node (lf 100616656707719) (lf 12953559225) (lf 136905641320629) (lf 100616656707719))) (node (node (lf 11476885643) (lf 96768768688270) (lf 14027423944) (lf 3473719)) (node (lf 954862087519248530) (lf 31339772698647) (lf 14161633435) (lf 3441023)) (node (lf 121506572181645) (lf 1548349) (lf 1941613) (lf 121506572181645)) (node (lf 12416524455) (lf 5839052807) (lf 136904835801273) (lf 12416524455))) (node (node (lf 1171471) (lf 97318524493969) (lf 1089988771796639890) (lf 3178821)) (node (lf 118207768879251) (lf 35737953558581) (lf 1135028616360984732) (lf 1245208)) (node (lf 1318945) (lf 139101174472891) (lf 202317388120144) (lf 1318945)) (node (lf 58827026554891) (lf 15638012103) (lf 2072769) (lf 58827026554891)))) (node (node (node (lf 10134610055) (lf 4094009387) (lf 5167996941) (lf 3359007)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 1540279456911474710) (lf 3539303)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 127558852591782) (lf 126456320278586)) (node (lf 30239724216359) (lf 516155) (lf 2007157) (lf 30239724216359))) (node (node (lf 1812062219) (lf 26941189349391) (lf 5436399631) (lf 3391789)) (node (lf 12013723795) (lf 12148170901) (lf 66526426767385) (lf 3424633)) (node (lf 12550643867) (lf 11584834534455804051498) (lf 58830516477995) (lf 136354877866086)) (node (lf 127005875364007) (lf 12953526433) (lf 1135043461982863572) (lf 127005875364007))) (node (node (lf 9887797112474236461066) (lf 35737416622125) (lf 63227757764691) (lf 3359035)) (node (lf 3691192343) (lf 11437260579666835849238) (lf 14765605018) (lf 95667175669776)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 68726792478765) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 127007083520135) (lf 1711436585663037532) (lf 11879653513))) (node (node (lf 3154255887) (lf 864788446912544936) (lf 6241853525) (lf 3244363)) (node (lf 118209782145171) (lf 35737953558553) (lf 194621209362531) (lf 105563585773596)) (node (lf 2214797329) (lf 139100906021037) (lf 1990771) (lf 2214797329)) (node (lf 102816082665643) (lf 14027399305) (lf 3187075) (lf 102816082665643))))) (node (node (node (node (lf 1204359) (lf 102816082649227) (lf 1663051) (lf 3326211)) (node (lf 122887) (lf 63225610018867) (lf 16443416787) (lf 3424599)) (node (lf 1253401) (lf 66524816023605) (lf 16242262243) (lf 1425454)) (node (lf 106113677893785) (lf 139101174472861) (lf 1666395641519816786) (lf 106113677893785))) (node (node (lf 13356032135) (lf 12684992683) (lf 14832738507) (lf 3178789)) (node (lf 7674638256168252833928) (lf 837769598330101906) (lf 118211661586583) (lf 3178861)) (node (lf 1269787) (lf 106115288604825) (lf 66527500755017) (lf 126456722931776)) (node (lf 56628540137479) (lf 35738222010417) (lf 68727597867093) (lf 56628540137479))) (node (node (lf 9597722763) (lf 11142112670088899641358) (lf 183623408467982) (lf 3506479)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 136903762043033) (lf 3375485)) (node (lf 33537319477275) (lf 103916399648923) (lf 130307900334283) (lf 33537319477275)) (node (lf 1035927981128999046) (lf 1679561) (lf 1693419988130267224) (lf 1035927981128999046))) (node (node (lf 95118293082253) (lf 3288719377) (lf 133605092925651) (lf 3375425)) (node (lf 47832446984211) (lf 828762948696850582) (lf 1567303803253391388) (lf 126453501706256)) (node (lf 2214813711) (lf 68723839311925) (lf 139104127639725) (lf 2214813711)) (node (lf 8560118009301034123400) (lf 5973286983) (lf 16980549821) (lf 8560118009301034123400)))) (node (node (node (lf 2617368583) (lf 837765199746654346) (lf 15772262603) (lf 3514795)) (node (lf 96216999387271) (lf 63225610002451) (lf 14564368533) (lf 3318163)) (node (lf 119307280507029) (lf 66524279021593) (lf 1612345848116068390) (lf 1490998)) (node (lf 105563922071696) (lf 9298023808193998979228) (lf 134706483716275) (lf 105563922071696))) (node (node (lf 110511187370119) (lf 15906250925) (lf 15906513101) (lf 3326245)) (node (lf 5570256915) (lf 3825639475) (lf 118761685827734) (lf 3482023)) (node (lf 3959644179) (lf 9150449853405433594024) (lf 136904835915977) (lf 1753174)) (node (lf 100617059377319) (lf 11806208975238779568160) (lf 13724936103172250435636) (lf 100617059377319))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 663569) (lf 3309875)) (node (lf 99516339658901) (lf 1499191) (lf 1117012018828214424) (lf 3359103)) (node (lf 121506572230805) (lf 103366643826842) (lf 129758144512170) (lf 121506572230805)) (node (lf 3825541159) (lf 1630279) (lf 16712114361) (lf 3825541159))) (node (node (lf 774704907479523466) (lf 106114751783085) (lf 14430134419) (lf 3506497)) (node (lf 47832446984199) (lf 101167352037526) (lf 14832738461) (lf 100065759117336)) (node (lf 1288063580436119566) (lf 106115557187765) (lf 138554371571884) (lf 1288063580436119566)) (node (lf 58827831877675) (lf 7047159881) (lf 1139544861982818492) (lf 58827831877675)))) (node (node (node (lf 9597689991) (lf 1053944579064422538) (lf 128656552321162) (lf 3211543)) (node (lf 95667109314694) (lf 100617462112403) (lf 9003002018649834406036) (lf 3342691)) (node (lf 119309428007061) (lf 136901614297269) (lf 127008828350631) (lf 138550679928886)) (node (lf 1482925) (lf 532543) (lf 134156727894194) (lf 1482925))) (node (node (lf 900812294115631238) (lf 8707709976289488486540) (lf 15906480269) (lf 3162411)) (node (lf 12013707411) (lf 93091568025198314593337364) (lf 66526426882121) (lf 3342709)) (node (lf 10537361555) (lf 33539064487963) (lf 136355080093896) (lf 2031736)) (node (lf 127005875314855) (lf 12953559217) (lf 139104664576213) (lf 127005875314855))) (node (node (lf 13624369291) (lf 96768768655502) (lf 14027423888) (lf 3506487)) (node (lf 1237015) (lf 30239992635415) (lf 14765670602) (lf 3473791)) (node (lf 121508719730837) (lf 35738222026805) (lf 8389501035) (lf 121508719730837)) (node (lf 11342766217) (lf 56630687883271) (lf 1121530463204868280) (lf 11342766217))) (node (node (lf 1140973575) (lf 106114751783057) (lf 5973385299) (lf 3227973)) (node (lf 100615582834823) (lf 31339772813337) (lf 1859683) (lf 136349643374616)) (node (lf 2214830105) (lf 103916399665309) (lf 202317388120112) (lf 2214830105)) (node (lf 58827831861259) (lf 13490512009) (lf 2040001) (lf 58827831861259)))) (node (node (node (lf 11208351879) (lf 4094042157) (lf 6241787981) (lf 3408159)) (node (lf 7674566190327676371080) (lf 102816619585683) (lf 1540279456911376406) (lf 3342697)) (node (lf 7969822190145161576596) (lf 136901614297257) (lf 127008761233574) (lf 128655343566906)) (node (lf 56628003282983) (lf 4228309039) (lf 68727597867123) (lf 56628003282983))) (node (node (lf 2885804043) (lf 26941189316623) (lf 5033746447) (lf 3359023)) (node (lf 14161207443) (lf 16443154611) (lf 136903762043093) (lf 3449251)) (node (lf 12550627475) (lf 11584834534455804051482) (lf 1630362445917470794) (lf 138553901154406)) (node (lf 127005338427527) (lf 12953460897) (lf 1117027414004367540) (lf 127005338427527))) (node (node (lf 86321394720907) (lf 3288719405) (lf 63227757748243) (lf 3391803)) (node (lf 5838675991) (lf 11437260579116744491030) (lf 14094516378) (lf 100065222246416)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 8389501005) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 127008023044231) (lf 1711436585663037500) (lf 15637815465))) (node (node (lf 3154239499) (lf 797232803100295312) (lf 7852466261) (lf 3440975)) (node (lf 118209782145159) (lf 66524816023607) (lf 194621209395299) (lf 1277980)) (node (lf 4362346521) (lf 139100906021021) (lf 64329148555347) (lf 4362346521)) (node (lf 96218878664843) (lf 15638143177) (lf 3195139) (lf 96218878664843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d1e37282670e0d 0x1c16133826d0e09 0x1c1436e82650dc5 0x1c161fc83cc8dbb) (w 0x18723a4c0790489 0x148c39b461d8da2 0x1b44333474b8e62 0x19c630886708e9b)) (q (w 0x188c1d9860f0cdd 0x1af635f86bc8cdf 0x140428c466b8cd6 0x1d4626283cc8e9f) (w 0x171a31fc6d10c7d 0x1b3c2f847538a46 0x1b4436746138c26 0x1976368865c8eab))) (q (q (w 0x14443abc60d0d35 0x1d563aa86ba8eb3 0x76429c475b8be2 0x1d7e21287048ebb) (w 0x1b4636786d10d55 0x1d8607982a305d5 0x9623b1c6110c49 0x69412147658412)) (q (w 0x1da615082ea8ecf 0x1dae07b81bb05dd 0xd3231fc63f0d55 0x9941d9476d8542) (w 0x1dc636c85f08edf 0x18942f886110db5 0x191435786208c4b 0x1dd606b82ea8ee7)))) (q (q (q (w 0x1dde288819b05e1 0x9123bcc0f9095d 0x604372477b83e6 0x1df60df851c8303) (w 0x192a3bfc2a50015 0x64414886270d86 0x1e061ae83ac8c97 0x177a3c1c2c50b85)) (q (w 0x15da3c2c5a906be 0x12ba3c3c2630a56 0x15423c4c3f107f2 0xae4153478b80a6) (w 0x1a2c35c86768f1b 0x146a33bc4e7078a 0xdfc1a7468b837a 0x1e461c883b08f1f))) (q (q (w 0x1a0a340c6af0d01 0x191e32386838d22 0x19a2305c60b0ca5 0x2a329c6c90d96) (w 0x197a3c9c1370276 0x1e5630f865f8d96 0x18bc1e286090cf5 0x1b5636a85f08f2f)) (q (w 0x12a23a8c4c10ea1 0x1834322479988da 0x1e76141833e8f37 0x1a1a32bc60f0cad) (w 0x195c16f46878d7e 0x1abc36b46578c46 0x19162f886450f3f 0x184432447a1848e))))) (q (q (q (q (w 0x7fe0ff82548c93 0xf323d1c1bd05e1 0x1b2c36447a589da 0x183e30786228f4f) (w 0x1c3c39282ff0e6d 0x196c36286288c47 0x182431746298322 0x1541a646098322)) (q (w 0x11bc256462f869e 0x1ea610482508cb7 0x153a3d5c2090aa1 0x1a0431047ad8a02) (w 0x124c0ab80d48f5f 0x6f412c42c7858e 0xec43a686ce8f63 0x1d361b586cf8be2))) (q (q (w 0x3523d9c5230a1d 0x2d605a8493029e 0x3520a7c4f90e65 0x13bc0ae47b5857a) (w 0x91c3b981708f6f 0x11a425647b98746 0x1a4436c47bb8982 0x1ef631281708db3)) (q (w 0x1efe1b782950699 0x1f06079829f05d5 0x15ec3e1c60d0d59 0x89c11985508f8b) (w 0x1f26217856e8f8f 0x1f2e1b181f30681 0xcc60c981970661 0x1aca3e6c45b09bd)))) (q (q (q (w 0x14404e46b38d7e 0x119425547cf8096 0x64c0cb832e8957 0x1f4e0f184048fa3) (w 0xd3a3eac6bb0b99 0x17ea3ebc2b90582 0xc31387d98d86 0x1b2c35847db8322)) (q (w 0x1f760f982488d63 0x3523efc19b0a21 0x100401b448f891e 0x1d0417f87288fc3) (w 0xb9e14182e68fc7 0x17ee2fe85fb0005 0x8522fec59f0b15 0x1b2c32047e5844a))) (q (q (w 0x1fa624284f48fcf 0x1fae17e82ff0ded 0x1442308c6110cc5 0x19743634511834a) (w 0x195630686548cc7 0x1543f6c0570aa5 0x14402985528fdf 0x1ab4306866c8fe3)) (q (w 0x13a627487a48c1b 0x11bc26f46ad89ae 0x4fc26d47a5827e 0x1a8e35786a28fe7) (w 0x8b412a46618cc2 0x195434d46af844e 0x1fd6146833e8cab 0x19862a186610681)))))) (q (q (q (q (q (w 0xcf23fbc6cb0d41 0x18fc12247f98c22 0x1a863f386a08c7f 0x1f9e1fb83f503cd) (w 0x1caa3fdc5570bc5 0x11b426f47fd860a 0x20062ab85788fff 0xf3234cc6bf0d31)) (q (w 0x65c14048038916 0x201e2148416900b 0x1ca2404c057082d 0xb72405c72709f2) (w 0x19d232ac50f0caa 0x19d61e280030fb2 0x1f66142828b0fb5 0x17ac406c2c90b85))) (q (q (w 0x18c1c1815a901f 0x204e15082f09023 0xd4240ac2a106a5 0x1e5c0c8481786e2) (w 0x20661f983e08f2f 0x137240dc46d0959 0x1de240ec4ed081e 0x12442ca481f8ea2)) (q (w 0x208e23584db1043 0x209625883f30959 0x209e26f842709b5 0x20a606083470285) (w 0x166a415c0df02d9 0xa5c175482d8542 0x17c43aa85ca905f 0xd02418c59f0eab)))) (q (q (q (w 0x1e56096882b0f2a 0x202626d880909ad 0x20ae15f85910b7d 0x20ce2a2833b0b19) (w 0xe241ac5570a7d 0x78441bc01b07ee 0xafc164834c83c3 0xe74096816c9073)) (q (w 0x1ce42f987369077 0x28c00b8038907b 0x15942a6483f814e 0x210615085968acb) (w 0x16a421c4150aa5 0x83440a484580be 0x17c436c8688908f 0x17c2424c49f0db3))) (q (q (w 0xc74177484b8da6 0x1b2c369484d836a 0x1774364c5f10d92 0x19ee33d83c48da7) (w 0x177a427c02b0235 0x1e7c34d48518d8e 0x194c2f1469b8be2 0x1a2634886888ca7)) (q (w 0x1a4607683a11091 0xd0c3cfc6110db5 0xf8c25448538be2 0x1966339865890ab) (w 0x19ce2f882db0db6 0x215e25480250959 0x215242cc65905bd 0x8c0e2485590ae))))) (q (q (q (q (w 0x135a42dc2e905d6 0x5b242ec4330852 0x1b442f8485f81da 0x2186291850a8da3) (w 0xba2431c1db05dd 0x2fc17548658632 0x21a60db851a90cf 0xa642cb486b8a62)) (q (w 0x9c1f0486d8b6a 0x21c628c886f8a36 0x1d7628c875d0a3d 0x135a1e2c6790789) (w 0xafc2e14679881e 0x137a439c5950b36 0x1e7c2f848758282 0x1b5e36b85f08f3f))) (q (q (w 0x125a43bc0ed05b5 0x1e7c19f449781a2 0x19ae33583ae8f3f 0x5ba43cc373069d) (w 0xbf41d9487b80f6 0x1ed605b87b485fb 0x1eea407c491101d 0x3dc42647bb81ea)) (q (w 0x1e061c88780909b 0x1e5242fc3a110bd 0x18140014795873a 0x181e30380028c0b) (w 0xa2ffc5ff0005 0x180c00146018c02 0x180e31381908007 0x642313c62b0321)))) (q (q (q (w 0x18f411141918c5a 0xade32882b68447 0x88a2f8c6db0be1 0x1afc15b42238d96) (w 0x18ae3618692856f 0x18da316c6c30c61 0x1b142ff46318d86 0x180635c86008bff)) (q (w 0xa313c6b90c4d 0x1a3c30a40038d52 0x181634786048c2b 0x186a1e2c68f0789) (w 0x1994303461b8cca 0x18de243882a8c0f 0x1e5231ec39b0f95 0x12d41e2465182ee))) (q (q (w 0xb8c3c64665896e 0x177c1d385c88d1f 0x1f0c3d386bb0aee 0x1a4e36b884b0c26) (w 0x1e5a354c35b075d 0x15410943eb87d6 0xd3c11382128d73 0x2406186bf86a6)) (q (w 0x1b1630986668d87 0x193a365c6d10af1 0x1214410464f8c0a 0x165c243859a8db7) (w 0x1f2e3d7816e8f2b 0xf461ea83d10ce9 0x1a12410c6c50765 0x1f2c221482b8c0e))))))) (q (q (q (q (q (q (w 0x21f60f787968f97 0x12c2365c5570d95 0x183c0b6487f87be 0x19c41d748818ee2) (w 0x2216115856e9107 0x1dd2443c01f0015 0x157c3cb47758506 0x1e9c2ef48898ac2)) (q (w 0x223636885749117 0x18361d9860d0af5 0x125a447c0210961 0x177224bc5b708ce) (w 0x13dc2c445b78aae 0x1de61ef87789123 0x1532449c50110e5 0x16e42cb48958a02))) (q (q (w 0x22661418890912f 0x12c244dc3810331 0x27a44ec3df01f2 0x3fc43f489f8856) (w 0x108c20d853e90ff 0x108e304869e8837 0x1ffa34fc59f0b6d 0x105426e48a18276)) (q (w 0x16742cb48a38282 0x147c1fa851a914b 0xdd61ba8350914f 0x12ba454c13d069d) (w 0xaec15448ab87be 0xd42456c35306a2 0x22c610688af8272 0x22ce26e80c308e9)))) (q (q (q (w 0x136c2cc81270f39 0xd7436287908f3b 0x1b0e06286c28d8b 0x2224185826b0759) (w 0x178c2f085a90b4e 0xdc410283508617 0x112c2af8574916b 0x22e620384dc916f)) (q (w 0xba245dc41709b9 0x13dc45248bd8542 0x49405980d4914b 0x13ac1e648bf8246) (w 0x10cc44248c189de 0x7e2442c54d0aa6 0x70a313c6270c72 0x18e628d8519004e))) (q (q (w 0xbc417782b90555 0x117c07284a09187 0x130c25f83cc918b 0x232607f88aa918f) (w 0x232e28c83f310e1 0x233626584c90799 0x1c16245842d0e09 0xeba459c8b309ad)) (q (w 0x4dc26d48cf86ba 0x234e1ae879091a3 0xaa22b2c40f0ac9 0x23561a683510182) (w 0x161e36a86b30b0d 0x48a46bc2c90b81 0x1acc36a48d98062 0xa84102834c91b7))))) (q (q (q (q (w 0x237e239859a91bb 0x238607b81c105dd 0xd3a471c42d0799 0xa742cc48e58542) (w 0x19c04e48e78b6a 0x23ae150885a91d3 0x1372476c22b041d 0x18dc2f748ef9182)) (q (w 0x33606680c68c6f 0x1822478c59f0bc1 0x5c2479c26904d6 0xabc32548f581da) (w 0xf1435a85aa855f 0x23de21388028d6b 0x12b2423c141108d 0x165247cc47101fa))) (q (q (w 0x4fc26f48fb8b66 0x11c425648fd88e6 0xf1c1e584cc91ff 0x240615d82a6899b) (w 0x1512481c2a506a5 0x11cc468490583ee 0x14641ff875c91a3 0x24263bf834e920f)) (q (w 0xd02485c28305d1 0x13dc286490d8c22 0xffc0ef8538921f 0x16a42d388889223) (w 0x10ae21580709227 0x17223aec5010eb9 0x2fc00549158c46 0x6fc28149178046)))) (q (q (q (w 0x7ea48cc20904ae 0x1c520fdc6030c62 0x8241a9491b861a 0x247e02a800a923b) (w 0x2222490c5010aa5 0x234a491c5290a56 0x4c430346538ca6 0xd9c1d748d3825e)) (q (w 0xad42f04925860e 0x180a1b3c367075e 0xd4a12ec25d04c2 0xd42130c3510576) (w 0x120c2ca4927827a 0x23c12b4929891a 0x24b610483509257 0x962497c5011251))) (q (q (w 0x135a3f2c2570fca 0x146a498c4dd0186 0xa741a649338366 0x24de152834e926b) (w 0x27c05181dd106d 0x24e61c1889a906f 0x24bc46583ff0799 0x16d42cb493b8a02)) (q (w 0x84257493d853a 0x25060d98250927f 0x250e1a880c10699 0x251619183270331) (w 0xd8c31e86630ff5 0x25260cd8246928f 0x25224a5c59d0bad 0x7cc31f49498c92)))))) (q (q (q (q (q (w 0x20d439c463f9002 0xf3424584da929b 0x254615d838e929f 0x2f40054953845a) (w 0x137424288e292ab 0xafc15348e389be 0x177a4abc59b0b2a 0xfcc1f149598aba)) (q (w 0x11bc1f1c4b1095a 0x2576236859a92b7 0x11b42ca82bf0b35 0x258610e87da92bf) (w 0x11b44af82a70b35 0x259610388ac92c7 0xbba4a7c827129d 0x7640e14967837a))) (q (q (w 0xaa24b4c5190a3e 0x25ae1a8835306de 0x15324b6c4330add 0x150a476c55311da) (w 0xffc28e46a18d42 0x25c61ec83cc92df 0x162a4b9c2670dc1 0x1924121458b8d62)) (q (w 0x25de14682d892eb 0x12ba17ec26505f9 0x235a4bcc3ff07ea 0x8cc2b745eb8bd6) (w 0x85e028821691af 0x25ee00f80210a3d 0x253a4bec59f0b91 0x253e25884ad07b2)))) (q (q (q (w 0x12ba4bfc5210aed 0x25e429b498187b2 0x260e27884dc92f3 0x13724c2c0250a3d) (w 0x261e43a8475090a 0x90c19e819b1215 0x11d2485c6490c22 0x6943984989890a)) (q (w 0x263605f85989317 0xe64142835f0679 0x263e2ab85de8733 0x154a2d8c5b11081) (w 0x1112214c54f0852 0x113c2bd499187a6 0x265604587bc9327 0x12724c5c98b0e1d))) (q (q (w 0x11b42ca499781da 0x153c46b83509333 0x1fe42f848d78852 0x6624cdc35d0ff3) (w 0x1c3a4cec27304de 0x13c048499f8742 0x94402788869343 0xe74384488784aa)) (q (w 0x250c44349a38742 0x4fc44349a586a2 0x26a60fe8198934f 0xbc24d5c3970e49) (w 0x1e0a4d6c1bb01ee 0xf823c1c5970f2a 0xfdc28e49af914e 0x140428f49b18806))))) (q (q (q (q (w 0x26d6280851a9367 0x9424dbc2c10699 0x147a4dcc1db03aa 0xbc08e49bb879e) (w 0x96410087e4937b 0x159e2b3854e937f 0x1abc1a849c18402 0xae44db46af83fa)) (q (w 0x182434b84fc936f 0x271623883e29387 0x105e26f8827082d 0xd4a4e3c1bb05e1) (w 0x13e438849c98552 0x29421880729397 0x14c3ff49cd813a 0x137c062834e939f))) (q (q (w 0x6fc12b49d1827e 0x6c449549d392f6 0x275e047824e93ab 0x95a4ecc2750362) (w 0xfaa4edc01d0046 0x87c0e882b3083e 0x15dc2ef85dd0aea 0xfae09d84dc843f)) (q (w 0x1642a645dd882a 0xf1c22c49dd8a9e 0x1541a7445788ae 0x95c028821488b3) (w 0x7540c989b9042b 0x148c2bb49df83b6 0x278e019811c93c3 0xdfc49349e58316)))) (q (q (q (w 0x50e02b814293cf 0x223246dc8db0b11 0xffc29c488d8aae 0x17562ea81e313d3) (w 0x1d3a4f5c1f30a81 0x146a4f6c3ff07e6 0x191c12349ef8a62 0x27ce2e982ee93e3)) (q (w 0xbbc174808f12a9 0x1d6436b49f584ae 0xfec29c475989f2 0x27de25c86f487f7) (w 0x27ee39789f98e6e 0x27f625483f510a9 0xaaa4ffc05104a1 0x280617782e9017a))) (q (q (w 0x95a4ffc9ff04ad 0x136a0ecc1df03b2 0x1d6c3a94a0389c2 0x281e0678124940b) (w 0x10aa2f5c4910bd5 0x604392442b809a 0x27de4fb872e8303 0x125a4e3c0ff138d)) (q (w 0xe4c17e44978982 0x1b161c886c485fb 0x242a1c8c3911335 0x1404a439b8736) (w 0x13cc24b40938126 0x125e1d088f4812b 0x165a47ac00912c9 0x223a485c7950b86)))))))) (q (q (q (q (q (q (q (w 0x6ec461488f803a 0x1d3c280886e9187 0x259627c850c90df 0x266e18c83130331) (w 0x71615580070389 0x282639685570a81 0x282e28d88a70a71 0x141205fc0bf0b35)) (q (w 0x1641074a0d8b26 0x83a507c54f0a9a 0x1eb444a8059044a 0x108e211852c9423) (w 0x141a296c44f0dc9 0xa641744a138532 0x153c214856e942b 0x1cec2918740942f))) (q (q (w 0x26be4d7851e9433 0x286e283859309bd 0x66250ec2091349 0xd3a50fc37106de) (w 0x1ae41a74a218176 0xdbc0cb87bf0d73 0x289607d82ea9447 0x140a513c2a10f05)) (q (w 0x22f4514c90b036e 0x940814a2b8542 0x114e2298888945b 0x23ae47581d31179) (w 0x1702517c2950331 0x148c2e44487890e 0x28ce1df89a49463 0x215a493c373124d)))) (q (q (q (w 0x4a43034a3588da 0x4f426e41298256 0x28de0a083528257 0xd4251cc41510e9) (w 0x28ee1a98a2f06f6 0x28f613c827b145d 0xa8445e802305d5 0x6d451782ea947f)) (q (w 0xfcc4014a418046 0x133a401c4ad0962 0x113c40044cf87e6 0x7c00e82ee9487) (w 0x291e02984dc948b 0x170615082950b81 0x153a524c1bb04b1 0xbaa525ca17045e))) (q (q (w 0x6f41744a4d81fa 0xbbc0db8a2e949f 0x6dc4d74a5185d6 0x295636488f094a7) (w 0x250252bc4490889 0x12dc2e34a5984e6 0xb6a52dc8891246 0x26e40cc4a5d851a)) (q (w 0xde41a74a5f936e 0x15402c87fe94c3 0x29960fe894294c7 0xba2533c3190331) (w 0x1a843bd4297852e 0x1982350c39d03e6 0x1bca330c39d03e6 0x1952379c0ed01ba))))) (q (q (q (q (w 0x7cc3894655834a 0x1240384a698e12 0x25da024c16302be 0x37c3864071873a) (w 0x1b92379c6f30dde 0x191c221417d82fa 0xa0c42d4647848a 0x25d64ba85f08e1b)) (q (w 0x11b4413880309b5 0xfd41ff879892ef 0xfc41fc879887eb 0x1e6428989fc87e3) (w 0xfd41e688f70db6 0x11b426d88270ffe 0x27f61ce86d687eb 0xf4c535c08b088d))) (q (q (w 0x29be07682dc94db 0x91c121803f12c1 0x1e7e1ce879e94e3 0xd4a539c9550959) (w 0x5041068553141a 0xa7444b4a0d90ea 0x159e102856694eb 0x11cc1a9854b1059)) (q (w 0x210253bc13f11fa 0x299a2e7ca270b9e 0x299e1da831311ba 0xec253cc08b02dd) (w 0x22c1234a7b84ca 0x29fe14582de94fb 0x2a06151898d05d5 0x15ba4c6c9551319)))) (q (q (q (w 0xad40c84a83886e 0x3e40054a85839e 0x28840054a8781ea 0x1c4c0d2873a9443) (w 0x9f2544c2470ef6 0x155c4f5427d83b6 0x2a3617f88209517 0x2a3e1a682e104a1)) (q (w 0x2a461b882030ed9 0x1722549c19b1415 0x8cc4d2475b8eb6 0x8242a78a171496) (w 0x2a5e47986b6952b 0x16aa54cc2a511bd 0x20e254bc2b5152e 0x22f44858917041a))) (q (q (w 0x2104150882d0ed2 0x15f45004839944e 0x289e34a84fc9083 0x276c54dc9ff0015) (w 0xd3a54ec967037a 0xba254fc1350536 0x2a7654e8967017a 0x6f450581df03c6)) (q (w 0x4c0d54aa18d16 0x146c0ec8a0a9547 0x2a9e23987f2954b 0x95234dc69b0a19) (w 0x2aae3f88aa98416 0x229c28f897b07c1 0x27d64ff89f4955b 0x15020ffc08d03fd)))))) (q (q (q (q (q (w 0x66c53e4aaf8d46 0x2ac629c887094fb 0x19a2506c4151419 0x6ec12b488b9116) (w 0xee45194ab3948a 0x2ad609885fa9467 0x27f24f7c1b313dd 0x17c255bc557155e)) (q (w 0x1d412b490d921a 0x2aee07485fa9573 0x16ba129c1e904a5 0x18b430145af88f6) (w 0x2afe4fd8754957b 0x28c23fac39d0fe9 0x189443d4ac18b3a 0x2b1613286c49587))) (q (q (w 0x2b1e181819d05b1 0x2b26124816b05bd 0x22964f588a50bbd 0x180c55ac12f1569) (w 0xd840d1819d1597 0x214c19e83991592 0x17c430886590c92 0x38c55d4acd873a)) (q (w 0x2b3e27f850c9577 0x7c40d1819d0fb1 0x7cc3fc4ad183d6 0x18ac27d47f9873a) (w 0x16bc2c64ad38c06 0x18ac35b84fb0b12 0x16222d7c6030c12 0x1a540c884fb0b46)))) (q (q (q (w 0x146c2aa897e95ab 0x21403f860492ff 0x2b5e0f5824280ff 0x15423b9c7730489) (w 0xcf256cc225045e 0x2b41574adb83e6 0xabe1ce8341067a 0x21a254ec1bd1539)) (q (w 0xcc090486983c6 0xbb60cd82ec95bb 0x17242e6847f0b59 0x212c3fb854488ff) (w 0xaec16082e88b5b 0x2b861ce861295bf 0x280246fc2a311bd 0x35c1774ae3835e))) (q (q (w 0x281a572c1710336 0xbfc37d4ae7862a 0xa4e32782928df7 0x193e1bb837b0331) (w 0x1472457c207115d 0x4f451d4ae9879e 0xd4c113838e95d7 0x18640994aed869e)) (q (w 0x186c34246198c02 0x4ce05784630266 0x8fc30dc2570e0d 0x8fe12d80750336) (w 0x1542149c0ad0525 0xf4c28845698ad2 0x2bc617a860295df 0x1c1a579c2050ad1))))) (q (q (q (q (w 0x14c428e4af5932a 0x124624885c095ef 0x1bba57cc5350799 0x1bc2377c7eb1236) (w 0x5c23f5c7eb0ffa 0x246e06f87fd8116 0x15ea57dc2650d9d 0x6943d046d18da2)) (q (w 0x2bf60dc88a68f43 0x201a35cc6b90699 0x15422a4c0590a92 0x12543da4807882a) (w 0x25264a482ee95ff 0x27c60d289f11321 0x1ef42f880d71291 0x2c060db8a009293))) (q (q (w 0x272581c20306a1 0x96c0514b058062 0x2c26522800a960f 0x2c2e27580d102b9) (w 0x2362586c0cf0235 0x185c07848d9863a 0xc5414c8a2481e3 0x2c3e1f686b48c2f)) (q (w 0x2a588c2651519 0x2c5609c8b13826a 0x48a58bc31d0331 0x17c04f4b198046) (w 0x294e2808a529637 0x1e7a4ddc4f71375 0xc408d4b1d851a 0x10d621a809e963f)))) (q (q (q (w 0x1c02590c29d069d 0x34408f46fb8df6 0x8c40ae4b238992 0x1f3c1074b258716) (w 0x2ca62178236964f 0xc42595c32f0245 0x2ad40b943118c52 0x19d622e86748c53)) (q (w 0x2592596c2250331 0x70c5054b2f834a 0x2cce3b1816e9663 0x1b94296807d0c7d) (w 0x6540cb827e8c7f 0x1bfc096887a966b 0x115243dc175030e 0x28c04e84250066))) (q (q (w 0x2ce60bc86fe966f 0x28b259dc4150015 0x2b941234a2d817a 0x2cf61708a0a95cb) (w 0x34a59fcadf1401 0x2d060ad81610926 0xba417581c10205 0x9e41e04b4390b6)) (q (w 0x15e25a3c189168b 0x20e25a4c57b1246 0x744094b4b8a02 0xba4516851e969b) (w 0x28b60db850105de 0x137426f85931109 0x6545808504969f 0x12c401383e296a3))))))) (q (q (q (q (q (q (w 0x24a44394b5385de 0x2d1e1c18b4696ab 0x1e2a5abc5170961 0x1004257478b8f92) (w 0x21920f0c03903c2 0x2a200c1951452 0x2a514c0fd01fe 0x145c0e084b108e2)) (q (w 0x6645488a291026 0x3140608a029523 0x2c060ca8b009407 0x2a511c2951445) (w 0xa543df836f08b2 0x8143f6800a88b3 0x6241e047bf916a 0x184c3ea47ed86e6))) (q (q (w 0x12b426784b08fab 0x2d6629187d4899f 0x57a155c2bf0555 0x2cf43c142bf8312) (w 0x2d6e12f8190967b 0xd3417580bb123d 0x185c558491f869e 0x14042b78199078e)) (q (w 0x17c09d815a8c2f 0x8cc11783c09563 0x140400589dd0c2e 0x2a4a30bc8e10ec2) (w 0x7cc55b897509ee 0x1fdc14188a49527 0x184c42587f90d8e 0x2d761c683c0914b)))) (q (q (q (w 0xbba417c0f3105d 0x6dc5298b5f81f6 0x294e2fb88e10c2e 0xf0413f82251495) (w 0xa640cc427f9272 0x1e2c04e4b6190b6 0x2c3e7805f014e 0x2d84426803104f6)) (q (w 0x1e2e5a3818b0ec2 0x6540c9827b16b9 0x10545848b3696bb 0x28023e3c2310f8e) (w 0x56a0e2c85b038a 0x285c107804b00aa 0x285a107c381019e 0x714018827b164e))) (q (q (w 0x14140c58b47041e 0x83e11c8b60838b 0x1b4a4c7c59f131d 0x1e44a44b098aae) (w 0x18bc0118a20964f 0x2d1c51e8a5105d2 0x205a510c3730782 0x2a59bc2030272)) (q (w 0x77c28d48b19162 0x4e40054b63836e 0xf040cc8225102e 0x2d8c11c8a2306e6) (w 0x61c1e088b10a0e 0x22c618d87c106e6 0x2d961b981870781 0x2d125b3c20d0015))))) (q (q (q (q (w 0x23844584b4586e2 0x167c50248b18636 0x2cf62808b3c96d3 0x27405183fd0071) (w 0x8d611a8a828073 0x2a7a1fec2390db9 0x9c40ff46dd86ee 0xcfe1ce833e83ff)) (q (w 0xd0a1a0c39d0681 0xe7419e4343873a 0x1dee1ce877a867b 0x263253bc2a514ed) (w 0xe7c3d0498d800e 0x2a0e1cf8b108f43 0x2a22429c39d10a5 0xe7c32a4a89873a))) (q (q (w 0x2a361c98a8c8cab 0x21ea486c39d1219 0x654515487b873a 0x18fe1ce863e9457) (w 0x2b223cec39d0f39 0xe8c5994a9f8746 0x2c4628085949593 0x2972537c3a114dd)) (q (w 0xe543b74a5d873a 0x2b1e1cf8ac68edf 0x2b6a43bc3a110ed 0xe8c48d4adb873a) (w 0x26561d189949237 0x22ea4f8c39f13e1 0x105c23a84850796 0x8ae1158198890b)))) (q (q (q (w 0x177a45dc5570e65 0x1e9c27185c71246 0x212c52a83090d7a 0xe741b188310daa) (w 0xc3c2294b338b3e 0x15dc2bd85a90b4e 0x2b92229c5c70b9a 0x8e4372874700f2)) (q (w 0x5d418d818b15cb 0x1d8c48d86f496d7 0x1d8c5b5891b8be2 0x5d436b85f10f36) (w 0x177a5b6c3a30e5e 0x2dbe2ab869f0296 0x1c6a5b8c13d10f1 0xbac0b782a1025a))) (q (q (w 0x1ef43b880d70c1e 0x135c151814296e7 0x2b925bac59b09b6 0x1b5c3b8879b0c1e) (w 0x99c3744b778746 0x288437f4b7983e6 0xbcc0be81770e96 0x1bd455f891b0b8e)) (q (w 0x1aec397873713f6 0x1d2c4c94b7b8c26 0x1bfc0f489269327 0x2ddc03c8179048a) (w 0x1e6c11c86e50e8e 0x11625bec3a30dae 0x664174885b0382 0x2a22cc27b147a)))))) (q (q (q (q (q (w 0x155c42687331146 0x29542ef819909c2 0x11641e0835506de 0x1f043638b7d168a) (w 0x167c5bd86130636 0x8e439b87350e72 0x20ea22cc3a316da 0x107c5a44a3d82ee)) (q (w 0x1b4c1e0867704b6 0x11740cc8a5b0702 0x14a424e8b471602 0xc2418786ff0e96) (w 0x171c06f817d05e6 0x1bd448d8abf1666 0x184c35d86ab13f6 0x167c38d86d50d0e))) (q (q (w 0xf0248dc7350e6e 0x280455fcb350702 0x5e412386ff0336 0x1b943a38ae500f2) (w 0x238400541798472 0xa0c2a8885b082a 0x1e7c2aa81e90e66 0x4b42ef839b0c7a)) (q (w 0x46a31ec23906c6 0x4ec04d800b01ee 0x147204dc15f02c6 0x7141f9891105ca) (w 0x1ccc1668ae70236 0x230434f85bd0066 0x33c04d84e109d6 0x664417863d0dfe)))) (q (q (q (w 0xf0412d827904f6 0x1ce42cf871b0472 0x26e18d87350e6e 0x7160c98b51141d) (w 0x105447080f30015 0xa0c2a8885b05d6 0x4b4486879f03d2 0x1ccc0e289390dfe)) (q (w 0xd542ef85550aae 0x246c18d81790136 0x1cd439c871b0b3e 0x1e6c307872f0e6e) (w 0x1dc42f886c70cbe 0x8e4309884b0dae 0x17dc22c83a316da 0x2ba43a5409b8bea))) (q (q (w 0x27ec37a8453093e 0x2cec5a741c58e6e 0x5cc3bd81270e66 0x183c0e2884d00f2) (w 0x1f0c3cd86bb0d0e 0x27f430986d50ee2 0x1c6c15180d7073a 0x1b9445e886505de)) (q (w 0x9ec0ef81d30e72 0xc641e0872f04b6 0x1cca0e2c09b16da 0x11443cb44598c7e) (w 0x270a228c52b0a52 0x155c54587870f0a 0x219622789908c7b 0x8944758b4b0425))))) (q (q (q (q (w 0xe8c42548eb8776 0x1ccc2ab85410fee 0xf042e78a6709ee 0x1db431781e911d6) (w 0x173e39c82390542 0x2a4c475c9e10e61 0x1f0c1ce87370aae 0x2fc5a1491b93fa)) (q (w 0xa6430b850105d6 0x2fe1dd819916c2 0x8bc3728a111325 0x246c39980bf04f2) (w 0x1f0c5b6823904b6 0x26c39c871b13fa 0x185e31e8732817f 0x1f543a58523167a))) (q (q (w 0xc6c4cd89fb0432 0x1b1c05f83c105e6 0x27f430987c30d46 0x1ce42e7871b073a) (w 0x26c2be8b6d0e6e 0x185c39b40bf838a 0x27dc3a587d4838b 0xdbc51581988b9f)) (q (w 0x229230bc3b506e2 0x155c30b871b073a 0x185e39c83550e66 0x1cc43a584f70d35) (w 0x2d2c41c83a30336 0xf4c430463d917a 0x285c27b85010e62 0x1d5c39b839b03d2)))) (q (q (q (w 0x180a41cc19313fa 0xc241eb823d0c52 0x1cc42e7849f055e 0x27dc37a8a2d01be) (w 0x1a1c39b857d059e 0x183c425865f0daa 0x97c0e5839d0ee2 0x72c529878a8397)) (q (w 0x64c1c688390e8e 0xd545b68239032a 0x1c6c1ce85f10e5e 0x2fc1da86170c7a) (w 0xf9441f41cb8136 0xc3c48984490dca 0x2784502857b08a6 0x1cc43a585cf0462))) (q (q (w 0x1aec4fe87c316c2 0x27dc38d839d0c26 0x285a118c6f50e6e 0x14043d6823d8466) (w 0x15ec3e3852c87af 0x2d843a582310546 0xe6c0f483d710b6 0x1f0c2f883550472)) (q (w 0x1c6c1ce873913fa 0x153c11d890e8463 0x173c1138233055e 0x8e45b087310e96) (w 0x1cdc1aa857d059e 0x1c6c1ce884b0cbe 0x19421cdc25f04c6 0x1bd41cd83d703d2))))))))) (q (q (q (q (q (q (q (q (w 0x27f43ab872f06aa 0x1f1c5b0439b8e36 0x1d1c1cd876114a6 0x72c49c86ff0462) (w 0xed41db86170c7a 0x2fc04d8b6d0472 0x6bc3d4409b8bea 0x72e14f800a817f)) (q (w 0x1cc2118c1bd1415 0xe6e39c873516d2 0x5c21ebcb390dc9 0x1cca229c6c10ec6) (w 0x18a639a8739131e 0x1bfa31ec6130d8e 0x1d2c3ad465182ee 0x1cd439b87390b3e))) (q (q (w 0x140c511890a8d83 0x16744cc475b8542 0x1e2e30986bb0b92 0x1ea637f808b16e5) (w 0x182434a819f159d 0x17242d4867b078a 0x1f0c3ab86bb116e 0x27f430984bd0976)) (q (w 0x1bd43a58b590432 0x2b8a0cfc7310332 0x222410f47c7832a 0xc3c18484bd0976) (w 0x1d1c59386e48613 0x1822187c1750312 0x19ec3c3862906da 0x12ec27286ab0d8e)))) (q (q (q (w 0x8645848613097a 0x6642ab859f1062 0x1ccc37f87350dea 0x1c6c1b1863c86db) (w 0x2c0225dc7390dfe 0x11b426b44bd8632 0x1984270840709cb 0xd8c0968557128e)) (q (w 0x18a637f871b0e66 0x18f61b1812d067d 0x2b52314c6290e71 0x7ac19d852b0c0a) (w 0x9140b785c903e2 0xbcc06d80d90ef6 0x19243b186bb0d62 0x184c42589490f7a))) (q (q (w 0x1dea06cc59f0be2 0x5f406c47878c92 0x1c6c37a87350e8e 0x116438d40d98e0e) (w 0x2dd436d887288b3 0xc643e3483988da 0x1cdc3a5878a90b7 0x7a419e478b8a06)) (q (w 0x854128488986aa 0xf3c0cd87b2842b 0x3ec18d84af05de 0x244e04d8706914b) (w 0x62c184c3090de9 0x1b5c5bb87a70f86 0x1d2c2cf839b1096 0xe8c39a87370d82))))) (q (q (q (q (w 0x1c1c1de81750bea 0x29e248dc5f50e72 0x183c2cf873316de 0x1cdc42587a70ee2) (w 0x29345b349498e6a 0x116c141887f069a 0x212c35885870b12 0x5bc06d812890ff)) (q (w 0x13ec34b808b132a 0x1bd44a4853b10fe 0x6240c5860f0dfe 0x167c1d18b770ee2) (w 0x17d439c87350e6e 0x14241de83b902ea 0x36e38389131236 0xd3c31780bb0015))) (q (q (w 0x36c1508769147e 0xc2206dc3b9077a 0x1a643e18129914a 0x1b5436b84b30f4e) (w 0xe8c360839b1096 0x1cd439b874b0b3e 0x1ce438385f50e62 0x2dda184c9130bea)) (q (w 0x5dc4ca487f87ae 0x294406b80fb0dea 0x229637f887f168a 0x288437a817d16ed) (w 0x1efa452c8a51162 0x8144a1834d1132 0x2c54170834e8f7f 0x1efc283836d0a36)))) (q (q (q (w 0x66425985211192 0xc641da85cb0b92 0x229417983130636 0x212c36a86b10d7a) (w 0x1cd439b859f0746 0x244c06d85f50e72 0x28a206dc7070612 0x1d6c5338769141a)) (q (w 0xb8648980db0bea 0x10045118a911215 0xa8448982e11696 0x18f206dc5f501b6) (w 0x1bd437f8a3d0eea 0xef45bb8b6b0312 0x183c4fe879b02ea 0xe742f886110ee2))) (q (q (w 0x17d439c87070e36 0xbcc51482ea85c3 0x248c2a885c9082a 0xa24271855503d2) (w 0x29542ef83410506 0x12ec1b1812d0c7a 0x17c4308859f0dfe 0x1b5435e884b0f4e)) (q (w 0xa2638d839d0e6a 0x66c19d88911415 0x22c1238173048a 0xd0639a839d01ae) (w 0x96c1a08a7d05dd 0x2d1c0cc83810782 0x27f43cd859f02f2 0x212c35887710c1e)))))) (q (q (q (q (q (w 0x1c6c1ce87370e6a 0x1e406c4179897a 0x1c6c1ce87070dca 0x5cc0938b4081b3) (w 0x29a1a0c0d701fa 0x12bc0f083cf14ae 0x19c01c80750682 0x66425988c901b2)) (q (w 0xeec18d83b50eaa 0xa240bc82f30626 0xc2428484bd05c2 0x27f43b886810c1e) (w 0x1cdc04d87350b3e 0x36c383871b073a 0x1ea206cc5f50e72 0x3640ba83bd061e))) (q (q (w 0x36c383871b073a 0x18f45ae870c82f3 0x17c430886ff10fe 0x1c1c39c871b073a) (w 0x66c5af86f48513 0x2ddc03c824702fa 0xf02170c6e50e8e 0x17d430b820f04f6)) (q (w 0x49c59d87fe841f 0x2740eb82e88613 0x5cc19f80750506 0x3f4005805f0612) (w 0xc3e1ce80d701fe 0xa0c15183090f3d 0xc3c17782eb036a 0x2d8413d83c106aa)))) (q (q (q (w 0xa241708b47041e 0x1dc430789fd0f36 0x1c6c1ce85f10c22 0x2182107c7070bea) (w 0x14ec0cf4289879e 0xc4c18d83190f16 0x26c0bc820f05e6 0x1c1c38d839d0e6e)) (q (w 0x15f42fa873901b6 0x140441c419f81b2 0x3640cf85f50c52 0x83e06d87070136) (w 0x66c4ee87c312fd 0x5c43dc800b0c42 0xb8606b80ff01fa 0x1ff2184c74708b1))) (q (q (w 0x185402e430f873a 0x97c1118695083a 0x150c0e284fd06c2 0x1fdc3d387c31516) (w 0x7cc2ab861f0c42 0x22c0b9405d8e66 0x2c1a111c39d038b 0x14c46086a107e2)) (q (w 0x11b43ff84db080e 0xc3c111812702ce 0xc2404c805f00ba 0x3fc07e800b0076) (w 0x15f438d870701ae 0x1ccc2ab81450a12 0x2d1c3a3863e8077 0xbac0db82990332))))) (q (q (q (q (w 0x1c1c399803b05de 0x1e4170403b8e36 0x176372874702fa 0x1f241e388370eb9) (w 0x8d402e8b470ade 0x3f400587f113ba 0x1bd428085f501fe 0x6645a3827e80bb)) (q (w 0xbbc17581b70532 0xec2808a5300ba 0x1c6c1ce8739041e 0x26c0cf80d902f2) (w 0xee06d87070bea 0x2c01c804f1681 0xc6c18980ff01fa 0x10bc2b5405d8632))) (q (q (w 0xe40538217046e 0x175428e403983c2 0xe446481c107be 0x18a4184806700ba) (w 0xc644cd8b3d076a 0x5e401d83bb0636 0x1c1c04d80d9033e 0xe62fa873901b6)) (q (w 0x28cc01dc2070015 0x1761df83bd1566 0x266174824b0699 0xc641da89a9151d) (w 0x26204dc3130776 0x2661378273145e 0x2acc02e829f123d 0xbba02ec0990782)))) (q (q (q (w 0x6bc4ff82e912aa 0x1741db8a1f1566 0x95202ec0390136 0xa8c526409980b2) (w 0x95444389ce8137 0x23455440d994c6 0x20bc3b5800a81b7 0x27742a782010332)) (q (w 0x87c2aa85570e66 0x1b042cf89fb096a 0x216c28287350736 0x184c36386ab0e96) (w 0x17d439c871b073a 0x15ea0bcc72f0e6e 0xf4c3d9419f8a5a 0x96c4ff81e18336))) (q (q (w 0x83e398800b033e 0x1d842ce89fb1409 0x7844fa42179502 0x1cbc398820f04ee) (w 0x6ec50a899c83c3 0x5e410b81e11566 0x184c355874b0072 0x1cc41ce86d50d32)) (q (w 0x5e602e871b0e6e 0x1b042cf84b30251 0x1aac3a587350736 0x1b5434c86130d8e) (w 0x1c6c39b8731073a 0x4a62fa873900ba 0x2aac399852d1119 0x27fc0cd850d09ee))))))) (q (q (q (q (q (q (w 0x3620cfc19f04b6 0x1ce4005819f04ee 0x1a6430986ab0bea 0xa644ce419f8daa) (w 0x26c0cf89c71566 0x1d2c1ce81790252 0x17401c871b0e62 0xe742cf88da8137)) (q (w 0x1ce438d87370e6a 0xa0c27b899d0532 0x6f41748aa1153a 0x17401c85f50136) (w 0x166424684ce8137 0x11c447c82a301fa 0x5e607e895a8253 0x6ec4ed893f04ad))) (q (q (w 0x173c2598129033e 0x1cc43a58b590d82 0xc6c1dd82f30072 0xe742fa87370136) (w 0x1cca094c05d0e36 0x13dc0f48201156e 0x4a40de823104a2 0xc6439c871b0332)) (q (w 0x17404d83130776 0x92201cc5f50072 0x81c51b405d8116 0x4a60e5834e8137) (w 0x67e06581850235 0x56a0f0c20b1085 0xa7c1a9420f830a 0x13c426d42178412)))) (q (q (q (w 0x47c3f0811a843f 0x88e07e8976823f 0x2a11bc13f0015 0x292c5554217842e) (w 0x244c3427f8416 0x4a6094835100b2 0x192a170c0c510cd 0x30c2cd43098436)) (q (w 0x117c33a40c38182 0x240a08986861f 0xc6625384de8627 0x47218dc41109ad) (w 0x50426e43418912 0x11bc3f9436d8822 0xc6e18d88088737 0x135a200c2650aed))) (q (q (w 0x2c0220ec809082a 0xd8c3fa445990d2 0x12f64b887988977 0x47409182c301a9) (w 0x138e3f5870a899f 0x15ae010801d095d 0x233a0bec17d0de9 0x5dc37845cb873a)) (q (w 0x5fc37641778dfa 0x1bd40c186e48b9f 0x69432282488307 0x185e05e868e8c2b) (w 0x207a2e7c17b0b9d 0x5ec37f461f87b6 0x3d408e46298e4a 0x9941d6463f8196))))) (q (q (q (q (w 0x60e0c187248c97 0x19d6153878d140d 0x29ea0bbc5cf02ed 0xa744d445cf872a) (w 0x1a8645789088d1f 0x1a3e1a8868f069d 0x84a360c1bf1255 0x1df2376c05f00ce)) (q (w 0x6cc57b46fd87be 0xf7c0df851e8e1b 0x22bc58986a08a3f 0x1d6e45d87388d43) (w 0xebc12d83551349 0xdf446e475d8766 0x271c07e800a8ed3 0x7412c476b85e2))) (q (q (w 0x1e2e14f82e50016 0x1c1a3c6c01d1491 0x7c0e347a984aa 0x1f2603d81708f7f) (w 0x1c1a3f0c05f02b9 0xbcc12d87eb953a 0x1fc61d885cf075e 0x9444d782010a0d)) (q (w 0x11123f9c2710d82 0x109422a481f8116 0x20e627087fa906f 0x40a3b9c77302e1) (w 0x2582421c0050012 0x2a40208013039e 0x5c40b78247048a 0xec415987630c92)))) (q (q (q (w 0xeb2009c6710766 0x18140c882f506ae 0x6740d181eb03e2 0x19c43248247048a) (w 0x1c1405343938726 0x18940b9485b823a 0x19c4363830a90cf 0xe741ae85f10c26)) (q (w 0x57408a80a68617 0x21fe1ca8afa90d3 0x214a448c68d09cd 0x99c3a4489983e6) (w 0xd2c24247498746 0x1e363b2878d053e 0xbaa41cc3551071 0xc940cc48a5862a))) (q (q (w 0x16418948af865a 0x1bbc27148b18426 0x2402c89c889c7 0x22c645882108ddf) (w 0x1c220bfc17f0e49 0x2326544871d0f42 0x1c9438d86a90dfd 0x236e1418876919f)) (q (w 0x15e246ec2090eb9 0x162c42548f984da 0x220e44185f08b17 0x24261aa84e102bd) (w 0x2692489c37306a1 0x246e0fe837104de 0x21462ab861310a1 0x1efe12a87bf04a1)))))) (q (q (q (q (q (w 0xaa248fc01f0391 0xc143aa4923818a 0x1896312816e8eab 0x178a495c40f0255) (w 0x2de44b9493f8d92 0x19ea4a4c2470492 0x21224adc44d0896 0xd7449f484987a6)) (q (w 0x1b4e2cf86d2927f 0x50e26b814309b5 0x1aa61cb817b0d51 0xa0201cc5f70071) (w 0x25864ff8259011a 0xb9412c804f0f15 0x25ce4d5884a8f17 0x1c623a6c17b0e99))) (q (q (w 0x17c24bfc72105fe 0x167c2c4485990b2 0x214e1468852930f 0x118a4c7c2650485) (w 0x264e24f84a108ee 0x24fc2ef84810b55 0x16ae30986c706ba 0xbec1ac8acb02dd)) (q (w 0x1b3c3b180e905ea 0x266e2f887bd1042 0x2aec19f83570c05 0x2ad457849a582d6) (w 0x1f644d288810ce6 0x21c4d2c5f10c22 0x266c1ac82fb0102 0x184c33383b10766)))) (q (q (q (w 0x26a633385ce9337 0x105a44fc425113d 0x1b0e004813f0d86 0x278a095c4f10255) (w 0x74c3b249c9830a 0x10124e7c20904aa 0x4d40ad45338a66 0x96c132861a93b7)) (q (w 0x13743f484de93bb 0x1d406b87bc8fd3 0xe404681811356 0x27d60bf86f493c7) (w 0x20020a7c14f0e61 0x35c4ca49f784ca 0x72c07b86f502fe 0x1e34383417f8072))) (q (q (w 0x291417282a102fe 0x5fe0e580ff05c6 0x1e3646388cd0205 0x1dc4500c3950e49) (w 0x1c943ad8400940f 0x4a425288748803 0x1542094c0050282 0x26a43924a118826)) (q (w 0x29aa4d4c7fd0c3a 0x10723d7c7fd0f5e 0xa5424385c10796 0xa842f9849102fe) (w 0x60409c87e0890f 0x962248c1750c52 0x5fc172820713c6 0x175c57c8a3a8b83))))) (q (q (q (q (w 0x21d418984eb094a 0x13c02984dd09de 0x3ec0c6883e894b 0x1fa418983c7085a) (w 0x254c4a8819309ba 0xb8c1508487094a 0x11c02985f70be6 0x13c1a885c10126)) (q (w 0x23dc02d404782fe 0x1246314849102b2 0xd5424889ab1351 0x12fc069814106a2) (w 0x17dc06b80fb0986 0x136c47b88748923 0x132426584750282 0x1c1c00284910206))) (q (q (w 0x7940ef809c8207 0x60409c8a3b00be 0x2bd2248c1750c52 0x12462fb84911356) (w 0x1242252c52d0885 0x5fc02385c101ae 0x124408185d68923 0xa5414f82a1008e)) (q (w 0x121c2e0817f05c6 0x40e09485d6808f 0x4a60ba809d0301 0x12c02888e30141) (w 0x22c3b9429f80b2 0x77c094829f07fa 0x40c0cc853503ca 0xd2c101804b00b2)))) (q (q (q (w 0x11c0f48051068a 0x26ac2e08707090e 0x35c14a82a10bee 0x2082023c17f05c6) (w 0x8242a7410384ca 0x5fe22784448253 0x2a14ac3a110cd 0x6bc10a40c18182)) (q (w 0x1dd43cf429f8332 0x11c17742e39102 0x9c0128812808f 0x124600f8b4c890f) (w 0x1b0a1a4c349134d 0x11bc20b44c38472 0x11e02382e88993 0x48a0dac1b5063e))) (q (q (w 0xac0c6448f891e 0x140a050c0a30142 0x28e4ae846d16ae 0xf020c6c21f0c51) (w 0x22a22e0c27b064e 0x244c646c386fe 0x17060c585c08ee7 0x1ff23bac315105d)) (q (w 0x1c0bc43a38746 0x1d9e1cf876682f3 0x263a30fc3c70c3d 0x15c3774395872a) (w 0x1d361cb874c8ddf 0x1e2a3f0c39d127d 0x280402e478b8696 0x4e1cb801280bb)))))))) (q (q (q (q (q (q (q (w 0x3621cbc39f0c29 0x131c51a40d98012 0x2ce05981048c2b 0xde61be83790331) (w 0x110a3fec0930051 0x3c149482f9172 0x29bc43b8365007a 0x19641d7849710be)) (q (w 0x2562007c6710ec6 0x53c34d429386c2 0x16621b2c7310e6a 0x194437a46178c2e) (w 0x26ac01c899e8ca3 0xc1406e86728d37 0x57a41fc6f50e6e 0x77c4a04867964a))) (q (q (w 0x20fc38748a99266 0x23de2fb89f4907f 0x166a3dfc2010f7d 0x218a499c471054a) (w 0x24048486383a6 0x374440493f800e 0x5d40b0862892a3 0x1cdc3a5891492b3)) (q (w 0x25fe4bf8708922b 0x26364d580391345 0x36a4c7c2ff0b95 0x3d40cf49a384e2) (w 0x18fe3a8863e833f 0x22f24d4c26d0d9d 0x2fe0d780bf03b6 0x31a4d5c7c90dc9)))) (q (q (q (w 0xf4c24d40c781ea 0x13744c484de8937 0x194e1ae86529313 0x8ae2a6822b0aa5) (w 0x2282388c0ed0e21 0x82c4b048a1882a 0xd9c110860292c3 0xec41d781d10bc6)) (q (w 0x10410d86268443 0x276a1b3c33f067a 0x12cc3ea45e38196 0xf4c07686548c4f) (w 0x1f413389f08cab 0xf4c27c886080fb 0x48c161811c93b7 0x121e24383e08587))) (q (q (w 0x6dc45e81e30a39 0xf561ea899293c7 0x2382227c44f11f1 0xff452148e18642) (w 0x1c4e243fd8dc6 0x97456b86028dc7 0x29fa12ec2f505f6 0x108429f40e781ce)) (q (w 0x2ec3d144218832 0x140406148f98546 0x119c26084ac938b 0x1e544948a7293e3) (w 0x13e438e492988ce 0x272c3894a018e3e 0x28560f987669397 0x223a510c683088d))))) (q (q (q (q (w 0xc540cc4a2388da 0x28ae3bf891c9453 0x24d2516c36f1641 0x2b44486493586de) (w 0x17444834a378f3e 0x27b41e645198a32 0x120c08e4907925e 0x1ccc0a7894c8907)) (q (w 0x25362e98046925f 0x27b6132874b0da1 0x153621582350a99 0x28f638d8ac50e71) (w 0x230a521c6890939 0xc5458648c3800e 0x120e2448482862b 0x1282524c4c70cb5))) (q (q (w 0x9943d446d98db2 0x1dcc47f4a4d84b6 0x20160ca880491ff 0x24842f4805706a1) (w 0x17944394a518f5a 0x11cc411859509b6 0x2d5442b45e58186 0x2616011898494a7)) (q (w 0x295e4bd81bf1549 0x146e28d81e31415 0x79620181e50a71 0x153a533c0f71185) (w 0x1fc513423d847a 0x289e0f9877b0ece 0x18ac03f839709f9 0x97c13186030322)))) (q (q (q (w 0x18ae0f98a8b144e 0xf2425f846710a9 0x185e30b85d6897f 0x16042d5c6b70b55) (w 0xe642a0839111e6 0x18444fe86a30aae 0xe741ae88510be2 0xe7447985aa90ab)) (q (w 0x1e7c0b282da8b57 0x19c417a82850b96 0xd741ce85f10cb2 0xa3431e84e6944f) (w 0x184447985ab0d1a 0x1f8420f839d0be2 0x2c3c2bb44e7944e 0x15041c888550b02))) (q (q (w 0x27f435187c30732 0x214424085f10c22 0x1f8420f839d06ba 0xfb443e45818aae) (w 0x15dc17d841f0b02 0x27f43e187810d96 0x214424085f10ce2 0x155c3f0839d06ba)) (q (w 0x1a0c29e84408b03 0x1114006849e8a7b 0x163405784610c0a 0x19ec1f483ef0a7a) (w 0x1ac43b886890d06 0xd7442884811096 0x7dc2ab87e1073a 0x108a0fbc6850e42)))))) (q (q (q (q (q (w 0x7dc1e1841b09f2 0x1f844fe86a30ae6 0x1c842ab85ab11e6 0x7de13582690322) (w 0x1fd40fb84e71119 0x160442a85ab051a 0x214424085f10c22 0x155c3f0839d06ba)) (q (w 0x1c8451387210e82 0x5b403b8ab483ef 0x21a20b6c39d02e2 0x743b2439d830a) (w 0x14ac4e143c38046 0x33c19282cc87d3 0xfbe19082ea864b 0x147224fc2b90f45))) (q (q (w 0x297a273c1df03a6 0xcdc339453d845a 0x264a33dc8811106 0x14f41a6468d8d0a) (w 0x14f60de8251149e 0x20ca3d1c0390e49 0x13c422d84dd080e 0x20e41a847f5843e)) (q (w 0x150420381e909ba 0x23c2419c557106a 0x21420a3c149028e 0x7bc2a041498b3e) (w 0xeac2bd455b8ab6 0x26cc39a48398b92 0x1c411d833c90ab 0x15543f04869851a)))) (q (q (q (w 0x23c60f98acc90fb 0xa34142828b0c55 0x1b5c47886490d46 0x257439a462b8be2) (w 0x26ce159860292bb 0x1b924e1c07b0dbd 0x1c1c398870f00fa 0x166c39a407d8a5a)) (q (w 0x27f63ec833c8b37 0x116c27b85850b35 0x219603d88648b0b 0x105a32bc6570f91) (w 0x1abc0cc47c9818a 0x289e1048261139e 0x29ce047808d0015 0x1cd2481c9030e69))) (q (q (w 0x179c40646e38dc6 0x165c3ca89370bcf 0x1ca23cac2a50186 0x492406c72d0292) (w 0x29e60f2853903c6 0x11342bd83ab0fa9 0x29ee30986ab0a52 0x1892000c00107a9)) (q (w 0x16ec58843d58116 0xbd41b345bb9126 0x2112312c1d1051a 0x90442c4845811a) (w 0x9061cf8853051a 0x1cd21cfc7ad0e69 0xa6439a446d88da 0xa7614e87348533))))) (q (q (q (q (w 0x1cd22dac5b50e69 0x165c39a45b98b72 0x16562ca87348b2f 0x1cd22ccc5990e69) (w 0x15f42de45018a02 0x16fe2be85be8b7b 0x141a3bfc77f0e69 0x163c39a45078afa)) (q (w 0x164e2c987348b1f 0x1cd2154c57d0551 0x11ac39a446788ce 0x11d62be847488d7) (w 0x1cd2239c4730e69 0x164439a447188e2 0xab62be82ac8b23 0x1cd2150c2a10e69))) (q (q (w 0xa9439a45b38b66 0xa8e1518734854b 0x14123d6c7ff0e69 0x20b439a45058afa) (w 0x208e41187348fff 0x1cd2416c8730e69 0x224c39a48139026 0x1d3e3a7873490b3)) (q (w 0x1cd204ac0950e69 0x225439a46db8db6 0x1e663cc873490e7 0x22ca3cec79d0e69) (w 0x23f439a48938afa 0x22ce4688734912b 0x1cd2468c9630e69 0x16c439a48fd92be)))) (q (q (q (w 0x24f649e87348b63 0x23d24afc57d12d5 0x15f42f548f58afa 0x24ee49d87348bd7) (w 0x1cd249bc9370e69 0x242c39a47838f06 0x21be43787349217 0x1cd24b1ca350e69)) (q (w 0x28fc39a496b9332 0x1db63b687349333 0x1cd245ec8bd0e69 0x239c39a4897912e) (w 0x255e4ab873491cf 0x1cd251aca630e69 0xfd439a481b9036 0xfc61f8873487eb))) (q (q (w 0x1cd24bbc9770e69 0x29dc39a4a3f94ea 0x29d654c873494c7 0x1cd23b9c7730e69) (w 0x248439a486d90da 0x29de55387349243 0x23523b0c7610e69 0x2c4439a48d58afa)) (q (w 0x29fe2be8b3e94fb 0x1f1a540cb4f0e69 0x237c39a47c78afa 0x36606c873491bf) (w 0x1162111c2230e69 0x15f418944598afa 0x30e06187348627 0x1cd2350c6a10e69))))))) (q (q (q (q (q (q (w 0x1a3c39a44e589ca 0x1da63b487348d1f 0x1cd225ec4bd0e69 0x15f44584815902a) (w 0x12162be84849163 0x1bba3f9c57d0fe5 0x26d439a46ef8afa 0x23964728734936b)) (q (w 0xd92456c57d1159 0x28c39a43658afa 0x185630a87348147 0x1cd2248c4910e69) (w 0x15f44c448fb91f6 0x278e4f187349313 0x1cd2450c8a10e69 0x121c39a49339266))) (q (q (w 0x2fe05f8734890f 0x1cd2528ca510e69 0x24d439a4a2d945a 0x27164e28734926b) (w 0x230a483c9070e69 0x185c39a48c38afa 0x299e2be8a668c2f 0x1cd247fc8ff0e69)) (q (w 0x24a439a4a2b9456 0x211e42387349253 0x1cd24f8c9f10e69 0x15f415548f991f2) (w 0x15f62be89228557 0x1cd2491ca530e69 0x179439a44bf897e 0x288e51187348bcb)))) (q (q (q (w 0x1cd23cac7950e69 0x132c56e45bb8b76 0x294e51e87248e6b 0x2522544c1850f6d) (w 0x11b420b49498116 0x2a4625985d6951f 0x2a4e13a82710331 0x2a6636b84f9155d)) (q (w 0x2592331c6630bbd 0x2cbc38549658a46 0x19ca552c7270e52 0xa3444c4aa7851a) (w 0x2aa604381729133 0x20de27283f1106d 0xe2a555c5f50e15 0x116c2ca438b845a))) (q (q (w 0x2b2e20784e4955f 0x2c72566c5011529 0x1e43d04acf825a 0x233e31188ce95a3) (w 0x172617f866b0b91 0x19ae16d8aa305b1 0x2a8e002897112d1 0xa521f9c3f312dd)) (q (w 0x2a142c442418482 0x2e42cd496f89f6 0x12541658aff01aa 0x30c05e89768173) (w 0x161a061c8d112ba 0xaa2165c45d0902 0xd3c0af82bd016e 0xb6016811a816f))))) (q (q (q (q (w 0xeba22ec9bb0b19 0x19c41d6449585fe 0x20343954ad58be2 0x1b2636487fa95af) (w 0x230a56ec5571531 0x99c56848c381fe 0x13402b815c95a3 0x1b9c59786e895c7)) (q (w 0x61c0ae46e78dbe 0x5d4571862895cb 0x1ba431586ea95c7 0x19d42cc46e18dc2) (w 0x124c08580cf0b86 0x1eda249c16102b6 0x1d44032c065030e 0x404082810f0276))) (q (q (w 0x1072374c039000a 0xd41e684651182 0x14080810500ca 0x16f416640658072) (w 0x257c3cc82ad09e2 0x10ac2fb87ad0072 0x56c01b83c907ee 0x66402f818702be)) (q (w 0x24e40ad80630096 0x61c082811100ca 0x1ba401c80050202 0x49440889448097) (w 0x1408081870096 0x2322025c6e90072 0x1c1c2838aa30c8a 0x234425e850280cb)))) (q (q (q (w 0x109c20a891300ca 0x24c0b0808b00b6 0x8945a3899f0e0e 0x96c01c826f00c6) (w 0x124a031c1870782 0x244c10f804d0bee 0xe423687ad146a 0x2cec03242ad830e)) (q (w 0xe44cf80050822 0x5560aa84dc80cb 0x230422b83190809 0x2dc4032815502c2) (w 0x34408582ad0552 0x9cc0ef85c104b6 0x4341e080cf0332 0x1112032c039030e))) (q (q (w 0x1920aac7710d06 0x66413987070116 0x61c08283c100c6 0x344067810d0dd2) (w 0xe400281010096 0x101425384da80c7 0x8ec3a4406583be 0x1e644a488c90dce)) (q (w 0x1b5434c808b0bba 0x14844c685f10c92 0x72403287e703ce 0x1c1c49c80050072) (w 0x14ca032c45706e6 0x115c49c806507b2 0x1044108805a80cb 0x24c03283cd0bba)))))) (q (q (q (q (q (w 0x26202dc3730706 0x16c13984dd00a6 0x42c08686e9020a 0xe4002810101a2) (w 0x18c0a981571272 0x291c04e405b8096 0x55c0a9805b04f6 0x12c08580631272)) (q (w 0xe40028101030e 0x33c0ad404b8276 0x18e567871a80b7 0x167c5188a0b0e61) (w 0x5f43de40658a0e 0x94412c827700ea 0x150427b85968127 0x1d6c032809303d2))) (q (q (w 0xb740cd85f50e72 0x212c35e860b0fee 0xae437a80dd0daa 0x1c3c1d08323058a) (w 0x17dc39b80390e66 0x16742ca406585e6 0x1cc415380c51462 0x150427b851b0f06)) (q (w 0xe412881e903fa 0x17d413782f30e6e 0xa0c06b80a28133 0x29bc16c82dd0e5e) (w 0x1d6c17980990336 0x1fdc36a860b0d7a 0x1940cc85f51096 0xe438783a10bee)))) (q (q (q (w 0x1c438d40998e66 0x1cc4505891b0336 0x264283859f1462 0x1ce436a86bd0c16) (w 0xe8403281990bea 0x17dc39b80390e1e 0x49c43c406585e6 0xe843de82950ca2)) (q (w 0x20fc1418ab90133 0x1c3c37a80dd0742 0xc9c0ed85f70072 0x1944ef806503aa) (w 0x27841f4857680cb 0xf0419a825b156e 0x1674164829310a2 0x1e1435585971216))) (q (q (w 0x189a051c6130d8e 0x1cbc3ec84af0a56 0x35c07680e905a6 0x95428b8075052a) (w 0x114437240c584a2 0x96c13b85771002 0xcec42885a7018a 0x1140f4833503de)) (q (w 0x13dc28188350a82 0x212c3fb86ab0146 0x1b1c39c87370f0a 0x1d6c38783a10c26) (w 0x17dc03285f50e36 0x2002022c7330072 0x28e12d82770a5a 0x184c35585f50e72))))) (q (q (q (q (w 0x31601c870f0742 0x6640f489410a05 0xe041c1833d1216 0x1bfc06283c106aa) (w 0x184439c80450c7a 0x1c6c38783a10be2 0xe42fb80650bea 0x280c36440458e66)) (q (w 0xf02062c3551202 0x11406280a38146 0x17d430986ab0e72 0x1c3c1d0873300ca) (w 0x14c3bf40458072 0x95427081b109ba 0xd1450f86c904a2 0x26741e08355068e))) (q (q (w 0xe438783a1053a 0x282a062c5f50e72 0x7a4125854109ee 0x27840cc8731126a) (w 0x1cdc12d827304de 0x13dc1a488328217 0x42c1e0836f1216 0x1d6c39c8045018a)) (q (w 0x1fdc30986c70d56 0x17dc03285f51096 0x1ccc01c870f0742 0x5241aa80a2808b) (w 0x1ce430986ab008a 0x17dc39b80650bea 0xe438783a10e66 0x5bc093868e808b)))) (q (q (q (w 0x2c296843b13aa 0x1fdc56e85430f2a 0x7a4103888d0c1e 0x1ce43ad87711096) (w 0xee41df8a330e96 0x140c39885f70bea 0x5d401c870f0742 0xea032c733008a)) (q (w 0x13dc20389d313a2 0x212c3fb85410a86 0xefc519875b03d2 0x1c3c1d085f50772) (w 0x19439980450072 0x1b9403d84a480cb 0x1bfc0c489aa80f7 0x1dc4440860f025a))) (q (q (w 0x1c3c1d0872f01da 0x19438d81750072 0x1d6c29f40a3808a 0x30c2fa840709ee) (w 0x31639980390f5a 0x6ac30184f90ab5 0x297416f830105ee 0x17fc31980c5051a)) (q (w 0x1bd4372816d00ee 0x4bc37f81870312 0x1ef441d81270262 0x5d401c870f1102) (w 0x182c3b8860f0e36 0x1ccc42587f70daa 0x62c43d86e480ef 0x1dc30780dd0dea)))))))))) (q (q (q (q (q (q (w 0x1c6c01c870f0ee2 0xe8411c80650146 0x11602280390e1e 0x11dc057882b08c5) (w 0x21c1e988490db2 0x1963de8881007a 0xd541d488db069d 0x28e311887680ef)) (q (w 0x220c3678481152d 0x11a057c8510d92 0x3160cb83171482 0x1662085c2d51041) (w 0x4dc0af410d901e 0x8740fd41579182 0x159c454819882db 0x14045668209147e))) (q (q (w 0x78411b82168393 0x17d439241fb8376 0x66210bc7390423 0x21ba062c0c5036a) (w 0x6d62b781930a72 0x17ba11bc4f51011 0x1bd2125c48d09e6 0x9c44eb425592a2)) (q (w 0xab6337816e854f 0x71e3b289cf038d 0x332166c7a50015 0x64c3df40cd88d2) (w 0xc0621483cc85ef 0xc661e689071301 0xd161ef846d0961 0x24238892910b1)))) (q (q (q (w 0x119c25643478a02 0x257218cc9070632 0x10a451a89770182 0x30628083450632) (w 0x9942f8808b0025 0x22404185fa8633 0x142c1f385c68107 0xdf41a840898a4e)) (q (w 0x16ec2dc8a7c8743 0xefe34d87708773 0x184a1ecc69b0be1 0xa5c42043e98d36) (w 0x107607a8a48852f 0x217c03a8127144d 0xf7c42a4427892e 0x281a011c3450046))) (q (q (w 0x23521a2c81f0d06 0x2842214c37b040a 0xb3410688a30866 0x15c46b42cd881e) (w 0x15e10689210a02 0xaba05dc0bb0dc5 0x18443c883af03a2 0x19ca157c69b0ce2)) (q (w 0x69c30244338d36 0x3b443b82df150a 0x3d4401443b8d36 0x11461aa833c888b) (w 0x118e12888890781 0x912123c69b048d 0x1a6c12142458d36 0x92634d82488487))))) (q (q (q (q (w 0xec21d9c69b0765 0x1a6c1d643b18d36 0x5c634d8170875b 0x5ca0b7c69b02dd) (w 0x1a6c16d41738d36 0xb7634d82dc85b7 0xb621d7c69b075d 0x1a6c16f42d98d36)) (q (w 0x119e34d87bc85bf 0x1a4a234c69b1061 0x1a6c36a448d8d36 0x129634d884a8927) (w 0x220225ec69b0dad 0x1a6c49244f38d36 0x149e34d87588a2f 0x2812299c69b0b0d))) (q (q (w 0x1a6c323453f8d36 0x161e34d8a708ab7 0x1b2a2d3c69b14a9 0x1a6c36745b98d36) (w 0x16f634d8ac28b77 0x2d622e3c69b12e9 0x1a6c3ea45f18d36 0x114e34d84528c27)) (q (w 0x1d72306c69b0c19 0x1a6c3f846278d36 0x191e34d88208c8b 0x1b4a337c69b1349) (w 0x1a6c42446738d36 0x1af634d899a8d27 0x16b2365c69b10a1 0x1a6c46e45ad8d36)))) (q (q (q (w 0x1b4e34d87ca8d9f 0xb8a007c69b001d 0x1a6c3d742e38d36 0xd9634d83648dab) (w 0x26a22c5c69b0b15 0x1a6c44146d78d36 0x1ba634d87548dcf 0x39a375c69b107d)) (q (w 0x1a6c11040e78d36 0x97634d825c8443 0x40a3a4c69b13d9 0x1a6c36841038d36) (w 0x18ae34d862a8da3 0x19ea1eac69b07a9 0x1a6c32b467b8d36 0x1d5634d880c8caf))) (q (q (w 0x192a0a4c69b0291 0x1a6c53d464b8d36 0x55634d81548eb3 0x12522e4c69b0b91) (w 0x1a6c56e44958d36 0x1b6634d86d88ebb 0x7123b8c69b154d 0x1a6c55441c58d36)) (q (w 0x1b2634d86c88f0b 0x1f723c8c69b1531 0x1a6c56b47958d36 0x1ebe34d8ad48f4b) (w 0x1b82335c69b0cd5 0x1a6c16546e18d36 0x24e34d80928597 0x2ba032c69b00c9)))))) (q (q (q (q (w 0x1a6c08540af8d36 0x95634d82548217 0x233a156c69b0559 0x1a6c18c47b78d36) (w 0x1a6e09e88148633 0x199c093861d02dd 0x10b621684348c3b 0x257a025c0090095)) (q (w 0x83452844358072 0x10a60cb84288f7b 0x1b623dfc3390489 0x2c7438547cb88b6) (w 0x263c3a047d58e32 0x1d0c38987290e3e 0x1f9e4ca87068fbb 0x30a3f8c46d09b5))) (q (q (w 0xac44f48039266 0x203e09d88ee901b 0x1c1a408c2f30dcd 0x160c521481f952a) (w 0x3843748433077e 0xbcc17340e1860a 0x1dda173c3af067e 0xa8e46f82a309ee)) (q (w 0x160e27b87df04b1 0xa8c00581e10416 0x160c13f46e980ea 0x1674557427f8416) (w 0x24122c1c7530936 0x10419f47778816 0xb4c27947df867a 0x14043c148218f3e)))) (q (q (q (w 0x20ae28089568f07 0xe26033838902c5 0x20c619688cd0249 0xefa41dc12702dd) (w 0x201a41fc3d31442 0x19641ec420b8416 0x21262e88910900f 0x259a425c9670e0d)) (q (w 0x17fc078449f893e 0x214606e899481e3 0x21be138826f0301 0x21e607c802b0585) (w 0xb6243dc0d10799 0xcc45a342d9834a 0xae42cc43318072 0x36c02242c5858a))) (q (q (w 0x7c43ed40db84ee 0x4243b8488183d6 0x2b0447f410988d2 0x17c41f484b30d76) (w 0xd1e39b83470e62 0xd1a441c3731439 0x17d400583050ee2 0x1bd42fb89d50e6e)) (w 0x9dc441871b01b6 0x889808a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12619095225769385967623),(1,220453289410566),(7,8782565635006665274859172003053597),(9,15975173128199684227086),(17,1058472920454586482),(22,55616823422429918951276679),(28,1581239),(29,842269349062525062),(34,15705055407),(35,1121499123901980838),(36,544755279439118145865691332752),(37,106113409409163),(43,9298217486068189585522),(45,56826191963904516446953612),(46,1360192643736616998),(49,837732756636491805),(50,513466988207800342),(56,11437499272096421175334),(59,767579347320991777959719657505),(61,22415540298),(62,1035927981531463767),(63,222654258888719),(65,213858165866511),(68,113652235457531251960594505),(73,7121231435856306438166),(74,9335020892325443477618),(76,58337570680413725298704398),(77,102816284008587),(80,515041091276016251770177159303),(81,93700901469985510829514802),(87,37783359595004037756846112),(89,963870385950072966),(90,121508115734677),(91,544750443698991235197847158899),(92,1103506163989913714),(93,1035946122198278258),(95,8670811988390866919538),(96,1058472920454709362),(97,1017931725769457778),(98,1121499123834781831),(99,64987511238522682488291475),(102,64987621918987124745617555),(108,968370688653090930),(109,106114617319563),(112,4464630028179209642009),(115,11437373171306787553299),(120,25993897478173524536410118),(129,35737886384160),(132,309521584070405291378544484377),(133,2398324453952643661847),(134,9150580471538992431218),(143,455612715245090992391564951686),(148,1062978719843836079),(149,139101778436253),(153,34457485285851971472023562),(161,990907379225952402),(163,114852565094406978030247963),(164,563016481593188412),(167,128658296430691),(170,5369282574),(171,7379544394185233825939),(182,32038784983802034270830602),(183,157232310468622),(184,157232310435854),(185,157231907782670),(187,105563586494497),(188,126458267099283),(190,10201727009),(191,183623139598350),(192,12886081569),(193,105563317993505),(198,1139526167331815457),(200,222104838832168),(207,64986551913254707258335368),(218,5111781310017232317781654738894962),(226,157233317101590),(227,71032878246906568029356166),(228,1058472918575865970),(229,842273747645841542),(236,128104850071694),(240,129207784300683),(242,16644907145),(251,74962034730071763123183671),(253,8670987630975894544551),(255,96218878451851),(261,129758144094347),(263,56825306493165181198278796),(264,2072640),(266,8633913992795529773222),(267,1015872),(271,139102315061402),(272,960756330244797690802749276192),(273,968374535534567538),(277,1058470170803470504),(280,9150625516330956480680),(282,16913375373),(283,9298212972024745787548),(286,1135036313881780394),(287,3288653839),(288,4243016879570935824406),(289,1360113478899417126),(290,1360113478899417102),(291,1360113478899384334),(292,1360112928808026126),(293,9335115470120399896733),(297,792729752825872427),(298,83566574960666),(302,960732746783178471124440047654),(304,102816485294234),(318,864792845160399020),(319,886441239125725921118713077830),(324,1612398076126617698),(329,14020088509751536082989),(330,30238314774542),(331,6863017558367844589683),(332,100617462112370),(334,102816485367922),(335,70729023460508926341406892),(336,102816619585650),(337,108205613039461054693564486),(338,102816350888050),(339,6457139642003507781767),(340,819754100241612915),(341,1103484175300837491),(342,2398328957551801221134),(343,8782565628357388804040473824280608),(347,127243722429311588778786836),(351,66498041368780108440174737),(353,7969808679346279465096),(354,115461137539186),(355,121508719665298),(357,517967839459205205),(358,1058464123690901638),(364,11437445227251558137903),(365,1396146674501828630),(366,1396146674501730326),(367,1396146124410372118),(368,116010826260627),(369,6789226010846232313882),(371,53175488961148411874944578649900449818),(374,828762948696719399),(379,8671005642625155195053),(382,11806208971389616259097),(384,1058470171474722986),(388,282266651374322594358569009170),(389,4612231004564666982459),(391,34759827421229969580310534),(392,36270136028414079079350296),(393,963881383482187891),(394,55315034689386229911437448),(396,4362461216),(397,128657626120331),(402,75264635128894884081279129),(408,9150454350406313246865),(414,1414163272303001642),(415,1414163272303001626),(416,65289853522512868277403784),(417,1414162721943142426),(418,105558485549103),(419,623996741871585834944462471224),(420,851283145722814619),(434,1053968764360261670),(435,6368939076971017257972522568499240),(438,120960037904523),(442,1139516821147566234),(444,139100906021032),(452,76472675437228434505498769),(453,9298023808194401697969),(456,562985691509047338),(457,1072075721242671580855396352014),(458,1360122824748253222),(459,463901001343385614),(460,11585118260682304167978),(461,120960708993171),(462,4462667441651053929332178511077516),(463,1062978720179241074),(464,1139513521673158810),(465,157233317150742),(470,1441187618913452080),(471,1441187618913452064),(472,1441187618913386528),(473,1441187618644951072),(476,9150643533480057020530),(479,428),(481,1058448728514551943),(482,222656742391880),(488,3210111812980367835146),(490,3154378778),(491,10470162465),(492,432),(497,1035946125889290374),(500,413),(501,120959836332171),(503,1121496924475826326),(504,118211527385202),(505,127008157278374),(506,128107534303346),(509,136355079921832),(510,111228259602857261540048943),(512,13577938674012073558063),(523,128656954572938),(525,1630361895557636173),(526,136903627317395),(528,1630361895557537869),(529,36271648864101102147436584),(531,86446866914429972905386016),(532,8670811987840976789619),(533,111611974123661),(534,8154384206473894936712),(537,30790016974870),(538,7121285479051029528691),(541,6287836686234260446678971253407754),(546,8154429269961918849171),(551,202317387800593),(552,1414234190802993194),(553,207260089499662),(555,1712272),(556,8523413677836462268531),(558,111834161457776018038775858),(561,6369154516018870414313640757256242),(563,2147663886),(564,563016481593032760),(565,14295916658),(566,14430134386),(568,118211661160562),(569,14161174642),(570,963886882650996851),(575,931043344219167655751412285492),(577,7859263322892843270280),(578,8634040081488521805939),(579,7896107292887120011378),(582,4612231017761222754369),(583,3732409073848838952774638649884808),(584,842273745229897842),(585,420),(586,11806461178467179749408),(587,1288077325875019790),(589,1540287703315832914),(591,1040432131384664214),(594,416),(597,972895731307823254),(605,94905289043713214034190362),(606,424),(607,1121522765482598514),(609,128655411011631),(612,1053960520640651402),(614,136354006221005),(615,534854175943384603354314457224),(625,1116998272919207993),(626,120960709116018),(627,127006882013353),(628,16980353224),(633,2147696662),(640,129208120270962),(642,15436898419),(643,15705333875),(648,13208332681418425950255),(651,11806479223652350337056),(652,127008761389254),(653,1117019716349010086),(655,1040455773166362759),(659,517972787932479526),(662,1179729),(665,63779392733266),(670,8523238035801391882410),(671,66528238952536),(676,15906463915),(678,9298217483318403924109),(685,2951812344557387202574),(690,139103993348301),(691,1139539913509134509),(692,1058458625931321514),(693,118761685377159),(702,950359589014364275),(704,309521281543829505788929802288),(705,931034281038656337069283672151),(706,97863179329587),(707,6125438744705404038538038238920710),(709,63779392602162),(711,134705409581170),(712,134704335839346),(713,124808731189362),(714,134155586912370),(715,134155586650226),(716,134154512908402),(717,124258908258418),(723,563016481593065532),(725,309521281802277580903643775025),(726,58830449360938),(727,61479310120983581885907971940762877992),(728,9335174021861613166706),(729,136905641074802),(730,136905640812658),(731,1711436585663029340),(732,68726658039856),(733,35738154827808),(734,2147696657),(735,1117027411990839411),(736,869298093518168209),(739,26391433527334),(740,36574286156377732552253472),(741,11806479192865622130720),(743,1441187618913378336),(746,15638143161),(750,129207381500043),(753,56826413324833400894414988),(754,136354609651826),(755,136355885252797),(757,134705007009907),(760,66527366414392),(765,213856219643910),(766,13651153631026661179442),(767,216055242899462),(768,218254266155014),(769,213308745809960),(770,222652312666118),(771,224851335921670),(772,224853617901608),(773,3449143),(774,3837283091039662768160),(775,3514655),(776,3547451),(777,66527433523256),(778,1121514514984001650),(779,616567892599378012461369319538),(780,2139948428184489377798),(781,96768164479022),(782,176482018394126),(783,118210990121095),(785,136352328237113),(786,52174531574125303540517569615538561070),(787,96720965439677298989531168),(788,12886179873),(789,563008781253271599),(790,3186983),(791,103366643826827),(792,3186987),(795,76473708738656327737770163),(796,8560329705972183711912),(798,1414199006430904349),(799,64987289796530653948436616),(802,11806956639297712128032),(803,35737886392352),(804,3547439),(805,1441187618913452079),(807,103916399558813),(808,10470228001),(809,37782916774043986778521632),(810,3837386685925720252463),(811,2029367048982287794193),(812,3547447),(813,118761685434515),(814,3383611),(815,3416379),(816,32644945066126123295170586),(817,1418702609883955260),(818,1824024375511933004),(821,767611684168065468537604784168),(823,1318502717786347765770225310580742),(824,3547457),(825,563016481593196636),(826,4381461043096104420541146531512456),(827,418880949934686236),(828,129207381934285),(829,2398342472750273396758),(832,3481935),(833,3514703),(835,3449175),(836,3514711),(837,1044962122311065775),(838,123323051687096784127180818),(839,6936818041063652671602),(840,48384350666807),(841,56630755123222),(844,3449191),(845,842273747042017394),(847,14020088512500852416604),(848,6936818041062914310258),(849,3481963),(852,1441187618846343197),(854,139102315430088),(855,842269349196808334),(856,3416435),(857,3449203),(858,36272091640008665385730100),(860,8633923006042299809964),(862,292766415063482400),(863,8633918497494601515146),(864,1040428282691068039),(865,139100771729565),(866,562985691509030944),(868,68726658138172),(869,68727262240828),(871,96722736381154319414001696),(872,6979977264),(873,360328654267564046),(874,333304858486767638),(875,35738154696721),(876,47834259308566),(877,124259646742642),(878,102816485187731),(880,76170960549696833296130064),(881,1035946121862733938),(883,35738154893344),(884,59487719630770793872679081333079195663),(885,136351656902706),(886,8633859946850014077069),(887,7490220367124035100787),(889,117659959230487),(893,9150404801458388541468),(894,1044962121572802695),(898,14832836817),(902,1121523314097250473),(904,1035927976699158551),(922,75263048690874751508447377),(931,11678122033),(932,1117019156794318895),(933,16644882537),(934,68723839205405),(935,1058473471284658290),(936,119311441690777),(937,1693419988130259032),(938,76170960576705790703304764),(939,3481959),(940,544983938322931745),(941,16913350765),(942,563013182521401386),(943,119311240405195),(944,828762947018973298),(945,3547423),(946,1058448728514674830),(947,11142297321521979711530),(948,9335110950026084720754),(949,7932924208295196278922),(950,846779546565165170),(951,1441187618644942880),(952,517946396499173398),(953,134150553231474),(954,100617461899411),(955,1630361895557357579),(956,1040450275608043655),(957,11142315338119512449038),(958,1044962120431952007),(959,842271545871089778),(960,11806479192865622130736),(961,76171477279255116385763442),(962,157231907782663),(963,15975362285431414972430),(964,118211527385238),(965,6899906540717217112215),(966,9187455941986816770182),(967,1139513522008596634),(968,517973337956999210),(969,10537361542),(970,11142315338119445266446),(971,3099395317540793450536),(972,118761685827698),(973,3481903),(974,94909679841763734868951099),(975,32989308665882),(976,463901001410535438),(977,1499200),(978,76171477274730071583096892),(979,3416445),(980,96768432914478),(981,1062978718233223343),(982,118211057238130),(983,35738154893360),(984,1040432130981970062),(985,1612355193964904486),(986,116560246309013),(987,96723216019024289165705248),(988,1771099121151471960078),(989,118211795427475),(990,9335110974215608688754),(991,91276150149420264703877134),(992,842274297670213779),(993,3481969),(994,233653200879664),(995,6863017558368448749683),(996,1053940729431351434),(997,116004315774998),(998,13557252179),(999,6494024117452704669832),(1000,1116998273120780461),(1001,65289669010057027776749704),(1002,58035302350015978734583834),(1003,102816753819802),(1004,17833685210871661313736710),(1005,1918659564040838266886),(1006,6490995069910369124448569723273248),(1007,1414163272303001611),(1008,563009333223759931),(1009,9150639008432972570679),(1010,8633913992245169733770),(1011,11677204502),(1012,1135019269840666778),(1013,1040432681274703918),(1014,7121285486749087408273),(1015,129207784136843),(1016,120960708722802),(1017,69823362077433436214272115),(1018,61484137663773996925431986227134291995),(1019,3416427),(1020,481918149437308975),(1021,1711436585058926652),(1022,59848248285541806252294279),(1023,1017928977057505394),(1024,1657393389530382384),(1025,1017931725500735602),(1026,105565264421008),(1027,311),(1028,128657626120396),(1029,8634112159971199967296),(1030,61964938354003734032400519),(1031,111064097464459),(1032,101709188136992),(1033,842273746773524594),(1034,842273747041992818),(1035,869297544030929050),(1036,119311374540934),(1037,118761685434482),(1038,139103993176218),(1039,1135036313881763886),(1040,2213875032562933694490),(1041,124259109388402),(1042,118211594494102),(1043,14094540954),(1044,851278746333962378),(1045,71032915243979706371031154),(1046,9298276030116244635762),(1047,1504323232156221454),(1048,75263159303789047847223432),(1049,114861309148356938415562850),(1050,1630371791766306890),(1051,120960709173362),(1052,931042135182645053182674739233),(1053,157240564908046),(1054,1015928),(1055,56630687907854),(1056,6863017558368784269427),(1057,117657945956491),(1058,61057211016662830317445259),(1059,1058448729051324530),(1060,15638143153),(1061,1040432681274490926),(1062,100616656593031),(1063,55616491349509745386070151),(1064,30239724142617),(1065,517946396431958042),(1066,1058472919313989746),(1067,118761685926023),(1068,76171477279255118197964914),(1069,4482848325663525781442146834940040),(1070,15906521293),(1071,1288077325875019802),(1072,1612355193965133894),(1073,100617193595030),(1074,183625354764305),(1075,5111711971772808855189187672096916),(1076,6369444173129812637842476311650351),(1077,1121523315976364201),(1078,1121520564311597170),(1079,97318524526625),(1080,1044962122311319752),(1081,1062978720179503218),(1082,115462278439051),(1083,1396163716999209010),(1084,65289927174381174294454407),(1085,918844285683703957),(1086,1067421837338091579),(1087,35738154819616),(1088,17833574512392270791196678),(1089,8670839012187721556125),(1090,1135036313882042570),(1091,792729753094414482),(1092,4361195962537013612720424422400022),(1093,1445724207648178236),(1095,118211594018951),(1096,1837519780895621148),(1097,990909579994415219),(1098,111063224967282),(1099,1139534962686836850),(1100,4243233054552609906714),(1101,869298643475431581),(1102,1040449725516685447),(1103,7564079388915934544008),(1104,1058464120469282930),(1106,824258249557745814),(1107,127008761258150),(1108,1040455770481967273),(1109,1040450275608019079),(1110,6899902032168378056819),(1111,136901614207129),(1112,8634040092485383184499),(1113,120956816351346),(1114,1058452027854921882),(1115,202318528970829),(1116,14765211723),(1117,15704498285),(1118,842274297670320242),(1119,534854176828936409132123234440),(1120,14832697501),(1121,7932937721842857205875),(1122,1540294300318351379),(1123,136903762043084),(1125,1044962122311344342),(1126,136903761952921),(1129,224854087524358),(1130,6936818044912748806259),(1131,9298217483319410770074),(1132,65288746528717261354746001),(1133,1396214296614469687),(1135,124257096065138),(1136,1121523313090437255),(1137,114912522731674),(1138,846779546565034098),(1139,1121511768487010418),(1140,53199119357155448965939336),(1141,1657451114830594096),(1142,8670987639222433071242),(1143,111064097464474),(1144,4612167936026800963631),(1145,224854490382385),(1146,6899902034917157068915),(1147,16711352353),(1148,8523220017003292156018),(1149,1121520566325100658),(1150,124259243827314),(1152,851282596369686674),(1153,842266599142613106),(1155,1058472920589369458),(1156,5903665253400881897533),(1157,9298276030114096889970),(1158,32989308600346),(1159,1612413468148555814),(1160,136355079987377),(1162,13873068562593894285428),(1163,116009685147786),(1164,68613440138143526198296711),(1165,106115422871725),(1166,1058448728716075162),(1167,1035927981531652239),(1168,1058472919582457970),(1169,76171477238713925323776114),(1171,106115422830749),(1173,1058466872469971101),(1174,1058449279075868826),(1175,13356577745130109165642),(1176,14765605011),(1178,869297544567799922),(1179,846779544618819698),(1180,106115557032093),(1181,8671010165468786425970),(1182,1121520564580032626),(1183,9866182799),(1184,1040428282691272873),(1185,103366643761299),(1186,106115288629401),(1187,37782879880552540019073050),(1189,1121523865061097589),(1190,1121524412870746278),(1191,1040449725516693654),(1193,9298023808193931911324),(1194,98416425255046),(1196,8117432186925086769185),(1197,27381104721),(1198,124259243802738),(1200,71031476240308272547283083),(1201,118761685311602),(1202,13208413755560050876454),(1203,1040432681274695830),(1204,8523413684433464967302),(1205,134155586953330),(1206,138554371711148),(1207,67133519155187911042231414372339908647),(1208,1040449725651321031),(1209,3408064),(1211,118207835979890),(1212,1117020816129319062),(1213,127008760782983),(1214,13872514559911175979064),(1215,9150449853955188408377),(1217,139101778190490),(1218,127008760848519),(1219,13651153631026661310514),(1220,963881381267652723),(1221,126456051392551),(1224,1504258906229702670),(1225,103375628089502813068115986),(1226,3154378774),(1227,1540279456911474743),(1228,842274297670066290),(1232,85221816000646),(1233,1058442131310518411),(1235,842269899086971035),(1238,824256600088977543),(1239,1040455773099180166),(1240,127007083249801),(1241,1747430194349965352),(1242,1058473471284396146),(1243,102816753819818),(1244,101716571013289),(1245,127004733890631),(1246,65289410570967669760229511),(1247,6862977020473640075402),(1248,1139539913509036205),(1249,100065222246415),(1250,1058472916428152946),(1251,968374537145409671),(1252,65289410557456870878118033),(1253,8634112154473641828406),(1254,435806883542358030672054009992),(1256,111063292403859),(1257,1040455770549117063),(1258,792729753027223687),(1260,788223404620783751),(1261,13208413755560050876503),(1262,91268995096625),(1264,1657391190574424112),(1265,8523287577596651708530),(1266,65289410719586457463455889),(1267,139100771664029),(1268,136355079987368),(1269,13355929156955920621615),(1271,1121523315976298665),(1272,968391028141899890),(1273,1121524412602171542),(1274,12886147105),(1275,13577366647032892629039),(1276,136349643120727),(1277,136353804386393),(1278,6368825186185023938097789209231366),(1279,96768768655499),(1280,8634112156672665083962),(1283,28724166703),(1284,109417084698887048829337642),(1285,1117019716348870822),(1286,129208052834443),(1287,8707921672960638042284),(1288,1062978718434410635),(1289,1053967119656853683),(1290,91277847448039477437923375),(1291,1135036313881641130),(1292,1117021365884239977),(1293,1053967120931905690),(1297,118207097659506),(1298,968375087236792473),(1299,1058448728514576526),(1300,833266547921584281),(1301,71031291772857637833588850),(1302,869297544567668850),(1303,842273747646120104),(1306,118208976740466),(1307,2213875031462885253146),(1308,129206710657163),(1309,6899906535768945041562),(1310,1135009365041209376),(1311,1139534963089514610),(1314,101167351849095),(1317,1135036313881682090),(1318,93468018352177),(1319,1040432681274720431),(1321,1135012671696265248),(1323,1117019716348928135),(1324,1040437628540108969),(1325,7626495532557135603380718192197672),(1326,11437499272096421175318),(1327,842274846889312426),(1328,1139513522210095258),(1329,1058448729051390066),(1330,846779546028318867),(1331,6863013050369298194547),(1332,8633913996085943459883),(1333,183623408468015),(1334,1504258906229653551),(1335,1396163716999208998),(1337,96217066512527),(1338,124257364500594),(1339,120958829617266),(1340,74961997971732838896312468),(1343,6973707030560253460595),(1344,9298217470124734234738),(1345,544971292731105312),(1347,118207768879242),(1348,61963241226527355190780044),(1349,13356005718149585920047),(1350,544971292731113504),(1351,1053960520640577650),(1352,1121530463204606041),(1353,98967926202513),(1357,792729752825905286),(1358,1040432681274704047),(1359,767614100285683728870908674075),(1360,1117019716348993711),(1362,7261682063566002567025611843829807),(1365,139100435251254),(1366,1040455773099180175),(1368,6936696433976766767243),(1369,828762948562706567),(1370,213858971246598),(1371,563008783870550058),(1373,213858702778378),(1374,162181455118376),(1375,58337460013472183598948496),(1378,562985691509022752),(1379,11437526291494759424041),(1380,1950084479322374158),(1381,1058466873141207154),(1384,56628540203025),(1385,3911169165217732329512),(1388,129206173704365),(1389,11585037196439035723823),(1391,103916131229862),(1392,3383355),(1393,8117481728719608438817),(1394,66498041229166870657138828),(1397,842273747042107549),(1398,76169411027718040785748122),(1399,13208332681419566800943),(1400,14314966166514163875880),(1401,1058458625931436205),(1406,1040455772226789511),(1409,846779545893945483),(1410,53198971783200660266270860),(1413,7859033637662647066764),(1419,833266548458487961),(1420,65288783413198209518993543),(1421,62870046285209169762017416),(1422,517946946456313882),(1423,55616823422429918951276689),(1425,75263491412736369298186390),(1428,63173938086708093874684044),(1429,41210449345230768672792641907717226632),(1430,98967926169768),(1432,74961924229782645666807942),(1435,869297544030822539),(1442,7121285486748886106257),(1449,8486470663287348846742),(1453,1819482840048721960),(1457,1040455771018895529),(1458,7121285486749087408281),(1464,106115422896285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569729,get4 s2569729 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569729 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe041e0846d0589 0x9dc2fb83310332 0xc142fb8736858b 0x22241628771111b) (w 0x9dc06e88830e36 0x5d40be8651008a 0xb1637a80390e1e 0x1964441c98b05b9)) (q (w 0x1c6c08483d90f06 0x1c3c39b83050e72 0xb1438380dd16e2 0xae401c870f0dea) (w 0x1c6a084c3310332 0x1ccc35c87838c56 0xe041e082b90212 0x17d419887390332))) (q (q (w 0xe438781750bee 0x220a084c2c50e0e 0x1ae438d42b98a02 0x1ce4375862b0506) (w 0x1ccc38380390bea 0x220e0c98329076a 0xe1c39c862b0e65 0x220c3f683c10e36)) (q (w 0x1c1c01c870f02ea 0x242a441c109058a 0xa0c14686590572 0x1cdc37583d9060a) (w 0x1c1c47b80dd0072 0xe438786f5058a 0x5d41e08387032a 0x220c08487ed0e36)))) (q (q (q (w 0x262c40382dc8573 0xe43b889b5060b 0xa0c0458098870f 0xca41c3871b0dd6) (w 0xae417981e303aa 0x1c3c06e81091106 0xb1438386f50072 0x2dc414186ea8133)) (q (w 0xc12084c5f70072 0x1ce20f1c7070072 0xae639985f50c56 0x1c6c3b881e30046) (w 0x42406e888d0e0e 0xe438786f5058a 0xe4446870e860b 0x22c12243298dea))) (q (q (w 0xae615c871a870f 0xee406084a710a9 0x1dc42fb81e30572 0x1c6c18281c30652) (w 0x9e40cc80dd0212 0xe4387809904f6 0x26616287070dea 0x1942084c5010c71)) (q (w 0xa5204cc17d0132 0x12c00541c38116 0x238a15cc0f903c7 0x2aec14a42c5884a) (w 0x13141628750860b 0x48c1638153073a 0x67c15c811b029a 0x9ec2e08031064e))))) (q (q (q (q (w 0x15aa0a9c1750132 0x19c0058163022e 0xb160a989388573 0xf0419181530331) (w 0xca604c8175058a 0x187c47488c10571 0x29a15cc00b0056 0x56c46081130f12)) (q (w 0xae4025813b02c2 0xf0404c832900ce 0x2792089c175058a 0x3d40658157098a) (w 0x5d404c82c50226 0xae607c884e8227 0x33c0cf803302ad 0x55c558800a82af))) (q (q (w 0x66419180cf0572 0x9e40a981750132 0x44c13c889b0226 0xd04256411382a6) (w 0x288c04e4153899e 0x12cc3a8846900d6 0x2c543802b02a6 0x29a035c73702ea)) (q (w 0x1d4408c87cf1652 0x14c3d6411980c2 0x18413c809d009e 0x184088881a80c3) (w 0x12ea030c09902ea 0x1b1c308871b028e 0xaa41f483d90c5e 0x1c3c035811900c2)))) (q (q (q (w 0xcac39b82f30072 0x5d413c80990782 0x11a4259865a80c3 0xa943c1870680d7) (w 0xd1c2cc80450e66 0x3d42e1806b08e2 0x1ce403080070f76 0xbcc01c870f0bea)) (q (w 0x9e41e0832b0e6e 0x5d408985c10332 0x44c37f40618132 0x11c4416406180c2) (w 0x1ae48589010f76 0x154208cc5f50719 0x2a1c2b7820d0dde 0x54e45f81230796))) (q (q (w 0xe6c16680d50571 0x13043a885a709c2 0x1cdc0a4873302a6 0xe42fa8739071a) (w 0xc9c0ba803106aa 0x1840cc85f70132 0x18c37f41538226 0xe4387815306e2)) (q (w 0x18e03083550226 0x2a1c1c680c105ed 0x36c13b80450bea 0x243c39840db8072) (w 0xe7c03581538e96 0x28dc24987330d32 0x8cc2fb87390c56 0xe43878385044e)))))) (q (q (q (q (q (w 0x1bfc38d812d06aa 0x18403180db0e0e 0x44c08c80990226 0x101c272406b80c2) (w 0x1d6c4a3866109c2 0x36e39c86ff0e66 0x11b418d88290b31 0x1b2c270859d0fe2)) (q (w 0x4661aa853b0d92 0x46c4bb813f01a9 0x11b451c8a8713e2 0x5d404c83270062) (w 0x35408c873281ab 0x17d41b887390332 0x18c030811300d6 0x2c74236859880c3))) (q (q (w 0x1c3c37f871b025a 0x54a031c3550072 0x7a42368a170772 0x124c51b890d0d32) (w 0x1ae38d819701b6 0xf0416482bb00c5 0x5d4035870704ee 0x18419180390e1e)) (q (w 0xd8c09685f70132 0x17d439c86ff0e36 0x4b41b18b1d0226 0x1bfc2fa87390e36) (w 0x18e08980390e1e 0x1ae5638ad30b11 0x3561a681e9070d 0x162415c84f71661)))) (q (q (q (w 0x65406a8283057a 0x1acc1ec86490e0e 0x7a452540d58926 0x1d2c4c5876706ca) (w 0x192406a85050e62 0x1c1c12d859f07b2 0x262c2e340d58e6e 0x1ae40f48a870182)) (q (w 0x35414e89350c5e 0xf0412d82770e0e 0x17d42fb836f0e72 0x1840cb832300c6) (w 0x26401c870f02ea 0x180c55a830480c3 0x7c40f5819d0346 0xf643248245048e))) (q (q (w 0x18455f83d680c7 0x3560ba80990646 0x65408f80f50015 0x44e30f88c081b7) (w 0x65408f804b01b5 0x112025c0cf0646 0x58c21b842b0f56 0x35402581130092)) (q (w 0x5d40cb8099019e 0x12603083d70702 0x1f9427285050a99 0x5c37e842b0092) (w 0x46c29c81630032 0x1407c861f0226 0x3542fb85f50096 0x65c19180cf0702))))) (q (q (q (q (w 0xf5c04c8175032a 0xb40cc404980c2 0x78a016c0f9128a 0x1841eb809901ea) (w 0x3563c983d68097 0x354572842b11dd 0xed408f811b006a 0x5d41c1802d0096)) (q (w 0x12403083d70132 0x6c25583cc806b 0x1b43a8811d005e 0x58c06a80f9005a) (w 0x2640ba803502be 0xb6024806107ae 0xbe26280f91379 0x12c08e83f7095d))) (q (q (w 0x5d446084c5005e 0xb403083d70132 0x26407c804a805b 0xd620888ee805f) (w 0xdc0ee83c1029a 0x34425783f7079a 0x2c0ba802f0246 0xf5c04c802d0196)) (q (w 0x6c257404b80c2 0x2640ba81230096 0xd7c15b401b805e 0x124c17c82850b52) (w 0x1ff2025c71b00c6 0xf6432482470336 0x22c0aa406d8116 0x1c1c03083cf0a5a)))) (q (q (q (w 0x6c08a802f00da 0xf04437870704b6 0xb40cc838302ea 0x26403083d70092) (w 0x3562098ad880db 0x1b84025c0790095 0x1c3c1eb8b3701aa 0x1c1c12d85d90072)) (q (w 0xf04036800b10de 0x1240ba81990706 0xf5c01680cb0192 0x6c3a885f70e6e) (w 0x1b92036c0610132 0xe4387804b8096 0x17dc39b80c90e8e 0x1e611c802d00c2))) (q (q (w 0x5fa06dc8c11595 0x1a0c398851d079e 0x22c37283bf0f42 0x2d9412d81df03a6) (w 0xe438783d700f2 0x1e603680610132 0x2c4bd854b11dd 0x27fc128825712f2)) (q (w 0x2a08cc3d703ce 0xb406581b1006a 0x47e03083d70132 0x53408f81190429) (w 0x1c1c13983c116ca 0x454036819300f2 0x5d400d84c50ea2 0xf5c04c802d0196))))))) (q (q (q (q (q (q (w 0x6e01785f700c2 0x27fc12b856b0015 0x1cc4290810880db 0x12c56886d10852) (w 0x12e37282670472 0x1c6c0cd80710181 0x1c1c48d806d05ee 0x3241ec804b0cb2)) (q (w 0xe438785f70e6e 0x66408b82f3005e 0x12401680cb064e 0xeec04c806107ae) (w 0x1d1c2dc401b8036 0x18400d80450e66 0x6c030852c8037 0x1c6c3c383d88037))) (q (q (w 0x17d439c402d8e66 0x27200dc01b005f 0x20b2024c0a50862 0x20343a8404b8a06) (w 0x5d427289f50302 0x18651189630036 0x18446084c513e9 0x18600d862912c6)) (q (w 0x6c4fa81130c51 0x10e42aa88ea80db 0x7c447851d09aa 0x1cdc1f486ab0042) (w 0x1b404f825b098e 0x18a43a88069014e 0x6044fa802b02ea 0x29c26389110036)))) (q (q (q (w 0x5d4314875100d2 0x6c0c089f50056 0x1ccc0a4873880f3 0x6c314892b06fe) (w 0x2074016409986aa 0x58406780990716 0x96c38380791512 0x27c0538075011e)) (q (w 0x131c3a8873700d2 0x18a4036806102ea 0x6c4fa81810056 0x6641ed87d280c3) (w 0x1b60348067079a 0x344036856b013d 0x18443c811d0246 0x18a40c080f90056))) (q (q (w 0x18600d817513ea 0x27d2036c01b0301 0x1b600d806d0056 0x95c12c81db1659) (w 0x1644178832e80f3 0x2662f785f30b7e 0x1ccc04c85b90e71 0x9f4596822d0ad2)) (q (w 0x12403c825b03b6 0x13bc44f8027085e 0x215c2b584af079a 0x48c08e80d10c3e) (w 0x184224817510f2 0x3e40c0862900da 0x1f52013c01b13ea 0x275428e87070e92))))) (q (q (q (q (w 0xc740ed81d5106e 0xd54160837f0332 0xe240ae8163024e 0x11240ba81170baa) (w 0x1d4421887050c52 0x131c03081810bf2 0x26600d89f5004e 0x5d408d814d11c5)) (q (w 0x11b2064c9f50c52 0x33c06485ef0b7e 0x5d425180990236 0x1c1407c862900da) (w 0x1d44217875f07f2 0x131c03084c10bf2 0x1b600d89f5004e 0x1b43af870509ad))) (q (q (w 0x6c4fa80270982 0x4dc26c402780c2 0xfac005406188de 0x6c314802700c2) (w 0xeac031870680c3 0x17843b88845056a 0x1b1c0b3816503d2 0xa34570879f0722)) (q (w 0x1c6c314872506ba 0x9c005801b0302 0x1544016870680c7 0x8bc03a808d04b6) (w 0x66404f80a7044a 0x3ec18a88d90f12 0x13840ba80630e1e 0xcc02f84ef0ea2)))) (q (q (q (w 0x1eb40c089f51182 0x9c005813b00c2 0x2722031c01b0c52 0x3d406588c10ea2) (w 0x27d403084ef00c6 0x18600d81810c52 0x11bc09b818d0e71 0x1ce2031c01b0c52)) (q (w 0x18c005813b1306 0x6c314802700c2 0x7cc045855a80c3 0x112412d8a930e0e) (w 0xf34019809f013a 0x104406780d10e66 0x17c571841500a6 0x18c39c800b09e2))) (q (q (w 0x18a44fa802702ea 0x101c00d871b0302 0x96c2dc406380c2 0xcc04f809d0892) (w 0x10445858733079a 0x5d402f841500a6 0x6c0c0862913ea 0x2304019863e80db)) (q (w 0xaec433409989de 0x11bc063809902be 0x5d4036800b0196 0x60431489f5004e) (w 0x18c3c985d90036 0x9c00d862900c2 0x18e41283cc80c3 0x1c1a036c1f70e89)))))) (q (q (q (q (q (w 0x3d43714099849e 0xfc40298b1a814f 0x1114460800b0066 0x11b43f887ad104e) (w 0x27d40138175027a 0x18400d81810c52 0x33c1bb815a818f 0x2c09c8b028193)) (q (w 0x5d4033837b0bc6 0x18a44fa8061004e 0x1d42033c01b0302 0x27d409c84c5006a) (w 0xd600d862900c2 0x4e400488ad018d 0x26030801b0c52 0x66400480fb11b1))) (q (q (w 0x6c4fa818100ce 0x4e4064803502ea 0x5d403089f50c52 0x4ac39c40098036) (w 0x6c31480610b72 0x1ccc04f825b0892 0x83402c80510f9e 0x3240cc80310012)) (q (w 0x27d403081750272 0x19c00d81810c52 0x67c0ed885a8013 0x3240ae81990062) (w 0x2c09a80f50196 0x18401381750012 0x6c0c0862913ea 0xa6c066400980ce)))) (q (q (q (w 0x272401883cd0332 0x18fc09a80f50196 0x17c034800b0ea2 0x18a40c080670012) (w 0x9c00d817513ea 0x77c024400980c2 0x99400983d88037 0x7ac168833c8027)) (q (w 0xe4c041860304ba 0xeac17d82f50752 0x19f420640278c92 0x10c2d640358c02) (w 0xa3416f40498082 0x7440e7824280a3 0x18648d870680b3 0x1c1a033c1fd0e0d))) (q (q (w 0x1c3438340698d5e 0xb7c14185848107 0x1c1a063c1a515de 0x13c437f40c994ae) (w 0x3462138706819b 0x1c1a07ac6270e0d 0x7243834113944e 0x45e23588fa822b)) (q (w 0xbda08cc6cf0e0d 0x18d208ec03904de 0x189208fc1ab0c0a 0x4c414a4137874e) (w 0x6ac31985ff0102 0xa3452e82df0606 0x8c209cc3d90cb2 0x3b4028414d88b2))))) (q (q (q (q (w 0x1b1409b85ca80a3 0x129432f83e90cce 0x54e03c8966826f 0x1ce4399835d015d) (w 0x55607684f2815f 0x16020abc3211539 0x2af4335415b8b56 0x13fc303869682bb)) (q (w 0x5fe132824682c7 0x54e0de849f02a5 0x13cc0b780d700ea 0x1cba0cfc3bf0c1e) (w 0x72606b80ed0182 0x76e1ea819f0e0d 0x1ec20eecabb0c05 0x35c17641e38a96))) (q (q (w 0x1c1c04581c5048e 0xeac3cf8283149e 0x1d8c32482f30752 0xea421941f787b2) (w 0x2a820fec28d163a 0x2b7c02d42158a02 0x2a4c02a805f1086 0x95c3f287b102a6)) (q (w 0x21ec53c4055837a 0x241c28089b5114e 0x7e4302863a80b7 0x1c1c0f1814c82a7) (w 0x1c1a0f1c0750116 0x78c27b8013029a 0x13c422d84dd0b1a 0xcdc39c86ff043e)))) (q (q (q (w 0x76c1ae835b024e 0x76e57086670c8a 0xd641ab826b02b9 0xa3454184950d7a) (w 0x76c0f1c70f0c46 0x25cc33386590d62 0x1c6c39b8ae107b2 0x21c33741db8a12)) (q (w 0x119c134826b0102 0xc6438342258d7a 0x892119c215044f 0x1c6c119870f0392) (w 0x1fbc1fa41db83b6 0x25741728955136a 0x30628080c10046 0x283a0edc1db0e49))) (q (q (w 0x229c50581b50326 0x23b4005840f0382 0x85428088df0182 0x11ac4e2882a8183) (w 0x19ea0dac5011046 0x12d41e8421585fe 0x136c22d86d9093a 0x7140938131025e)) (q (w 0x8ce1df86890c1e 0x13c41f2830b0e71 0x90e31484e11182 0x1fcc14b8775162d) (w 0x93e0de8a670016 0x8cc093844b105d 0xefc341860f038a 0x14ac24c86128467)))))))) (q (q (q (q (q (q (q (w 0xcd427d81ad0b1a 0x18141d686950c6a 0x59407280eb03ee 0x91412381f10466) (w 0x93c383808b04ca 0x1acc32482430bba 0x2b8424983d90cce 0x1cbc29d8509059e)) (q (w 0x18a439b871b13ea 0x6b60ed80090302 0x1c3c31180ed0ee1 0x1c6c39781ad03e3) (w 0x120a0d6c1db0012 0x21f443941f78056 0x13c442c873909a2 0x8ce31484e109d6))) (q (q (w 0x3040e0856500b5 0x225c59540c18a02 0x16c33a89170372 0x20ac2808565120e) (w 0x2c01585f90182 0x5d411985dd1166 0x604314871b13ea 0x30639281ad03b6)) (q (w 0x304283814d044d 0x1cdc0f1871a835b 0xfa424986670c16 0x1cba0d6c509035a) (w 0x76e004871b03e2 0x1c1c04582650059 0x6b40ed814d005b 0x53639280c10a0e)))) (q (q (q (w 0x1aa20d6c8f10e0d 0x199c096835b1042 0x22e42d641db87d2 0x191437f833909e2) (w 0x67c3338127025a 0x1ccc55084f707d2 0x1c6c18c87070bf2 0x29cc02a419f8182)) (q (w 0x60412188b3005a 0x5d4004871b0c52 0x1cdc0a680c1033e 0x1560748170805b) (w 0x1cba0b8c0ed0429 0x13dc3bb419f92ee 0xd5c0c880c30c0a 0x3a4071872f0fee))) (q (q (w 0x25cc373826904d6 0x188c35e822502e2 0x304399871b0e1e 0x5c60168737029a) (w 0x1f6435b852b08fd 0xa543c280810c0e 0xfa435d8359066e 0xa1414583bf0c1e)) (q (w 0x192c0d541e38866 0x180c342862d0002 0x1ebc134826b11e6 0xefc34483e90cce) (w 0x41ae81e28003 0x10cc305828514de 0x1c3c07686230926 0x5c4004872f0e36))))) (q (q (q (q (w 0x1cdc0a68509005a 0xb619d82de8003 0x2432000c0010e49 0x1fd437f414d824e) (w 0x2a0b8c127025a 0x20fa0bcc1791186 0x116c20386d902d6 0x1bfc278821f09ba)) (q (w 0x6ae1e98127025a 0xd64353844b0ac5 0xb9c2fd86d113c2 0x35c0758081047e) (w 0x66c0d584f302de 0x1cbc1e988c50f66 0x176428281e102f2 0x199c39885230a76))) (q (q (w 0x183c38d8ae10d56 0x124c34c83bf0d12 0x15d20f1c3d90c22 0x17bc479855512b6) (w 0x16742d185a106aa 0x2454546849509e2 0x1c1c0f1870f0f6e 0x1cdc39885230632)) (q (w 0x2b8435d86ab0cce 0x94a0f1c0010e36 0x1c1c2bd854504b6 0x1aac18c843d087e) (w 0x66c0f8c07507d2 0x21844b2874b02de 0x1c6c39b873102e2 0x1acc3fb814f0e66)))) (q (q (q (w 0x124c4b9860f0d32 0x5c600081e3077e 0x1bd41418a250e5d 0xc1c186836714b6) (w 0x1844135847d05e6 0x169c373870f0d76 0x17241f483d90d8a 0x14fc291835d091a)) (q (w 0x1cc439c8a3d0b3e 0x429d871b0e6e 0x15742a041e382e2 0x11e43cb41ef83de) (w 0x22414981d10836 0x1fdc37385a70a2e 0x199c35d86c70d32 0x25cc1ae86c50a66))) (q (q (w 0x1ce42cf8ae10926 0x1ccc38d87370e62 0x40b881e3029e 0x10842ac85748113) (w 0x78e44583ae82e3 0x192044c0890e49 0x87c37f421581da 0x1c3c076867a844f)) (q (w 0x6ac39842338c46 0x224236872f0002 0x1c6c093812d044e 0x20fc0b58064844f) (w 0x89e1138738847f 0x67e06b80ed033d 0x271c177829900f1 0x662121c0ff0376)))))) (q (q (q (q (q (w 0x26b442689bf0532 0x19ba127c0050376 0x1af4040826b04d2 0x99e17982e284af) (w 0xf4c040816310c1 0x124c34c853b0e62 0x5bc27980e501d6 0x1c3a0b1c3bf0c1e)) (q (w 0xa64452426f90be 0xa2e1ea870684fb 0x183c0b780750486 0x35c23683e3077e) (w 0x93c374429389e6 0xc6437b870707a6 0x124c34c81630e7a 0x183c0b7807501ae))) (q (q (w 0x58e27980df077e 0x6a44ad826b0da1 0x17fc3d984b50c66 0x2041e985830c0e) (w 0xb3c04587310e96 0x1aec0b185030e6e 0x124c34c868907d2 0xefc307816f001a)) (q (w 0x13cc149872f01ca 0x58e11380890002 0x206c0d4c4b30be1 0x1c244bf80ed0e5e) (w 0x22400087210e3a 0x103c281424f81ae 0x11b406184e500c6 0x1cbc37b84f1012a)))) (q (q (q (w 0x76c07680dd0e02 0x18a04ac0d70e2a 0x50c20785470496 0x140c27486ad06aa) (w 0x206c41280bb092a 0x11b438780c312ee 0x18c137872e80c7 0x199c044824f012a)) (q (w 0xefc30780d707d2 0x89c000816309e6 0x140c06d875080c7 0x11b4061881b104a) (w 0x374381872f0df2 0x1c8c38b81db01da 0x58c27980d700c6 0x18e11380890002))) (q (q (w 0x1c1a04aca230485 0x99c373408f811e 0x13841b582208177 0x3ac26e85fb0c32) (w 0x19420380430152 0xfa43638667047e 0x10c01a40db824e 0xd64c884470832)) (q (w 0x2c27584150095 0xc3437340438e02 0x3ec07f80430dea 0x88c4bb87ad0fe2) (w 0x1cc2021c12708da 0x86c0c8404b80ca 0x181432682910722 0xb3c02580eb0006))))) (q (q (q (q (w 0x1b9c18386c503a2 0x1cbc097813106ba 0x176409680430e6e 0x1c6c044800106ba) (w 0x2ac184400380c6 0x1e7c48681d1060e 0x1cdc36286e709e6 0x1c6c001835d059e)) (q (w 0x25da001c0630112 0x1bec09388a1150e 0x30c0ed88210a06 0x10e1ae86e70e1e) (w 0x138c02182330e5d 0xc38d835d0dce 0xe000808900c6 0xbbc14c81af0331))) (q (q (w 0xc392404385d6 0x12e03a81728007 0x17c42ed83ab13c1 0x12dc3ac40638ea6) (w 0x18a044c0090e5e 0x22dc185867708fa 0xfa435d86ab0112 0x6ac39740638a46)) (q (w 0x18c39c40ab8012 0x1cdc398817b0156 0x15fc22588388157 0x1e142508081061e) (w 0x1aac004872f02e6 0x1a2430783e90d76 0x2a044c089077e 0x224c49884d703ee)))) (q (q (q (w 0x35c0b4883f080e 0x5d40a785dd0112 0x3340c0862913ea 0x1a64430852302f6) (w 0x1cbc39883d30926 0x14ec27f40898012 0x227c33288090d2a 0x2c220802b0896)) (q (w 0x63426b813b080e 0x1a4c250807508b6 0x1a0c307817502e6 0x6044fa83bf0d12) (w 0xf4c249869910c2 0x18a445980090e5e 0x181c20584fe81f7 0x12d4332895b0d2a))) (q (q (w 0x264441f844b0b06 0x3ec0b480eb01ca 0xf4c43084f70112 0x1a0c1f486bb0e5e) (w 0x124c34c83bf0d12 0x2ac39b87310012 0x5ec06680010e36 0x1a32044c7390006)) (q (w 0x128404080b10c0e 0x1a2430781730f0a 0x1cc40bd80628103 0xc38d87370112) (w 0x1a1c4c940038002 0x234c01a86850cfe 0xf4c0b28167025e 0x1c9201ac0090e5e))))))) (q (q (q (q (q (q (w 0x9ac1d940038006 0x21c02a406385f6 0x21e07e86e280ab 0x22654981ff053d) (w 0x1372055c5f30005 0x944f940b1910a 0x2c0e089b510aa 0x237c436822b082a)) (q (w 0x1f1a012c50110d6 0x204417540cd863e 0x116c2c68283066e 0x119c0b780d707c6) (w 0x124c35983bf0c1e 0x49c331833e81cb 0x165426d82830b3a 0xf3c3cc40eb8b36))) (q (q (w 0x35c07f878d0daa 0x137c4bb8827080e 0xd7441e40fb88da 0x17141f486670c8a) (w 0x293207ec71b0006 0x1ce4362875d03d2 0x53c07280750156 0x5e446181e10e66)) (q (w 0x1c6c28283190e0e 0x1102072c0fd0e62 0x66c203850f0ae6 0x2c170829709be) (w 0x58e12d81e11566 0x102416585250ced 0x53c49787fb0a16 0x49c09681630e66)))) (q (q (q (w 0x1b142e580bb05e6 0x1c1c2f9873906ba 0x39439783d30632 0x25cc34186990fee) (w 0x199c36383bf0926 0x3f4398850515c2 0x18f205dc71b0006 0x112c35a86770562)) (q (w 0x2a6a072c481089a 0x1c1a07ec1bd0d82 0x200412d80fd13ee 0x1b943ce847301ca) (w 0x177c22784e10b3a 0x19743d387c30ff6 0x191433386690cda 0x17cc39c875b06ba))) (q (q (w 0x1c6c2e280250e66 0x13d406a896c81cb 0x228406c820b0286 0x25623680950016) (w 0x2554172808d04a5 0x2d4c37282af01fe 0xbcc12d826d04d2 0x177c0f186530d9a)) (q (w 0x2574075859d09c2 0x254281875b12d6 0x12fc043846d059e 0x1c6c2f9873906ba) (w 0x3ec30e85ce812b 0xd7404a87070116 0x1c6c04385f30e72 0x268c057408781ca))))) (q (q (q (q (w 0x10c0dd85f30016 0x1b9419082a305de 0x37c38388650dea 0xc64341869901ae) (w 0xf4c1df849300ca 0x39439880870e5e 0xc2e2871b0176 0x19609b87428087)) (q (w 0x5ba043c3910e7d 0x183c02a825711a6 0x73c08f4095877e 0x35602287068177) (w 0x19e402281ad0e65 0x12b441288c10ea2 0x17f431e845b0dfe 0x3b4397802f051a))) (q (q (w 0x4e2017c71b01ae 0xbc27983a3025e 0x183c359861100aa 0xefc24983d90dd6) (w 0xe439b871b051a 0x11944b8402f8a12 0xa2a06cc4ad095e 0x25dc09381c9008a)) (q (w 0x35c076872f005e 0x295c2f2800a81bf 0x11428080e583c2 0xbe06f802f0fce) (w 0x297409780bb05bd 0x22ec4f540bb851a 0xba06fc71b0e72 0xbe01c870f0bee)))) (q (q (q (w 0x362075c3e50799 0x133448340fb8ea2 0x1924440824481fb 0x11441e040ff87b2) (w 0x162208fc25b0476 0x1dec07f84fb056a 0x6744698697023e 0x184417980510346)) (q (w 0x4bc30586b30c92 0x124c1ec843302ce 0x5d4284828d0386 0x1cbc01c870f01da) (w 0x3fe38d802f0012 0x1cdc39c84f7130d 0x17d423182731416 0x184417980510336))) (q (q (w 0xf64219860b0d66 0x3b40ba828d0926 0x2439780390e1e 0x3fc383802f0e36) (w 0x1a5c4b740ff8bee 0x4bc46981eb0c0a 0x2c7456d87df067a 0x184424986b3051a)) (q (w 0x1efa09cc1a307b2 0x47c09c824102ce 0xf64308864902ea 0xa34076843305e6) (w 0x1cbc249860b00a2 0x47e01c870f0012 0x27f455a89b310ed 0x73412f81a30fb2)))))) (q (q (q (q (q (w 0x59c09882450f2a 0x184432484930c16 0x7cc004872f07b2 0x1a5c27e80de8273) (w 0x59c3ca81a311a6 0x1fdc1ec86490e66 0x183c07681c5094a 0x17d4004872f077e)) (q (w 0x1c3c38380ff0a12 0x92206fc039005e 0x229c0cd82df0676 0x59c058840f079a) (w 0x124c30580ed024e 0x2439783d90c92 0x166c48b81228287 0xb7c16e828305e6))) (q (q (w 0xf3445380330336 0x140420a840f1276 0x3b40a181c482c7 0xefc30785010e0e) (w 0x2c620a1c0090e5e 0x27ec3a789690806 0x116c36c8997079e 0xb7414182f30b36)) (q (w 0xf34453819b05be 0x50c2f9856501fa 0xefc24986890c16 0x1cbc38780ed02ea) (w 0xbc0da85010012 0xbe01c80ff01be 0xb7c179819b08c5 0x1844249860b0866)))) (q (q (q (w 0x11401740df87b2 0x14042fb80e48287 0x1c6c07f802f0286 0x29a455b8716805f) (w 0x1cfa072c9cb0e26 0x226454f81a511e2 0x182c0f980e5051a 0x17d41ec86490926)) (q (w 0x39601c802f0e66 0x1c3c08f81a500a1 0x3fe01c80090e5e 0x1cfa08fc0390e1d) (w 0x1f6416f41438c56 0x28540d2826304be 0x182c39981310286 0x3b41ec86490926))) (q (q (w 0x183c24b808510be 0x47c2fa8707077e 0x1c1c07280c30e5e 0x21601780390a06) (w 0x1c3c07681390389 0x1cbc1df860f010a 0xbc28180390186 0x11438380e50e66)) (q (w 0x2160cd8258808b 0x16342c4847b08c1 0x1440f4808481cb 0x1d4249860b10a6) (w 0x1cc2042c0ed052a 0x443d9411f805e 0x1a6407481a708ce 0x68403840118926))))) (q (q (q (q (w 0xf0455a860305e6 0x62402a835506c2 0x1ec1cc833d04ee 0x2c450b840703d2) (w 0x4b437f81270e72 0x17d401c870f051a 0x1a0c307811d0a0a 0x1844249860b077e)) (q (w 0x152c049405587b2 0x1eb445080d7150e 0x24e01c80c312ee 0x66c04982150e5d) (w 0x234c34b84ff0a1a 0x17dc39b874b0022 0x1bfc249869900aa 0x14ec01780390e1e))) (q (q (w 0x47c0968127008a 0xfc10e81528023 0x3458e885301c6 0x13dc14484b0801b) (w 0x3439b80c308da 0x35c397816f0bee 0x13cc076860f0d32 0x1c3c39883bf0926)) (q (w 0x8e429d802f0072 0x1cda006c011008a 0x7ac0e887db05f2 0x6941cb87a100e2) (w 0x1a5c34280e509f6 0x4bc0b588d30bee 0x3a4359853b0262 0xa34022899501da)))) (q (q (q (w 0x3438384930c16 0x46006870707aa 0xf54093819f1329 0x1c3c00687070022) (w 0xb41cb400d8072 0x101c03d4011834a 0x17d409382770162 0x3fc383808501be)) (q (w 0x3b40ba8505051a 0xefc341870f0e5e 0xe400484930c16 0xf4c0d387b2805b) (w 0x14ec004872f006a 0x1b9413b80de80ab 0x3b41e988650102 0x1cdc02a83bf0d06))) (q (q (w 0x1c3c39781750bee 0x2424986990e62 0x59c00840558072 0x70c004872f01da) (w 0x182c01680550e0e 0xbc02287310926 0x1c3c004872f01da 0x3638d8039001a)) (q (w 0x1e5a008c4fb0b19 0x12e4070402d87ce 0x11613b8706805f 0x1c1a02ac1af0e0d) (w 0x824383407b8402 0x2160dd87068103 0x1c1a049c1bf0e0d 0x1df438340c38362))))))))) (q (q (q (q (q (q (q (q (w 0x386128870681bf 0x1c1a072c2390425 0x81c38340ff84b2 0x47e0de8706823b) (w 0x1c1a096c2730e0d 0x8e404b412f849a 0x2360468706812f 0x1c1a09cc1b30e0d)) (q (w 0x9c4383414384ea 0x59611c863882a7 0x1c1a0b4c7ab0e0d 0x23d4383416b9232) (w 0x5e64a0870682e7 0x1c1a0c4c9d90e0d 0x26e4383418d910e 0x67e4d687068323))) (q (q (w 0x1c1a0d0c7650e0d 0x1a2c38341ab83b2 0x6be5328706835b 0x1c1a0d8ca5f0e0d) (w 0x8c438341b3934e 0x6f60f087068377 0x1c1a0dfc6a10e0d 0x27bc38341c18d1e)) (q (w 0x76611c86be8387 0x1c1a0f0c51f0e0d 0x8e437641e38d82 0x7de37e870683d7) (w 0x22c20ffc76b0e0d 0x24b438342018472 0x82648e8706840f 0x1ae2105c7f30e0d)))) (q (q (q (w 0x4a438342138472 0x86e4e087068253 0x1c1a10ec239123d 0x26c38342218f16) (w 0x88e1a487068137 0x1c1a113ca4f0e0d 0x2754383423192c2 0x8ee45487068467)) (q (w 0x1c1a05fc0bf0e0d 0x299c383423f93a6 0x90e51587068483 0x1c1a125c8f90e0d) (w 0x8e403e424d8786 0x93e29e870680fb 0x1c1a01dc03b0e0d 0xa9c38341fb83f6))) (q (q (w 0x71e0e3870684a3 0x1c1a129c2390e8d 0x2964383407980f2 0x966437870684af) (w 0x422133c27f0e0d 0x55c38341098472 0x336066870682af 0x1cba044c0890e0d)) (q (w 0x3400142398012 0x9ae12d861a8007 0x161a136c5f30005 0x69416f80e701de) (w 0x1d9c01f816c84e3 0x16ba01fc71d0f42 0xfc146835904e2 0x21fc03181030566))))) (q (q (q (q (w 0x19241f4866704ca 0x124c35983d90cb2 0x162c290894a807f 0x12b41e7845b0a1e) (w 0x196416f80d7095e 0x5b6249869907b2 0x1ce2138c00d0e49 0x9b429d8271026e)) (q (w 0x3452941378e36 0x9d609b826d04e7 0x69439784c702d9 0xbcc39f803f0df2) (w 0x17140818ac505fa 0xfe14683e90cce 0x8d43f084e112b1 0x49c2a7823d0aaa))) (q (q (w 0xd741c88b1d03d2 0x1c6c14687390e4a 0x9d4282826d001a 0x1a5c22f80108207) (w 0x3bc3ef85fa8023 0x39e12e82df01ce 0xbd41b382d30449 0x1b140e883d90c22)) (q (w 0xd741f486670b96 0x9c4136853b0e72 0x9b40068a530e36 0x19dc33c80ea81df) (w 0x177c2f0855f09c2 0xd2075c59d0b66 0xa0c3cf82df034e 0x116c23b80eb0b32)))) (q (q (q (w 0xd7407686910db2 0xfa4363853b0e4a 0x51439c83d90cb2 0x8e439883d30c52) (w 0x40c136800d0e36 0x57201ac00301de 0x1c41ac8357039a 0xf6432c86e70c8e)) (q (w 0x21a43c040eb851a 0xd7433886590c22 0x26d40eb81648207 0x6620aec50103ca) (w 0xb0c3e8816d83aa 0x3406041a78246 0x7362f980c1806a 0x1ce414683910e49))) (q (q (w 0x285c0f4800d0e36 0x49c3e641d1839a 0x1acc14688530b1a 0x144c25441d78926) (w 0xbcc2ce845b0bae 0xa3452e85890b1a 0x1acc1ec865909ee 0x35c0e8871b0926)) (q (w 0xd406088c701b2 0x7a42a581d681b3 0x5422341d789ee 0x2c743ef81670176) (w 0x1c941ae805101da 0x1ce40eb8551080e 0x3438d828d026e 0x19640e680350a12)))))) (q (q (q (q (q (w 0xefc34183d90c22 0x1c9401381028177 0x163422f82730e72 0x734006871b051a) (w 0x1acc1ec861109ee 0x1cbc0e880bb0926 0x2ee0e6856f01b2 0x7442a881d70e35)) (q (w 0x1c6a06cc0bb081e 0x124c359858d051a 0x13dc06c885d08b6 0x2bc205dc0bb03a2) (w 0x18c40288877039e 0xa3411c853b03f2 0x9c304801081b3 0x36432582f505f6))) (q (q (w 0x199c32c86110d66 0xf64249879f0082 0x1ce41ae839107d2 0x14ec138871b051a) (w 0x2ec10c81cd0a12 0x4601a82750472 0x248405881e90299 0x14042f981b502c6)) (q (w 0xd4008800902ea 0x3bc1ec8659059e 0x724138835d0182 0x340c089f50e72) (w 0xd406080110be6 0x2242008c0ef0e36 0x2542c6840908f2 0x1ce40a7892f0fc2)))) (q (q (q (w 0x12943fb81db0eb6 0x4424986b3051a 0x3438d826d0e4a 0x1c6c136872500ca) (w 0x7f2013c011001a 0x73c21d83110262 0x1964076805110ee 0x1694146823907b2)) (q (w 0x12943fb859f03de 0x13e42c6845f0b12 0x8e414684930d66 0xd40558738806b) (w 0x1cc438d89f5020e 0x4400680270e66 0x28542b889ea804f 0x1c9c394880b154a))) (q (q (w 0xe9c0384035859e 0xa343fc81a5142a 0x3401a871880a3 0x124c34c83d90c92) (w 0x9c00884a50fee 0x20d421f817e806b 0x1c7c39181a50a22 0xf64324871d1402)) (q (w 0x12943fb84930d32 0x9b401a80270022 0x3401f87dc80e3 0x441f48667059e) (w 0x1c41368035004e 0x7cc0288086807f 0x39c11c4051851a 0xfc081835d034a))))) (q (q (q (q (w 0xa3402887430e76 0x9c01a826d00e2 0xf6432486590c22 0x3400040278022) (w 0x772000c0270be6 0xd7411282690fbe 0xf6430887390b02 0xbec17a82ff051a)) (q (w 0x3ac000801100ca 0x9c38d82710a12 0x1ccc0a4806c804f 0x1ce438d835d0022) (w 0xeac43b40358002 0x8e436585a50b02 0x1ce41ae83d90cb2 0x9c401a85c5051a))) (q (q (w 0x1c6c00080110e66 0x294a013c0270003 0x9e006802704da 0x57c24480cb08e9) (w 0x9a01ac4f1043e 0x1c6c05780018002 0xc2e2801104da 0xa1443b402784e2)) (q (w 0x1d6c39c815b05ea 0x8e439983d90cb2 0x1c6c13680030b8a 0x9c13880110002) (w 0x4619087608003 0x10a013c0010e1d 0x9e1388027001a 0xc0201fc5050379)))) (q (q (q (w 0x664591873500f6 0x2c07980cb0eea 0xc843148175007e 0xc12080cd0a0a) (w 0x344fa80010e1e 0x2a44349403f804e 0xa5c29080d70556 0x66c28582ef05d2)) (q (w 0xfc399852709f2 0x1d5c1e989f50642 0x8e40068731097a 0x4013870f0006) (w 0x10e0468266807f 0x14607b808505dd 0x17cc00880430015 0x464fa832100a2))) (q (q (w 0x144005886d0111 0x4428189f50642 0x8e41e984bd0eae 0x9c000870f0e62) (w 0xc8401f8761001a 0x9c387800d13ea 0x137a008c0030002 0x1ce41ae879f024e)) (q (w 0xa0c36c845b0be6 0xc8417782e901ae 0x101c11c83d313ea 0x9940458246807f) (w 0x10c0cd803e8087 0x1a04008827114da 0x1c6c39884bd0f36 0x9c3878239001a))))))) (q (q (q (q (q (q (w 0x602008c0030002 0x284a01fc027001a 0x3cc00581990462 0x1444d782590286) (w 0x47c0ab884b044e 0xc8401f80110012 0x9c387800d13ea 0x2ac2032c0030002)) (q (w 0x210414b800b019e 0xc84314817514fe 0x1c3c00689f511c2 0x10c138406d8002) (w 0xfc008806d0336 0x19400184bd0f36 0x440128043804e 0xc000870f007e))) (q (q (w 0x23042978616804b 0xd541078959021e 0x18441a18adb024e 0x164c2c789eb0d4a) (w 0x7cc4fa862909ee 0xa0c006871b0e66 0x3cc005805f135e 0xc8400482ef05d2)) (q (w 0x1ccc2ab88e100ca 0x10c2f98739004a 0x27d401f80110c52 0x3400180010e1e) (w 0x16742db405f804e 0x14bc26584e10bae 0x2c09d880f09ba 0x150c27b840711be)))) (q (q (q (w 0x19043fb87a71516 0x155c02f819b00ba 0x2384012873303e6 0x1ce403283210e36) (w 0x4431480430be6 0x438789f5007e 0x6013800d0006 0x20ec45640038666)) (q (w 0x17b41cd400d8002 0x8e4397800d1286 0x4a40e38075107e 0x2042828553080e) (w 0x2784395400d8002 0x22b40d9825b0bea 0x20440f800d000e 0x428281290aaa))) (q (q (w 0x342fa8726801b 0xfa41ec86ab0ec6 0x360008505103e 0x90c10484151501) (w 0x4b407081b30186 0x20403089350332 0x3410887250002 0x188c08c400d8f46)) (q (w 0xe9404089e70c52 0x4600083e90cce 0x4f412d86290b75 0xd341a983550446) (w 0x9600083a50102 0xe942fc80110019 0x50c2964011801a 0x943558a2f0af2))))) (q (q (q (q (w 0x384000825b07d2 0x7ec40f821b0aaa 0x3404085050252 0x17e2012c0010022) (w 0x943b680bf06f2 0x20400683a50022 0x17cc40f400d8002 0x46000800d0a0a)) (q (w 0xd54070825b0b75 0x44c1038243003e 0x7e0008a0d0102 0x1bfc39c836b0b75) (w 0x7c0d9813d04b6 0x17dc2f987250102 0x7e0008011001a 0x4f4089808f0485))) (q (q (w 0x283400f86290302 0x400680110bee 0x87c2a48636801b 0xdfc09586c309e2) (w 0xb2008c001027a 0x142c2d185a106d2 0x18c24a85f102e2 0x188c3a5814f122a)) (q (w 0x1bfc38787370e62 0x199c39987250022 0x1d5c1f486bb0d56 0x342fa84bd0d46) (w 0x7c0088628803f 0x188c07a401f8bea 0x7c4f386290e4a 0x41f486670bea)))) (q (q (q (w 0x28643f1897c803f 0x1aec38987410e86 0x1d6c3c8402587d2 0x276c39840278e62) (w 0x9c012402d8472 0x201fc1e901aa 0x3406a4043924e 0x1d5424a871680bb)) (q (w 0xdac39c405f8292 0x4f4031c6ff0e4a 0x199c02f835506a2 0x4012803f07d2) (w 0x9425e8757005a 0x3400f805d0e6e 0x105a012c5f7003f 0x9841a981730afa))) (q (q (w 0x9c399402d8002 0xfe14d8000804f 0x202fc29d0001 0xddc000406586de) (w 0x1c6102800080db 0x203dc20d0001 0x1dfc00040818102 0x2260a08000810f)) (q (w 0x204ac13f0001 0xd2c00040ab827a 0x2ee1b98000815f 0x205fc1350001) (w 0xd4400040c1869a 0x3661a78000819b 0x2073c37f0001 0xa8400040eb86a6)))))) (q (q (q (q (q (w 0x19e033800081df 0x207ac11d0001 0xa94000410386e2 0x43e1018000820f) (w 0x208cc37d0001 0x1f04000411d86f6 0x4ae3ff80008253 0x2096c8130001)) (q (w 0x22d40004131912a 0x4de0b48000826b 0x209dc16b0001 0x16c4000413d9206) (w 0x50646b8000827f 0x20a6c8750001 0x10d40004157927a 0x57e0b9800082b7))) (q (q (w 0x20b1c3750001 0x205c0004167926e 0x5ae0d0800082d3 0x2034c0690001) (w 0x1f5c000417193ce 0x5fe4db800082e7 0x20d0ca2f0001 0x28e400041b59476)) (q (w 0x71e3b68000837b 0x20e4c8bd0001 0x239c00041cd93a2 0x7465308000839f) (w 0x20d7c1af0001 0x6c400041d7947e 0x76e36e80008363 0x20eeca630001)))) (q (q (q (w 0x6cc00041e594ea 0x7be53b80008367 0x18620f9caf30001 0xc09941f98006) (w 0x7ee3f680008267 0x20fecb450001 0xc4c000420386da 0x6fe0df8000840b)) (q (w 0x20e0c1c10001 0x764000420d95da 0x83e40a800083b3 0x210cc8d50001) (w 0x8240004207840e 0x86e57580008413 0x210fc64f0001 0x239400042138426))) (q (q (w 0x89626180008447 0x2030c0610001 0x26c00042218442 0x89e36180008137) (w 0x3a118c5670001 0x11c000400f8006 0x8d64568000808f 0x211ec4910001)) (q (w 0x121c000424193c6 0x9663de80008487 0x212eca2d0001 0x211c0004267926a) (w 0x9b640f800084d3 0x2138cb710001 0x9340004273929a 0x9d64198000849b))))) (q (q (q (q (w 0x2127c24f0001 0x1da4000426184c2 0x9fe4cc800084ef 0x201dc03b0001) (w 0x1dc00040b7816e 0x45608a800080ef 0x20e5c1cb0001 0x1a6c00040c5818a)) (q (w 0x44e0898000850b 0x2144c3a10001 0x10a400040d181a2 0x15e02b80008517) (w 0x36a000c78f0001 0x17cc00f40038006 0x36e0f4800d004e 0xa3638586d70dbd))) (q (q (w 0x1ce437f8a4d0e99 0x1d405585f30e4a 0x49c1ec876302de 0x7c01280db005a) (w 0x13e413a40db801a 0x18a439887390156 0x942f980db0e66 0x12f436386a3003e)) (q (w 0x1cba00fc00d07d2 0x1bfc2ce800f12d6 0x1c3c3928623122a 0x25740578a8e804b) (w 0xf6435d8024815f 0x50c119402587d2 0x442fa802481b7 0x8ce0068503003e)))) (q (q (q (w 0x1c9439c800310bd 0x1d8c06a80038e62 0x2bc39783d90e1e 0x7c119850301ea) (w 0xc3874233801a 0x1cbc1ec87630bee 0x140c2f980f5015e 0xe00f800d0466)) (q (w 0x11b440189230015 0x17d42f98024815f 0x5c400f800d0a06 0x1b6c18d40258006) (w 0x25ac23680af0b86 0xfdc418423391fa 0x4740a887990332 0xb1c11b88c7079a))) (q (q (w 0x1fc441380050202 0x11b40668a8f12ee 0x21c30a82548203 0x45c08081270112) (w 0x200c4ae88fd0466 0x7c00685030e1e 0x1cc2001c0250006 0xc397870f042a)) (q (w 0x3b43e54003803e 0x1cc405583d3082e 0x8e407a805d0c52 0x96001800d0e1e) (w 0xa0c39282ff0865 0x18a405580eb01da 0x8e401280d50e6e 0x96001800d0e1e)))))))) (q (q (q (q (q (w 0x2c29a80c303cd 0x150c203813111de 0xc42ab84bd0d46 0x60405588af0286) (w 0x17dc39c862913ea 0x19c07a81990be6 0x1760ab873303d2 0x41410188cd0245)) (q (w 0xc40c484e1010e 0x4740cc86c9065a 0x334075813d06aa 0x60405581710e72) (w 0x1742fb862913ea 0x24399802502ae 0x140c00f800302ea 0xc340d44003801a))) (q (q (w 0x12406b80f1095e 0x7c40b784670152 0x66c00a872f079e 0x53c4b289db10c2) (w 0x1cc4399874b0e4a 0x1d8c3ab86a30e6e 0xe416783d9097a 0x126c0cf89f8802b)) (q (w 0x1a24398800b0e5e 0x26c4ae845b077e 0x5407788df0256 0x5600680030a06) (w 0x7e18f8055008d 0x237c0cc81d1004d 0x31401d81cb012a 0x140c0f4806701ea)))) (q (q (q (w 0xc00a801f001a 0x9e0428250804b 0x16f400586e5018a 0x3ac04d8127012a) (w 0xa2413a873880ab 0x72c01386e480bb 0x17409380890b7a 0x1b1c35180550342)) (q (w 0x1ccc0a783e9097a 0x54012801f001a 0x8f404c40278006 0xe3c005822d010a) (w 0x237c0e3886d0136 0x86c01380ef027e 0x140c00a801f004a 0x560018039001a))) (q (q (w 0xe431482270bf1 0x944ed80ee804b 0x12f43ab87330e6e 0xc00a87310472) (w 0x14401d400d801a 0x7c190821b0252 0x544fa8629001a 0x1c2a001c0030072)) (q (w 0x19c43b183b110be 0x46a006c3d900c6 0x56040824d02fe 0x9623380ed0519) (w 0x4bc0cc8317008d 0x6ba013c01f00ce 0xea028c1990232 0x66202ac0810992))))) (q (q (q (q (w 0x1a43d480ff03a6 0x217c4e1405d84c2 0x640b5406382de 0x36c0cc4019802e) (w 0x682034c0670076 0x352042c14302a6 0x282439440998412 0x16ec03a826a8137)) (q (w 0xefc3078725092e 0xec0f084848153 0x30e28380f50006 0x2a438740c58412) (w 0x4e402a80a98e5e 0x19c00181d10332 0xd54062800701ea 0x188c37340f18132))) (q (q (w 0x8241aa80f10f4a 0x1a7a078c0d90132 0x439c81491212 0x27d431487370196) (w 0x3c40ba82090e66 0xfa436380c50132 0x3d454780a8818b 0x4e406c83550412)) (q (w 0x2642fc81d10332 0x2a60018067018a 0x17e2062c473082d 0x26405486290002) (w 0x204061400181d6 0x3d404087c90133 0x164c20b40a98002 0xc05480870192)))) (q (q (q (w 0x2a600080f50102 0x662051c0a30e1d 0x95c13080c380c2 0x3c605480cb8006) (w 0x1440bc8143127d 0x8d413081130006 0x14607885f90152 0xb2078c14302f1)) (q (w 0x17e2028c0510152 0x2a406681690232 0x2c0298a1a8203 0x5e411d84e70042) (w 0x4f408a81010332 0x14402e800100be 0x7ba000c0030152 0x1c52028c473021a))) (w 0x183c13740a982aa 0xec0f0872f077e 0x141c0938003012a 0x80c0810002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136351656919086),(1,1884206),(4,1761313),(6,623979814954490612953668386842),(7,1072090531617024568585378594845),(8,139104865312925),(9,35737282281486),(10,581886528261113526875776409646),(12,129201811284014),(13,70427492918818678030581896),(15,136901479964718),(17,1058472920454586482),(18,58035154604911209786638350),(19,1121496924005982254),(22,8633895975097075654702),(23,544998782669348889),(26,626462344346448235736973123699),(28,1581239),(29,94018043166766),(31,12148170899),(33,12953403549),(34,106114751537198),(35,136901547188390),(36,58830448975883),(37,157239759552534),(40,1116996623383289970),(42,7932870151903045009454),(43,1135036314216915058),(44,1360118426701742121),(45,5030619483347071495880538854727794),(46,93468824289326),(47,12148170866),(48,12953428014),(49,10552357344464720887834),(50,12953559221),(51,11611234350),(52,810741950969946158),(53,4126059831970073725397927969633190445918314540),(54,12685058205),(56,15772000427),(59,93697433009157369384853537),(60,833264898251276334),(61,15771984011),(62,1035927979517730863),(63,222654258888719),(64,15771983918),(65,1121523314097201198),(66,824257149978943534),(67,98415552807026),(68,1269899),(70,79724190720046),(71,79724190687278),(73,127004801294382),(74,1269907),(75,78624343506991),(76,770200208474529838),(77,109417084888084962423078954),(80,515041091276016251770177159303),(81,11438098323972840677426),(83,1035946122064060530),(84,9150404781668655431706),(85,1286299),(87,76171477238713923444752498),(88,1135036313881886874),(89,963870385950072966),(90,121508115734677),(91,66497856874319423049252979),(92,1103506163989913714),(93,12953559197),(95,10537361555),(96,12617924778),(97,106114953052206),(98,1053926985066168434),(99,886458763679773548573985464342),(100,1117019716348600366),(101,106114281848878),(102,12617859226),(104,10552596003906742763552),(106,15705055278),(108,12617924762),(109,92918464438318),(111,1044962120431624238),(112,96768433111086),(114,1053936882281431087),(115,16980091037),(117,11946770586),(119,12282388594),(120,1040424983753531438),(122,11476754478),(125,1040449725114032278),(126,9150643533480527052914),(127,93469629595694),(128,9150404809708081102880),(129,12953559213),(131,12013690994),(132,71032952232041246001872943),(133,2398324453952643661847),(135,11611234443),(138,129208119345198),(142,12684992669),(143,127005875298350),(150,100616455241842),(153,4206235996806088712202),(154,129205569691802),(155,129758144315438),(156,127004935774254),(157,8375614537016328380462),(158,93468824330354),(160,1135036313881624730),(163,114852565094406978030247963),(166,14094516363),(171,136904365744242),(173,869288196906827891),(174,74962071826253230996602927),(175,819739803905843246),(177,139101174317210),(178,8560329705972183662639),(179,103364428980338),(180,106114483306650),(181,129203757498414),(182,101716906573991),(183,157232310468622),(184,16979935389),(185,12416622746),(187,105563586494497),(190,10201727009),(192,12886081569),(193,105563317993505),(198,792727003308638254),(200,101716235460654),(211,5030572429837740257951814373261448),(213,128104447197230),(214,1044962122311065646),(215,103365704048686),(216,101716369686574),(217,96768433020974),(218,824252201572737178),(221,9150625516330956423214),(222,15772303499),(223,846763050601955374),(224,846769099258085422),(225,1121523315976249390),(226,157233317101590),(228,101167352037490),(230,13557530771),(231,136903292002418),(232,139100369076378),(235,139103388999794),(236,1053940179675463727),(237,12147990675),(238,129204898390130),(240,1040455773166034990),(241,1040428280677720110),(242,15167807602),(245,8633846428353745231919),(249,129206375235757),(251,1044962121572474926),(252,126115634181390342),(253,869295894964707473),(254,869295894763405457),(255,7932924208294592069678),(256,8634040091385803989039),(258,117661301301363),(259,129205233991726),(260,129204562903086),(261,69823362068422387259301934),(262,9298023803246062305434),(263,100616723710066),(264,2072640),(265,1053945678844493871),(267,1015872),(268,846776797584769139),(269,100616723824797),(270,1035927981061693487),(271,12684951709),(272,824257148502597678),(273,103366375194738),(274,15704678447),(277,1058470170803470504),(280,139103993348269),(281,76171477274748769992622194),(282,819748601005752435),(284,704545),(286,100614911615090),(287,1040455770548789294),(288,1040440377856041074),(289,963880284776226930),(290,1360113478899417102),(291,1360113478899384334),(292,1360112928808026126),(293,8523220006007638736942),(295,1040432131183296558),(297,9664077871),(299,1040437628204556334),(300,1139539913844285554),(302,106115020046450),(304,12148097178),(307,106115020177522),(308,129204898324594),(310,138554237534254),(312,12953469085),(313,136904835522726),(315,1139539910623338610),(318,824258247879999602),(319,101167351783538),(322,100616723734642),(325,1058445979601313907),(326,7084369458605513424928),(342,2398328957551801221134),(351,66498041368780108440174737),(353,7969808679346279465096),(364,11437445227251558137903),(365,1396146674501828630),(367,1396146124410372118),(396,4362461216),(402,75264635128894884081279129),(408,9150454350406313246865),(418,105558485549103),(451,166029477404714),(458,1360122824748253222),(459,463901001343385614),(479,428),(482,222656742391880),(490,3154378778),(491,10470162465),(492,432),(500,413),(503,1121496924475826326),(505,127008157278374),(509,136355079921832),(510,111228259602857261540048943),(512,13577938674012073558063),(523,128656954572938),(526,136903627317395),(529,36271648864101102147436584),(534,8154384206473894936712),(537,30790016974870),(553,207260089499662),(555,1712272),(558,111834161457776018038775858),(563,2147663886),(564,563016481593032760),(565,14295916658),(566,14430134386),(569,14161174642),(578,8634040081488521805939),(583,3732409073848838952774638649884808),(585,420),(587,1288077325875019790),(594,416),(606,424),(625,1116998272919207993),(627,127006882013353),(633,2147696662),(640,129208120270962),(642,15436898419),(643,15705333875),(648,13208332681418425950255),(652,127008761389254),(653,1117019716349010086),(662,1179729),(690,139103993348301),(693,118761685377159),(702,950359589014364275),(709,63779392602162),(711,134705409581170),(713,124808731189362),(714,134155586912370),(715,134155586650226),(730,136905640812658),(733,35738154827808),(736,869298093518168209),(739,26391433527334),(755,136355885252797),(757,134705007009907),(766,13651153631026661179442),(772,224853617901608),(773,3449143),(774,3837283091039662768160),(775,3514655),(778,1121514514984001650),(785,136352328237113),(788,12886179873),(803,35737886392352),(804,3547439),(808,10470228001),(810,3837386685925720252463),(811,2029367048982287794193),(812,3547447),(825,563016481593196636),(828,129207381934285),(832,3481935),(833,3514703),(835,3449175),(836,3514711),(840,48384350666807),(844,3449191),(847,14020088512500852416604),(849,3481963),(857,3449203),(873,360328654267564046),(876,47834259308566),(883,35738154893344),(889,117659959230487),(904,1035927976699158551),(933,16644882537),(936,119311441690777),(941,16913350765),(945,3547423),(951,1441187618644942880),(953,134150553231474),(956,1040450275608043655),(969,10537361542),(973,3481903),(977,1499200),(978,76171477274730071583096892),(982,118211057238130),(983,35738154893360),(986,116560246309013),(988,1771099121151471960078),(993,3481969),(994,233653200879664),(999,6494024117452704669832),(1005,1918659564040838266886),(1012,1135019269840666778),(1013,1040432681274703918),(1019,3416427),(1024,1657393389530382384),(1026,105565264421008),(1036,119311374540934),(1037,118761685434482),(1041,124259109388402),(1043,14094540954),(1046,9298276030116244635762),(1055,56630687907854),(1060,15638143153),(1062,100616656593031),(1064,30239724142617),(1071,1288077325875019802),(1073,100617193595030),(1080,1044962122311319752),(1102,1040449725516685447),(1107,127008761258150),(1109,1040450275608019079),(1111,136901614207129),(1120,14832697501),(1122,1540294300318351379),(1125,1044962122311344342),(1133,1396214296614469687),(1143,111064097464474),(1157,9298276030114096889970),(1186,106115288629401),(1191,1040449725516693654),(1193,9298023808193931911324),(1194,98416425255046),(1197,27381104721),(1198,124259243802738),(1201,118761685311602),(1206,138554371711148),(1213,127008760782983),(1218,127008760848519),(1220,963881381267652723),(1221,126456051392551),(1226,3154378774),(1232,85221816000646),(1240,127007083249801),(1242,1058473471284396146),(1245,127004733890631),(1254,435806883542358030672054009992),(1262,91268995096625),(1268,136355079987368),(1274,12886147105),(1275,13577366647032892629039),(1277,136353804386393),(1283,28724166703),(1288,1062978718434410635),(1293,1053967120931905690),(1297,118207097659506),(1300,833266547921584281),(1306,118208976740466),(1314,101167351849095),(1333,183623408468015),(1335,1396163716999208998),(1344,9298217470124734234738),(1347,118207768879242),(1365,139100435251254),(1366,1040455773099180175),(1380,1950084479322374158),(1406,1040455772226789511),(1410,53198971783200660266270860),(1423,55616823422429918951276689),(1453,1819482840048721960),(1457,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569729 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x352086c0ab0c51 0x44e05586290102 0x27a2080c0010202 0x258c51181f70356) (w 0x1c9417f800e822f 0x1cbc38780a907b2 0x25437f803b022e 0x17d400081270156)) (q (w 0xa2007c1010006 0x183c06b816f00ea 0x17e2014c3bf09e6 0x3e040800f01aa) (w 0x2054c0d50c51 0x2a007c00f0226 0x4080c089012a 0x3fc0108028822f))) (q (q (w 0xc08b80930032 0xa60078001024e 0x46603080650331 0x25404480c90015) (w 0xa428380010006 0x1e4c00c80148053 0x11415e817d07ae 0x6c408c83c10182)) (q (w 0xc12b80610332 0x3c000810d02ea 0x2a00ac0d50052 0x23c0c040198112) (w 0x54080809301fe 0xa400780010006 0x95c13380c2802b 0x114c2e640298006)))) (q (q (q (w 0x49427186f313f6 0x17bc27880b5031e 0x15ac060858f0bf2 0x1484424822d045e) (w 0x139c28e8199065e 0x23c0108017100a 0x63407f80750e6e 0x45c00380930192)) (q (w 0x5400780290002 0x212409140458006 0x2014273851d065e 0x7401080170306) (w 0x63404980ff011e 0x5d405480bf0f26 0xc0008115008a 0x600780150052))) (q (q (w 0x6ec28d8b630fd5 0x17a42fc400f823e 0x29144aa8053026e 0x8b40cc81b110c6) (w 0x3840428805019a 0x5ac040824f0072 0x408f800f0a0e 0x148430640158006)) (q (w 0xbcc0c0852d0a3a 0x8844d082ef0042 0x93c12d8085002a 0x141c040816b01c2) (w 0x3c08f87a30072 0x1dca007c0030002 0x90c00583c90bce 0x66403c8241047a))))) (q (q (q (q (w 0x724096822302e6 0x47c07781ff00ce 0x44c323401581ea 0x92c005823d13ba) (w 0x93c17980f5002a 0x1e8c00780ef0392 0x60018001023e 0x1c3a007c4970e1d)) (q (w 0x10f42ba401581da 0x3c00a86d90eb6 0xfa435583bf0c1e 0x232c2eb400f8a42) (w 0x15422d872f001e 0x5cc0e880f5082e 0xec01f80d90592 0x428381c30332))) (q (q (w 0x3e04080670006 0x18a200ac0070131 0x141c0e1819903b6 0x17dc03380030102) (w 0x5401d800f0002 0x1cbc12d800c801f 0x25401d81e1047e 0x20428385f30156)) (q (w 0xc00785f7024e 0x261408d40158002 0x1e4c457802b019e 0x5d431489f50302) (w 0x66400785f7002a 0x20403385070386 0x1c2a007c0010006 0xefc373860f01a2)))) (q (q (q (w 0x145424585d705e6 0x66410f820b09ea 0x105c048826d01e2 0x209c4a785eb0e5e) (w 0x2f42be835509b6 0x3ac0af80cd00ba 0x17cc0658261046a 0x40400780030002)) (q (w 0x20141168218802b 0x8404185f70502 0x24c07f80e1011e 0xa2c0788198802f) (w 0xb42fb86290302 0x40078017002a 0x1e4c31440298006 0x3c00b80150bee))) (q (q (w 0xa200ac0030002 0x400780170202 0x5413040178006 0x4ca007c017001e) (w 0x217c01e86d908ee 0x94307869101da 0xd542fb83bf051a 0x454062803a802b)) (q (w 0x5e00180f5001e 0x1cbc2c9801501b1 0x540a2820c802b 0x36c1ef84170b26) (w 0x70c04183cf002e 0x17cc03380f50332 0x3c08a80010bee 0x1eb440c40158006)))))) (q (q (q (q (q (w 0x14c40c8858f0bae 0x33410f81c30106 0x174075808700a6 0x195c37240178006) (w 0x14642e981230de6 0x1c3c1f08871006e 0xa0c50d87e9078e 0x3840cd87ad020a)) (q (w 0x63c1c789530326 0x21c0468053002e 0x45400085f70be6 0x17406680eb027a) (w 0xa60078003002a 0x384041822d0331 0x17401480930042 0xc0008015019a))) (q (q (w 0xa604a803a802b 0x1cbc12d80ab0019 0xa401083df0276 0x19c0cc81c30106) (w 0xc00085f70be6 0x6fa014c015024e 0x4e407f402d823a 0x3040438199009e)) (q (w 0x6201bc003071e 0xdc0d9822d035e 0x42fb85f30f26 0x660078029002a) (w 0x1cbc03187c50c41 0x14b429085d10ad6 0x96c010808f01be 0x1c049818d01fe)))) (q (q (q (w 0x5409380290032 0x70a00ac0030002 0x7a40cc854109ee 0x5e0018017005a) (w 0x24c047806901fd 0x5a00cc003000e 0x12f435180190f26 0x60439987390aae)) (q (w 0x17dc2f980150152 0xc00781150002 0x73c239800a802b 0x400a826101ea) (w 0x1a8c04d4017801e 0xd5408a84bd0b76 0x9439740198382 0x8406f85d10ad6))) (q (q (w 0x96c09d81e300ea 0x7a41aa80170032 0x17dc2f982610382 0x55c27b8003032a) (w 0x5e0078001002a 0x3439740198156 0x26c41f98404801b 0x10e41e6852f07ba)) (q (w 0x96c0f1845700de 0x11ac26a84d3001a 0x14049801908da 0x17dc00b81270202) (w 0x540cb856d039e 0x3c08a80010be6 0x1b4192400d8006 0x16d400680a913ea))))) (q (q (q (q (w 0x17dc08a801500be 0x360008003001e 0x82410381b512a5 0x9cc0d6400f8072) (w 0x7c070800f0a0e 0x1e4013820f0be6 0x408f8047062e 0x86a007c00d0006)) (q (w 0xc5c03c8027003e 0x3408f8001008e 0x5dc15640158006 0xe40078127002a) (w 0x1d419082f30f46 0x1e401380e104b6 0x47c0008047062e 0xe5a000c003001a))) (q (q (w 0x4398870f0116 0x14140a0400383d2 0x2c7a006c00302c6 0x8d2007c3270316) (w 0x40068015844a 0xc6439240038006 0x5e0008003001b 0xd200cc3190e15)) (q (w 0x27d4004862901ce 0x1fc5ad401f82ea 0x1e6c1cb85c700b2 0x3aa010c1a5097a) (w 0xa1c010802583d2 0x29bc16f8283051e 0x124c3058727034a 0x262c000402181da)))) (q (q (q (w 0xe541418024804f 0x3b4010802705be 0x12f43cd870f0472 0x5c00084930c16) (w 0x107c1e240038006 0x19cc34a852908f2 0x158427d85790aee 0x17f4035858904be)) (q (w 0x182c1f486ab0b3e 0x91200bc4930d66 0xf52010c4bd0f36 0x960008003024e) (w 0x2013c0c70941 0x99439240298116 0x41ec8649048e 0xb543b78724805b))) (q (q (w 0x119c1f48667005a 0x91a016c5f50002 0xa401640358216 0x40098aaa805b) (w 0x4e000808b005a 0x1924016c2650069 0xd600083d908ce 0x13744b6807b1421)) (q (w 0x107420781f30016 0x49c263877901f6 0x35c06e83d50de2 0xde00085f708ce) (w 0xee39780ed08cd 0x2a01ac035006e 0x12b4237815b00f6 0xb4c00b40379156))))))) (q (q (q (q (q (q (w 0x1cdc39c846905f2 0x49c39280370966 0x119c3b180d702de 0x429d850907b2) (w 0x9400980350076 0x5e01480010632 0xb4014c5f70e49 0x41ec864908ce)) (q (w 0x110a016c0010116 0x18243ed895b0816 0xb5c2c585a30b42 0x84124826304be) (w 0x56c41381e908b6 0xefc341822501f6 0x35c00083d90c92 0x1d0c3a286f90e5a))) (q (q (w 0xd607480dd01c6 0x6140b081eb0199 0xd54270814b0dfe 0x1bc41fe87a50d3e) (w 0xde093872b0e52 0x92416b85fd0e6d 0x56c41381e908b6 0xf64324822501f6)) (q (w 0x35c00084930d66 0x49c23380dd0dea 0xdc1df860f02de 0xfa436386ab006a) (w 0x1cbc23380dd0632 0x183c0b78127092e 0xb40458001077e 0x400b8013004a)))) (q (q (q (w 0x440b840138e1e 0x401c800c8023 0x5e18c8000801b 0x3400940258e4a) (w 0xc7c0db80468027 0x7e086801e805b 0xa3c22f845d1189 0x1040cd81a303f2)) (q (w 0x22c0e28021048e 0xefc344860f01da 0x124c35983d90c92 0x1c94132817b0472) (w 0x1c3c00080130bee 0x152c0e68988806b 0xb7c460819b114e 0x10c05d8283016e))) (q (q (w 0x240ba80ab04e2 0x51c0e2403b8e1e 0xf639c86ff0e6e 0x3b410887250076) (w 0xefc30780350e1e 0xfa436383d90cb2 0xee00080130472 0x1eba00fc01f0025)) (q (w 0x1c3c311826500ee 0x8e41ec8659074a 0xd400086ff0156 0xd6009803b02f6) (w 0x71401780370e59 0x1c3c076872b003e 0x1b1c35583bf0c1e 0x4009823907d2))))) (q (q (q (q (w 0x12140878200805f 0xf411280ab0086 0x24014802f0bea 0xefc307870f01da) (w 0x8e401a83e90d8e 0x52014c0010026 0x22c055802103d2 0xa41d282650c52)) (q (w 0x560008013006a 0x183c36385f70079 0x8e407683bf07d2 0x438780ab0bea) (w 0xa600980150006 0x54001810d0025 0x563d180038052 0x7a410d802d0bf1))) (q (q (w 0x18a404582650042 0x4c00f80150072 0x5600080030072 0xcc04b8159013d) (w 0x8144778007039a 0x112420384dd1312 0x27d40558345107e 0xf4c00481750c52)) (q (w 0x1cc4000808b0472 0xe40098181002a 0xf4c01340038006 0x85c1298800800f) (w 0x564ca80008027 0x27d4378870b01ba 0x7c4fa8016803f 0x662006c9f5001a)))) (q (q (q (w 0x1c400583cd15fa 0x55c0f28823081e 0x140402b80b10282 0x1c00040178006) (w 0x442886f4800f 0x7e00680390e1e 0xafa014c10f02d1 0x208c069882d09a2)) (q (w 0x17c0838a810a96 0x2ec13880430156 0x5f42fb85f50006 0xb6006801f0ca2) (w 0x9ec0fd82f30865 0x84c141805f0332 0x1c3c0018001005a 0x2ec01c80090de6))) (q (q (w 0x19440be85f70662 0x21a006c00d003e 0x11b44ae8023037a 0x1ee200fc0030a02) (w 0x1c944c5808b04ca 0x10740de800a8047 0xc006861508da 0x34543881a805b)) (q (w 0xbe001846d037a 0x1cbc00080ed0045 0x1cbc07680148047 0x5601680010032) (w 0x115409180a1031d 0x26d4453851b03be 0x6644c2897b0372 0x15940eb800b00e6)))))) (q (q (q (q (q (w 0x3f412c81e50462 0x4280801f02ba 0x17e4008800d0006 0x1d4427686788023) (w 0x34001846d005e 0x64011870e8033 0x5600a85f90022 0xfbc00cc0f70015)) (q (w 0x8e00180ef001a 0x2c13f884d1451 0xc01185f904ee 0x540ee8269001a) (w 0x6c02d40158006 0x140400689b5155a 0x2cc092401b8006 0x6c0dc81d5034e))) (q (q (w 0x57411881d70332 0x34000850101fa 0x17cc0c0800902ea 0x6e00180150c52) (w 0x6c398874b0ca9 0x8e4387872505fe 0x400a85f30e6e 0x18a405580168037)) (q (w 0x4600880150036 0x182c3438699004d 0x22c1e982470c86 0x3b413280010472) (w 0x1c944c5870f0472 0x400a80110e62 0x3407980188023 0xbac13e816c802f)))) (q (q (q (w 0x1ec0388017025a 0x3400180ef050a 0x4600a86290022 0x10ca003c0070e61) (w 0x108c0fc82f5015a 0x7b40fa81a3033a 0x22c0e28021048e 0x183c25e879b01da)) (q (w 0x27dc1f68239140e 0x514284840104ca 0x1ce41f486ab0b8a 0x1ccc31487250be6) (w 0x4012870f0022 0x1a1c30580ed000e 0x8e438784930d32 0x26ec5354007804a))) (q (q (w 0x2b40fc840b0092 0x262c25e8681038a 0x28c537819b0346 0x514399872505fe) (w 0x3b400387370c52 0x281c30784930c16 0x8e438780110002 0x1f3c00b4007804a)) (q (w 0x96c09681c90222 0x412480210336 0x1e6c0f4800d0006 0x1c142808b097a) (w 0x940ba86290302 0x17d4003c0030002 0x561fd80a48023 0x48c19383bb0212))))) (q (q (q (q (w 0xc0ae800d0316 0x5e00380390002 0x4d420381270da5 0xb0c19389450456) (w 0xe40ae800d0246 0xc28089850116 0x1ed200cc001000e 0x2e42cb859508d6)) (q (w 0xc0c383bd0242 0x10a00dc007001a 0x644a283d700e2 0x5c296801b0246) (w 0x3f40ae898512f6 0x7c2fb81e50016 0x34000850100ae 0xc00380110072))) (q (q (w 0x662fb8006802f 0x1340cc83b71609 0x974066816900a6 0x2c0448a35029a) (w 0x894001846d113a 0x34003818b0002 0x22412e81988037 0x123a00fc0070006)) (q (w 0x1704018800f0176 0x974014801f128a 0xc082800b0112 0x34003818b0072) (w 0x8a44bd809c801f 0x76420b81690b26 0x140c580010006 0x1c13c800d0056)))) (q (q (q (w 0x9ec02189cc803f 0x164c0cc80e512f6 0x9740ec8417003e 0x1c0c580030002) (w 0x7e006802b000a 0x15040f488db0181 0x182c2ab870f09ee 0x1ce425287f70926)) (q (w 0xe439787330022 0xbcc08180170036 0x34003818b03fa 0x25ec00a81648043) (w 0x62c0c982790042 0xe400c800f0056 0x400b82250036 0x12a00ac00d000e))) (q (q (w 0x66413d89cd01da 0x183c00a80e504ce 0x49c055870f077e 0x3c002802b003e) (w 0x340c5801b0e5e 0x5c11280030072 0x4a00ac0070002 0x41d284bd0f86)) (q (w 0x4e003852d0e66 0x19e200ac017002a 0x288c0158751085a 0x29c0de800b005e) (w 0x62c00a800308da 0x59a00bc00d000e 0x6e001810700a2 0x79c09183ff0a6d)))))))) (q (q (q (q (w 0x34000821d003a 0x273200ec0070072 0x66413d801d03f6 0x62c002802b128a) (w 0x3a002c00d000e 0x97400dc0050036 0x760038003026a 0x196400fc2d90e21)) (q (w 0x30414183d90866 0x40c0fe807105e6 0x1c3c006818b0002 0xe1a010c0070072) (w 0x99c1e081e904b6 0x2514002864900ca 0x254010800f07b2 0x62c0008003003a))) (q (q (w 0x1cbc00a8019001a 0x236a00bc007002e 0x40c0fe80d905e6 0x1cbc38783d90cb2) (w 0x4400185030466 0x340c580170032 0x6c0038039002a 0x140c00c823304ba)) (q (w 0x4400b8003002a 0xb6a00dc0070072 0x242c1798283003e 0xc000819703fa) (w 0x1c01c800d0316 0x140728266803b 0x6c044800f003a 0x89438783d90cb2)))) (q (q (w 0x64119872f0002 0x5c00180150a06 0x1600380390022 0xf3c564869d0a21) (w 0x3e441384b1024e 0x2bc005875109ee 0x29c0de8731005e 0xc004870f08da)) (q (w 0x40458011001a 0x1c01c80150032 0xc03e872e8007 0xe400a8001000a) (w 0x140094001800e 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h56 h59 h61 h79 h95 h97 h103 h109 h112 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2569729 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1053,(R u98 Z1840 98),Z3321⟩,⟨(R u39 (R u15 Z315 15) 39),(R Z1234 u120 120),(R u34 Z2134 34),Z3684⟩,⟨(R Z559 u79 79),Z1402,Z2525,Z3959⟩,⟨(R u15 Z785 15),Z1538,Z2921,(R u15 Z785 15)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1089 18),(R u34 Z1917 34),Z3464⟩,⟨Z402,Z1274,(R (R Z2196 u47 47) u59 59),Z3803⟩,⟨Z615,Z1430,Z2647,Z4063⟩,⟨Z926,(R u63 (R u15 Z1572 15) 63),Z2968,Z926⟩⟩,⟨⟨(R u1 Z211 1),Z1141,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3538⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2253,Z3864⟩,⟨(R u109 Z664 109),(R Z1471 u61 61),(R (R Z2722 u55 55) u61 61),Z4160⟩,⟨Z963,(R Z1653 u95 95),(R Z3016 u114 114),Z963⟩⟩,⟨⟨Z276,Z1187,(R (R Z2086 u33 33) u45 45),Z3594⟩,⟨Z522,Z1369,Z2329,Z3902⟩,⟨Z721,Z1509,(R u56 Z2768 56),Z721⟩,⟨(R u82 Z1010 82),(R (R Z1794 u97 97) u103 103),(R (R Z3200 u61 61) u64 64),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1064,(R u39 Z1855 39),Z3328⟩,⟨(R u39 Z319 39),Z1242,(R u98 Z2152 98),Z3722⟩,⟨Z572,Z1410,Z2594,Z4034⟩,⟨Z817,Z1546,(R (R Z2934 u59 59) u61 61),Z817⟩⟩,⟨⟨Z139,(R u82 Z1108 82),(R u98 Z1937 98),Z3489⟩,⟨(R u1 Z417 1),(R Z1285 u81 81),(R (R Z2217 u111 111) u123 123),Z3823⟩,⟨(R u15 Z619 15),Z1438,(R u56 Z2664 56),Z4074⟩,⟨(R Z938 u17 17),Z1618,Z2978,(R Z938 u17 17)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1155 u55 55),Z2011,Z3543⟩,⟨Z459,(R u82 Z1332 82),Z2265,Z3874⟩,⟨Z675,Z1481,Z2736,Z675⟩,⟨(R Z969 u81 81),(R u98 Z1736 98),(R (R Z3093 u59 59) u64 64),(R Z969 u81 81)⟩⟩,⟨⟨Z288,(R u56 Z1197 56),Z2094,Z3615⟩,⟨(R u15 Z529 15),(R (R Z1389 u95 95) u123 123),(R u109 Z2361 109),Z3913⟩,⟨(R u15 Z729 15),Z1514,Z2789,(R u15 Z729 15)⟩,⟨Z1023,(R u34 Z1802 34),(R u128 Z3218 128),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1071 u81 81),(R u109 Z1887 109),Z3339⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1259 u17 17),(R u98 Z2160 98),Z3763⟩,⟨Z599,Z1420,(R (R Z2620 u55 55) u59 59),Z4044⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z1557 63),Z2948,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z184,(R u82 Z1119 82),(R u98 Z1944 98),Z3498⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3835⟩,⟨(R u15 Z632 15),Z1444,Z2682,(R (R Z4135 u48 48) u112 112)⟩,⟨Z949,(R Z1630 u64 64),Z2992,Z949⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1177 u95 95) u119 119),(R u56 Z2027 56),Z3566⟩,⟨Z498,Z1343,(R u109 Z2307 109),Z3881⟩,⟨Z713,(R (R Z1497 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z713⟩,⟨(R u18 Z981 18),(R u39 Z1751 39),(R u128 Z3114 128),(R u18 Z981 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1211,Z2106,Z3619⟩,⟨Z536,(R (R Z1393 u95 95) u123 123),(R u109 Z2365 109),Z3925⟩,⟨(R (R u15 Z749 15) u47 47),Z1528,(R u56 Z2872 56),(R (R u15 Z749 15) u47 47)⟩,⟨Z1037,(R u98 Z1826 98),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1076,(R u34 Z1906 34),Z3445⟩,⟨Z353,Z1265,Z2174,Z3787⟩,⟨Z611,Z1425,(R (R Z2641 u119 119) u123 123),Z4050⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z1566 63),(R (R Z2961 u123 123) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z191 u66 66),Z1129,Z1955,Z3521⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),Z2233,Z3854⟩,⟨Z652,Z1455,(R (R Z2699 u114 114) u120 120),(R (R Z4140 u48 48) u112 112)⟩,⟨Z953,(R u128 Z1648 128),Z2998,Z953⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1181 u95 95) u119 119),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3579⟩,⟨(R u15 Z513 15),(R Z1363 u59 59),(R (R u109 Z2324 109) u111 111),Z3885⟩,⟨Z717,Z1502,(R u56 Z2756 56),Z717⟩,⟨(R u82 Z1000 82),Z1780,Z3177,(R u82 Z1000 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1222,(R u34 Z2122 34),Z3639⟩,⟨Z547,Z1398,Z2499,Z3939⟩,⟨(R u15 Z779 15),Z1533,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u15 Z779 15)⟩,⟨(R Z1046 u17 17),(R u98 Z1836 98),(R u128 (R (R Z3316 u112 112) u120 120) 128),(R Z1046 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1057,(R u98 Z1841 98),Z3323⟩,⟨(R u39 Z316 39),Z1235,(R u98 Z2145 98),Z3686⟩,⟨(R Z560 u79 79),Z1403,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3960⟩,⟨Z794,Z1540,Z2922,Z794⟩⟩,⟨⟨(R u65 Z128 65),Z1100,(R u34 Z1922 34),Z3465⟩,⟨Z403,Z1277,Z2198,Z3806⟩,⟨Z616,Z1432,(R u56 Z2652 56),Z4064⟩,⟨Z934,(R u63 (R u15 Z1573 15) 63),Z2969,Z934⟩⟩,⟨⟨(R u1 Z212 1),(R Z1151 u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3539⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2257,Z3866⟩,⟨(R Z665 u79 79),(R Z1473 u61 61),(R (R Z2724 u55 55) u61 61),Z4161⟩,⟨(R Z964 u81 81),(R u34 Z1719 34),(R Z3017 u114 114),(R Z964 u81 81)⟩⟩,⟨⟨Z281,(R u56 Z1189 56),(R (R Z2089 u33 33) u45 45),Z3596⟩,⟨(R u15 Z524 15),Z1370,Z2348,Z3903⟩,⟨Z723,Z1510,(R Z2778 u50 50),Z723⟩,⟨(R u82 Z1011 82),(R (R Z1795 u97 97) u103 103),(R (R Z3201 u61 61) u64 64),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1065,(R u39 Z1868 39),Z3333⟩,⟨(R u39 (R u15 Z320 15) 39),Z1247,(R u98 Z2154 98),Z3745⟩,⟨Z593,Z1412,(R (R Z2615 u55 55) u59 59),Z4035⟩,⟨Z820,Z1548,(R (R Z2935 u59 59) u61 61),Z820⟩⟩,⟨⟨Z172,(R u82 Z1109 82),(R u98 Z1938 98),Z3491⟩,⟨(R u1 Z420 1),(R Z1286 u81 81),(R Z2218 u111 111),Z3826⟩,⟨(R u15 Z620 15),Z1439,(R u56 Z2665 56),Z4077⟩,⟨(R Z940 u17 17),Z1623,(R Z2989 u50 50),(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1156,(R u56 (R u39 Z2014 39) 56),Z3553⟩,⟨Z486,(R u82 Z1334 82),Z2269,Z3875⟩,⟨Z681,Z1490,Z2745,Z681⟩,⟨Z970,(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),Z970⟩⟩,⟨⟨Z289,(R u56 Z1200 56),(R u109 Z2096 109),Z3616⟩,⟨(R u15 Z530 15),(R (R Z1390 u95 95) u123 123),(R u109 Z2362 109),Z3917⟩,⟨(R u15 Z735 15),Z1516,(R (R Z2800 u114 114) u120 120),(R u15 Z735 15)⟩,⟨Z1025,(R u34 Z1810 34),Z3222,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1072 u81 81),Z1888,Z3341⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1260 u17 17),(R u98 Z2161 98),Z3765⟩,⟨Z605,Z1421,Z2623,Z4045⟩,⟨(R u82 Z906 82),(R u63 Z1560 63),Z2958,(R u82 Z906 82)⟩⟩,⟨⟨Z185,(R u82 Z1120 82),(R u98 Z1948 98),Z3500⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2223,Z3837⟩,⟨(R Z643 u45 45),Z1447,Z2683,(R (R Z4136 u48 48) u112 112)⟩,⟨Z950,(R Z1631 u64 64),Z2994,Z950⟩⟩,⟨⟨(R u65 Z233 65),(R Z1178 u119 119),(R u56 Z2030 56),Z3575⟩,⟨(R Z509 u66 66),Z1344,(R u109 Z2309 109),Z3882⟩,⟨Z714,(R (R Z1499 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z714⟩,⟨(R u82 Z997 82),(R u39 Z1763 39),(R u128 Z3115 128),(R u82 Z997 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1213,(R u109 Z2109 109),Z3620⟩,⟨Z541,Z1394,Z2374,Z3929⟩,⟨(R (R u15 Z750 15) u47 47),Z1529,(R u56 Z2878 56),(R (R u15 Z750 15) u47 47)⟩,⟨Z1038,(R u98 Z1827 98),(R u128 (R u127 Z3291 127) 128),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1077 18),(R u34 Z1910 34),Z3449⟩,⟨Z391,Z1267,(R (R Z2191 u47 47) u59 59),Z3789⟩,⟨Z612,Z1426,(R (R Z2642 u119 119) u123 123),(R (R Z4056 u48 48) u112 112)⟩,⟨Z917,(R u63 Z1568 63),(R (R Z2964 u123 123) u125 125),Z917⟩⟩,⟨⟨Z194,Z1130,(R u39 Z1962 39),Z3524⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),Z2239,Z3858⟩,⟨(R u109 Z653 109),Z1464,Z2700,Z4153⟩,⟨Z960,(R u128 Z1650 128),Z3001,Z960⟩⟩,⟨⟨Z244,Z1182,Z2064,Z3582⟩,⟨(R u15 Z517 15),(R Z1364 u59 59),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3886⟩,⟨Z718,Z1503,(R u56 Z2757 56),Z718⟩,⟨(R u82 Z1007 82),Z1781,Z3194,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1225,(R u34 Z2125 34),Z3641⟩,⟨Z548,Z1399,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3944⟩,⟨(R u15 Z780 15),Z1534,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u15 Z780 15)⟩,⟨(R Z1048 u17 17),(R u98 Z1837 98),Z3317,(R Z1048 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1058,Z1850,Z3325⟩,⟨(R u15 Z317 15),Z1236,(R u98 Z2148 98),Z3706⟩,⟨(R Z564 u79 79),Z1404,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4019⟩,⟨Z814,Z1541,Z2932,Z814⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1103 82),(R u98 Z1932 98),Z3467⟩,⟨Z404,Z1280,Z2200,Z3809⟩,⟨Z617,Z1436,(R u56 Z2653 56),(R (R Z4070 u48 48) u112 112)⟩,⟨Z935,Z1606,Z2972,Z935⟩⟩,⟨⟨(R u1 Z213 1),(R Z1153 u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3540⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2258,Z3868⟩,⟨Z671,Z1478,(R (R Z2726 u55 55) u61 61),Z4167⟩,⟨(R Z966 u81 81),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3071,(R Z966 u81 81)⟩⟩,⟨⟨Z282,(R u56 Z1191 56),(R u109 Z2091 109),Z3613⟩,⟨(R u15 Z525 15),Z1381,Z2349,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u15 Z725 15),Z1512,Z2787,(R u15 Z725 15)⟩,⟨(R u82 Z1012 82),Z1799,(R u128 Z3215 128),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1069,(R (R Z1877 u33 33) u45 45),Z3335⟩,⟨Z329,Z1248,(R u98 Z2157 98),Z3749⟩,⟨Z594,Z1413,(R (R Z2616 u55 55) u59 59),Z4039⟩,⟨(R (R Z826 u79 79) u112 112),Z1551,(R (R Z2938 u59 59) u61 61),(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨Z175,(R u82 Z1113 82),(R u98 Z1942 98),Z3495⟩,⟨(R u1 Z423 1),(R Z1287 u81 81),(R (R Z2219 u111 111) u123 123),Z3829⟩,⟨(R u15 Z621 15),Z1440,(R Z2671 u50 50),Z4078⟩,⟨(R Z941 u17 17),(R Z1628 u64 64),(R Z2990 u50 50),(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),Z1167,(R u56 (R u39 Z2017 39) 56),Z3559⟩,⟨Z489,Z1337,(R Z2270 u112 112),Z3879⟩,⟨Z703,(R (R Z1495 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z703⟩,⟨(R u18 Z971 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3096 u59 59) u64 64),(R u18 Z971 18)⟩⟩,⟨⟨Z293,(R u56 Z1202 56),(R u109 Z2102 109),Z3617⟩,⟨(R u15 Z531 15),(R Z1391 u123 123),(R u109 Z2363 109),Z3918⟩,⟨(R (R u15 Z747 15) u47 47),Z1519,(R (R Z2801 u114 114) u120 120),(R (R u15 Z747 15) u47 47)⟩,⟨Z1027,(R u34 Z1811 34),Z3223,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1074 u81 81),(R u109 Z1898 109),Z3378⟩,⟨(R (R Z351 u79 79) u103 103),Z1262,(R u98 Z2163 98),Z3773⟩,⟨Z606,Z1423,Z2624,Z4048⟩,⟨(R u82 Z907 82),(R u63 Z1562 63),(R (R Z2959 u123 123) u125 125),(R u82 Z907 82)⟩⟩,⟨⟨Z187,(R u82 Z1121 82),(R u98 Z1949 98),Z3505⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),Z2226,Z3848⟩,⟨Z650,Z1452,Z2693,(R (R Z4138 u48 48) u112 112)⟩,⟨Z951,(R u128 Z1645 128),Z2995,Z951⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1179 u95 95) u119 119),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3577⟩,⟨(R Z510 u66 66),Z1349,(R u109 Z2320 109),Z3883⟩,⟨Z715,Z1500,Z2753,Z715⟩,⟨(R u82 Z998 82),(R u39 Z1764 39),Z3117,(R u82 Z998 82)⟩⟩,⟨⟨Z300,Z1214,(R Z2114 u97 97),Z3632⟩,⟨Z542,Z1395,(R Z2381 u112 112),(R (R Z3931 u48 48) u112 112)⟩,⟨Z777,Z1530,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z777⟩,⟨Z1039,(R u98 Z1828 98),(R u128 (R u127 Z3294 127) 128),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1081 18),(R u34 Z1912 34),Z3460⟩,⟨Z400,Z1268,(R (R Z2193 u47 47) u59 59),Z3792⟩,⟨Z613,Z1428,(R (R Z2645 u119 119) u123 123),Z4059⟩,⟨Z922,(R u63 (R u15 Z1569 15) 63),Z2965,Z922⟩⟩,⟨⟨(R u1 Z205 1),Z1132,(R u39 Z1965 39),Z3528⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2243,Z3860⟩,⟨(R u109 Z654 109),(R Z1469 u61 61),Z2719,Z4156⟩,⟨Z961,(R u128 Z1651 128),(R Z3012 u114 114),Z961⟩⟩,⟨⟨(R Z269 u2 2),Z1184,Z2067,Z3589⟩,⟨(R u15 Z518 15),(R Z1366 u59 59),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3900⟩,⟨Z719,Z1504,Z2762,Z719⟩,⟨(R u82 Z1008 82),Z1782,(R (R Z3198 u61 61) u64 64),(R u82 Z1008 82)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1230 u120 120),(R u34 Z2128 34),Z3665⟩,⟨Z554,Z1400,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3946⟩,⟨(R u15 Z782 15),Z1535,Z2912,(R u15 Z782 15)⟩,⟨Z1051,(R u98 Z1838 98),Z3318,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1063,Z1852,Z3327⟩,⟨(R u39 (R u15 Z318 15) 39),Z1239,(R u98 Z2151 98),Z3719⟩,⟨Z565,Z1407,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4025 u48 48) u112 112)⟩,⟨Z815,Z1542,(R (R Z2933 u59 59) u61 61),Z815⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1107 82),(R u98 Z1936 98),Z3488⟩,⟨Z405,(R Z1282 u81 81),Z2211,Z3810⟩,⟨Z618,Z1437,Z2655,Z4073⟩,⟨Z937,Z1617,Z2977,Z937⟩⟩,⟨⟨(R u65 Z221 65),(R Z1154 u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3542⟩,⟨Z455,(R u82 Z1331 82),Z2259,Z3873⟩,⟨Z674,Z1479,Z2732,Z674⟩,⟨(R Z967 u81 81),(R u98 Z1735 98),(R (R Z3092 u59 59) u64 64),(R Z967 u81 81)⟩⟩,⟨⟨Z287,(R u56 Z1192 56),Z2093,Z3614⟩,⟨Z528,(R Z1388 u95 95),(R (R Z2351 u45 45) u48 48),Z3912⟩,⟨(R u15 Z726 15),Z1513,Z2788,(R u15 Z726 15)⟩,⟨Z1021,(R u34 Z1801 34),(R u128 Z3216 128),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1070 u81 81),(R u109 Z1886 109),Z3337⟩,⟨Z332,Z1251,(R u98 Z2158 98),Z3756⟩,⟨Z595,Z1414,(R (R Z2619 u55 55) u59 59),(R (R Z4041 u48 48) u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),Z1552,Z2947,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨Z176,(R u82 Z1115 82),(R u98 Z1943 98),Z3496⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3830⟩,⟨(R u15 Z630 15),Z1442,Z2681,(R (R Z4115 u48 48) u112 112)⟩,⟨Z948,(R Z1629 u64 64),(R Z2991 u50 50),Z948⟩⟩,⟨⟨(R u65 Z231 65),(R Z1176 u95 95),(R u56 (R u39 Z2021 39) 56),Z3560⟩,⟨Z497,Z1341,(R Z2275 u112 112),Z3880⟩,⟨Z704,(R (R Z1496 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z704⟩,⟨(R u18 Z972 18),Z1746,(R u128 Z3110 128),(R u18 Z972 18)⟩⟩,⟨⟨(R Z294 u66 66),Z1210,(R u109 Z2103 109),Z3618⟩,⟨Z532,(R (R Z1392 u95 95) u123 123),(R u109 Z2364 109),Z3923⟩,⟨(R (R u15 Z748 15) u47 47),Z1527,(R (R Z2805 u114 114) u120 120),(R (R u15 Z748 15) u47 47)⟩,⟨Z1032,(R u34 Z1813 34),(R Z3228 u125 125),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1075 u81 81),(R (R Z1901 u97 97) u103 103),Z3424⟩,⟨(R (R Z352 u79 79) u103 103),Z1264,Z2166,Z3774⟩,⟨Z607,Z1424,Z2636,Z4049⟩,⟨(R u82 Z910 82),(R u63 (R u15 Z1563 15) 63),(R (R Z2960 u123 123) u125 125),(R u82 Z910 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1126,(R u98 Z1950 98),Z3517⟩,⟨(R u65 Z440 65),Z1311,Z2231,Z3849⟩,⟨(R u109 Z651 109),Z1453,(R (R Z2694 u114 114) u120 120),(R (R Z4139 u48 48) u112 112)⟩,⟨Z952,(R u128 Z1647 128),Z2997,Z952⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1180 u95 95) u119 119),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3578⟩,⟨Z512,Z1355,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3884⟩,⟨Z716,Z1501,(R u56 Z2755 56),Z716⟩,⟨(R u82 Z999 82),Z1766,(R Z3121 u123 123),(R u82 Z999 82)⟩⟩,⟨⟨(R u15 Z305 15),Z1216,(R u34 Z2119 34),Z3635⟩,⟨Z546,Z1397,Z2488,Z3938⟩,⟨(R u15 Z778 15),Z1532,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u15 Z778 15)⟩,⟨Z1043,(R u98 Z1829 98),(R u128 (R u127 Z3297 127) 128),Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1087 18),(R u34 Z1916 34),Z3462⟩,⟨Z401,Z1273,(R (R Z2195 u47 47) u59 59),Z3800⟩,⟨Z614,Z1429,(R (R Z2646 u119 119) u123 123),Z4060⟩,⟨Z924,(R u63 Z1571 63),Z2966,Z924⟩⟩,⟨⟨(R u1 Z206 1),Z1135,(R u39 Z1971 39),Z3536⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2252,Z3861⟩,⟨(R u109 Z663 109),(R Z1470 u61 61),(R (R Z2721 u55 55) u61 61),Z4157⟩,⟨Z962,(R u128 Z1652 128),(R Z3015 u114 114),Z962⟩⟩,⟨⟨Z275,(R u56 Z1186 56),Z2080,Z3591⟩,⟨(R u15 Z519 15),(R Z1367 u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3901⟩,⟨Z720,Z1507,(R u56 Z2767 56),Z720⟩,⟨(R u82 Z1009 82),Z1792,(R (R Z3199 u61 61) u64 64),(R u82 Z1009 82)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1231 u120 120),(R u34 Z2131 34),Z3683⟩,⟨Z558,Z1401,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u15 Z783 15),Z1536,Z2920,(R u15 Z783 15)⟩,⟨Z1052,(R u98 Z1839 98),Z3319,Z1052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
