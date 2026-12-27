import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 1400995) (lf 15906480269) (lf 2072701)) (node (lf 113809185431691) (lf 792729753094504590) (lf 48934106587159) (lf 3539279)) (node (lf 87421443301523) (lf 1515577) (lf 106994141370980030466244642) (lf 11678187544)) (node (lf 6936696433977169445004) (lf 106115221553312) (lf 1657386792527921232) (lf 16912449571))) (node (node (node (lf 10134560903) (lf 16242221170) (lf 10134560903) (lf 10134560903)) (lf 10846928731713944436742) (lf 62127843434569) (lf 3449251)) (node (lf 7600842271574514024582) (lf 106114751783081) (lf 66526426882073) (lf 3228003)) (node (lf 7896026202252887867526) (lf 106115288703129) (lf 1612345298024710182) (lf 10469531676)) (node (lf 18144022470673) (lf 47834057990151) (lf 7852679219) (lf 105565330604086))) (node (node (node (lf 110512261177481) (lf 136355683172466) (lf 110512261177481) (lf 110512261177481)) (lf 11342766217) (lf 132505178595473) (lf 3309861)) (node (lf 1204243) (lf 11289920812058490978322) (lf 8265118743802991411352) (lf 3342709)) (node (lf 1269787) (lf 11946770586) (lf 136905372803273) (lf 113260301500446)) (node (lf 53328528744465) (lf 5973352521) (lf 112434676543674628493180980) (lf 123158187999296))) (node (node (lf 86321394720907) (lf 8633859947400709554314) (lf 16309215443) (lf 3473729)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 16980386005) (lf 11678122000)) (node (lf 10671579275) (lf 106115557073053) (lf 129758144315562) (lf 1335363)) (node (lf 106113677893777) (lf 15772262603) (lf 1892567) (lf 16643981379)))) (node (node (node (node (lf 1335431) (lf 15033213024) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 1504246261309030414) (lf 16980549869)) (node (lf 96217938927759) (lf 96768768655502) (lf 1540278906820018198) (lf 3424599)) (node (lf 100615985504407) (lf 66524816023607) (lf 1089999767986790562) (lf 117657945423896)) (node (lf 1288047087694594062) (lf 811075) (lf 132507057856721) (lf 1425475))) (node (node (node (lf 13355835527) (lf 128658296356966) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 62128917192781) (lf 3522833)) (node (lf 97316511015053) (lf 132504104607919) (lf 123709622509781) (lf 3457383)) (node (lf 84628054252200188107210760) (lf 136902151184553) (lf 15638257831) (lf 15369207836)) (node (lf 35736342749209) (lf 127007486189767) (lf 16443662515) (lf 123157516910646))) (node (node (lf 5033287691) (lf 15637815465) (lf 132506252353737) (lf 3309863)) (node (lf 5570256915) (lf 12282388627) (lf 1663131) (lf 3449251)) (node (lf 87421711769747) (lf 68723839311901) (lf 9150634525732254580904) (lf 15369224222)) (node (lf 88521357631633) (lf 13490512009) (lf 139104933028053) (lf 128655746220096))) (node (node (lf 112710479126669) (lf 11879686315) (lf 1744981) (lf 3178821)) (node (lf 99516339658901) (lf 16443220149) (lf 16980385949) (lf 113259361976336)) (node (lf 1286173) (lf 1581121) (lf 68727060930667) (lf 14362632278)) (node (lf 123705863905425) (lf 15772246155) (lf 2039929) (lf 13825253454)))) (node (node (node (node (lf 89070240874630) (lf 131956428636256) (lf 89070240874630) (lf 89070240874630)) (lf 1482921) (lf 114363102478534) (lf 3162371)) (node (lf 113810124955787) (lf 62126769446957) (lf 972895731106496662) (lf 3318163)) (node (lf 118209782161559) (lf 66524816023577) (lf 1876195) (lf 133051108442136)) (node (lf 88521357582479) (lf 1876169) (lf 132506990739664) (lf 1425509))) (node (node (node (lf 7305658333200028598407) (lf 138553901154406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338427527) (lf 123709085573325) (lf 3359007)) (node (lf 97316510998665) (lf 132503030833297) (lf 136903762043081) (lf 3285391)) (node (lf 101715094462601) (lf 9150418326558640242840) (lf 1044962122311188646) (lf 136349911810076)) (node (lf 53330676293663) (lf 127008023109831) (lf 16309182643) (lf 128655075131446))) (node (node (lf 11476787339) (lf 11745468587) (lf 8265082710607389065360) (lf 3359031)) (node (lf 12013707411) (lf 1482805) (lf 1843405) (lf 3219847)) (node (lf 10537361555) (lf 16980123837) (lf 7315742795) (lf 133051511095326)) (node (lf 106113677910169) (lf 15638143177) (lf 9298276040562678857908) (lf 138551351017536))) (node (node (lf 1171471) (lf 11879686285) (lf 1745107) (lf 3211591)) (node (lf 30238650343447) (lf 1396146674501828646) (lf 193520556769312) (lf 128652524994576)) (node (lf 103914386186389) (lf 1441187618644951072) (lf 132507057873069) (lf 15436374118)) (node (lf 8264866511433774596240) (lf 7315497035) (lf 1693419988130136120) (lf 133054732320846)))) (node (node (node (node (lf 2617368583) (lf 15704342629) (lf 2617368583) (lf 2617368583)) (lf 1876149) (lf 113813011087502) (lf 3285391)) (node (lf 113811198697607) (lf 62126769446929) (lf 53332287348809) (lf 3490145)) (node (lf 118208171532423) (lf 106115288719513) (lf 1892455) (lf 10940022812)) (node (lf 87971601760398) (lf 125358554317000) (lf 1085497268139327664) (lf 16107552880))) (node (node (node (lf 92919001325703) (lf 138554169589866) (lf 92919001325703) (lf 92919001325703)) (lf 3825606697) (lf 132505178595529) (lf 3522847)) (node (lf 7674638247921714299016) (lf 132504104607889) (lf 136903762026649) (lf 3482023)) (node (lf 7969822190145161576596) (lf 12013887643) (lf 66528037642281) (lf 11678236702)) (node (lf 35736342732817) (lf 1035941177416278150) (lf 68727597867123) (lf 138550679928886))) (node (node (lf 13624500363) (lf 11745452171) (lf 12470512450370236071954) (lf 3350935)) (node (lf 14161207443) (lf 12416622771) (lf 1745053) (lf 83572547584016)) (node (lf 1286299) (lf 16980091053) (lf 130307900137643) (lf 1425571)) (node (lf 123708011454623) (lf 58829174317131) (lf 2039991) (lf 15435874371))) (node (node (lf 43432789794827) (lf 97318524510375) (lf 2007253) (lf 3359055)) (node (lf 47832446984211) (lf 12416639155) (lf 15101272273) (lf 138548129792016)) (node (lf 103914386137229) (lf 869298094524989600) (lf 8855504637150434525356) (lf 16241279011)) (node (lf 319523) (lf 1712333) (lf 1024115) (lf 14362124374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466531) (lf 1695823) (lf 8389566573)) (node (lf 87420906365063) (lf 96768768688294) (lf 1540279456911474758) (lf 3277139)) (node (lf 100615582834835) (lf 35737953558581) (lf 133606435250403) (lf 100065759117336)) (node (lf 1302559) (lf 581699) (lf 1657386792527921200) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 16644874360) (lf 11208302727) (lf 11208302727)) (lf 10847144904496058220550) (lf 62128917192783) (lf 3482023)) (node (lf 1187857) (lf 97318524493969) (lf 66526963769429) (lf 3309923)) (node (lf 7896026205551489900678) (lf 136902151184565) (lf 15638257891) (lf 113260167282716)) (node (lf 35736342749213) (lf 56630151012359) (lf 64329148424243) (lf 12214362166))) (node (node (node (lf 110512261243017) (lf 138554706460786) (lf 110512261243017) (lf 110512261243017)) (lf 15637749927) (lf 132506252353741) (lf 3326245)) (node (lf 3422740499) (lf 12282405043) (lf 9150562459341049888920) (lf 3252619)) (node (lf 17044376608787) (lf 1548349) (lf 136905372803241) (lf 117658348077086)) (node (lf 53330676293657) (lf 14027399367) (lf 139104933028083) (lf 12885729344))) (node (node (lf 95118293049483) (lf 4094042157) (lf 14430134419) (lf 3506497)) (node (lf 86321931657363) (lf 12416622741) (lf 15101239453) (lf 100065222246416)) (node (lf 1302683) (lf 139101174472877) (lf 1062978719843958954) (lf 13825064995)) (node (lf 123705863938193) (lf 15772278987) (lf 1892535) (lf 16912449603)))) (node (node (node (node (lf 1204363) (lf 15369764960) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 1504245711217672206) (lf 16980549821)) (node (lf 113810124972175) (lf 96218677297294) (lf 14564384979) (lf 3473751)) (node (lf 118208171548823) (lf 66524279136281) (lf 827491) (lf 123155503644696)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 132507057856689) (lf 13825851470))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 53331750395921) (lf 3522841)) (node (lf 97316511015049) (lf 132503030849681) (lf 119311441764505) (lf 3506535)) (node (lf 84122774184073) (lf 136902151184537) (lf 128108608413863) (lf 128653330300956)) (node (lf 53328528793625) (lf 113812943986823) (lf 134706483585203) (lf 12214640694))) (node (node (lf 9597722763) (lf 12416524425) (lf 123709085524113) (lf 3162419)) (node (lf 5570453523) (lf 16308953267) (lf 14161633435) (lf 3506553)) (node (lf 87421711769739) (lf 12953559221) (lf 9150666052578913616040) (lf 126454441230366)) (node (lf 106113677910173) (lf 14564335817) (lf 139104933028021) (lf 131954281152576))) (node (node (lf 918828891648401546) (lf 12684992683) (lf 5973385299) (lf 3260741)) (node (lf 117108525703317) (lf 16443154581) (lf 1135030265628426396) (lf 117657408552976)) (node (lf 10478020867438799962124) (lf 1441187618913452080) (lf 68727060930637) (lf 15033172003)) (node (lf 123708011454617) (lf 1053955576194228362) (lf 66528306077753) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 133055940280416) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 936862535504150670) (lf 3187075)) (node (lf 113811198697611) (lf 62125695672337) (lf 1777753) (lf 3375457)) (node (lf 100615985488019) (lf 106115288719541) (lf 1908965) (lf 136349643374616)) (node (lf 720663361889681550) (lf 1745101) (lf 132506990739632) (lf 1876142))) (node (node (node (lf 1122313) (lf 131957099724906) (lf 1122313) (lf 1122313)) (lf 8486322021408760414342) (lf 132505178595533) (lf 3440927)) (node (lf 114910844690577) (lf 106114751733905) (lf 119311441666201) (lf 3375473)) (node (lf 119309428007063) (lf 12685041835) (lf 1908841) (lf 138548935098396)) (node (lf 18143888220177) (lf 118211393151111) (lf 133605898215603) (lf 131953610063926))) (node (node (lf 13624270987) (lf 129204361732267) (lf 8855446076609772716176) (lf 3424567)) (node (lf 14161191059) (lf 4094074931) (lf 2072801) (lf 3244411)) (node (lf 10537361555) (lf 12685058205) (lf 7181459531) (lf 136350046027806)) (node (lf 123705863954585) (lf 14564270217) (lf 2040051) (lf 13825065027))) (node (node (lf 17043571204107) (lf 15906250925) (lf 16443416787) (lf 3293511)) (node (lf 47830836387863) (lf 1396146674501828630) (lf 193520556703776) (lf 131951059927056)) (node (lf 103914386186381) (lf 11806208974138999439392) (lf 139104127639757) (lf 15704342563)) (node (lf 8265006124671624773784) (lf 14027432139) (lf 1693419987324829752) (lf 136353267253326)))) (node (node (node (node (lf 4764852231) (lf 15705350250) (lf 4764852231) (lf 4764852231)) (lf 1026919682631073954) (lf 1712209) (lf 3293443)) (node (lf 113811198828687) (lf 106114751783085) (lf 66526963769431) (lf 3514795)) (node (lf 118209782210711) (lf 101717107875993) (lf 57731273252903) (lf 11678220316)) (node (lf 87421510402190) (lf 1630279) (lf 1990771) (lf 16241770610))) (node (node (node (lf 110511187370119) (lf 133057014022256) (lf 110511187370119) (lf 110511187370119)) (lf 7046832169) (lf 114912858284177) (lf 3178789)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 136904298930377) (lf 3506545)) (node (lf 7969822186296669536392) (lf 12617924778) (lf 108807751456828358694338600) (lf 100066161770526)) (node (lf 53328528777233) (lf 1035945575462789254) (lf 66528306159701) (lf 12885450816))) (node (node (lf 7453250302387237781643) (lf 15772016811) (lf 14430150867) (lf 3375425)) (node (lf 12013756563) (lf 12685058227) (lf 2072781) (lf 85771570872336)) (node (lf 10671579283) (lf 16980091037) (lf 129207851638955) (lf 12214255651)) (node (lf 88521223381137) (lf 12175328511995280900106) (lf 1990887) (lf 15704342595))) (node (node (lf 43432789794823) (lf 97318524510351) (lf 1745045) (lf 3440975)) (node (lf 30238650327047) (lf 100617327796375) (lf 15101206689) (lf 85772107743256)) (node (lf 10537312397) (lf 106115490054320) (lf 9298226494919463764140) (lf 16241680498)) (node (lf 417827) (lf 15906513101) (lf 1024107) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 1859747) (lf 1504246261309063238) (lf 8389566525)) (node (lf 96216999387271) (lf 792729753094504590) (lf 1540279456911474710) (lf 3342675)) (node (lf 118207768879251) (lf 35737953558569) (lf 1053968771944571042) (lf 105563317338136)) (node (lf 17044242358287) (lf 614467) (lf 1657386792527724592) (lf 12215238710))) (node (node (node (lf 10134610055) (lf 16912449637) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 53331750412305) (lf 3514795)) (node (lf 44533509398543) (lf 132503030849705) (lf 66526963769417) (lf 3359079)) (node (lf 7896026205551422750854) (lf 136901614280857) (lf 128108608643239) (lf 117658213859356)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 7718199347) (lf 113261912113206))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416589993) (lf 123709085556881) (lf 3162407)) (node (lf 5570224147) (lf 12148170899) (lf 1728715) (lf 3375481)) (node (lf 17044376608779) (lf 35738221977629) (lf 132506789159081) (lf 123155906297886)) (node (lf 53330676293649) (lf 14564270279) (lf 139104664576213) (lf 15369502784))) (node (node (lf 112710479093899) (lf 7315267629) (lf 16309182611) (lf 3522881)) (node (lf 117108257235091) (lf 16443187381) (lf 16980385997) (lf 105562780467216)) (node (lf 1269907) (lf 139101174472861) (lf 129207784521898) (lf 13825761358)) (node (lf 123708011454621) (lf 13893197963) (lf 1761463) (lf 117661569302606)))) (node (node (node (node (lf 1335435) (lf 126458870415456) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 114912858300559) (lf 16980484285)) (node (lf 113811198713999) (lf 1450033) (lf 14430134471) (lf 3490135)) (node (lf 100615582834823) (lf 66524816023605) (lf 860261) (lf 15369175064)) (node (lf 88521357615255) (lf 1679561) (lf 132507057660081) (lf 14362722390))) (node (node (node (lf 13355901063) (lf 133056342933606) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 62128917192777) (lf 3244315)) (node (lf 114908697059465) (lf 106114751766673) (lf 123709622509769) (lf 3539303)) (node (lf 101715094462613) (lf 136901614182553) (lf 15504007335) (lf 131951865233436)) (node (lf 35736342749201) (lf 118210990497927) (lf 16309313747) (lf 15369420854))) (node (node (lf 11476770955) (lf 15637881001) (lf 132505178546321) (lf 3277107)) (node (lf 10134659219) (lf 16308920467) (lf 14094516378) (lf 3539321)) (node (lf 10671595675) (lf 12953559213) (lf 1925227) (lf 128653464518686)) (node (lf 123705863954589) (lf 15638077641) (lf 9150688575524852891828) (lf 133053792796736))) (node (node (lf 918828892453707914) (lf 15906218155) (lf 7852433491) (lf 3293509)) (node (lf 954862087519248530) (lf 1499191) (lf 1843297) (lf 123154966773776)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 139104396091627) (lf 15033720928)) (node (lf 123708011454609) (lf 1679437) (lf 1693419988130267224) (lf 128656685744206)))) (node (node (node (node (lf 1006706695) (lf 136354475212896) (lf 1006706695) (lf 1006706695)) (lf 1482925) (lf 114363102478478) (lf 3227907)) (node (lf 96217938911367) (lf 35737416572945) (lf 53332287348821) (lf 3440993)) (node (lf 118208171532435) (lf 101717107974297) (lf 1941733) (lf 138548666662936)) (node (lf 87971601793174) (lf 1876173) (lf 132506990543024) (lf 15436464230))) (node (node (node (lf 84122371432583) (lf 133056611369066) (lf 84122371432583) (lf 84122371432583)) (lf 3288670247) (lf 114912858316945) (lf 3473695)) (node (lf 6493974569610265067656) (lf 132504104607913) (lf 136903762043033) (lf 3441009)) (node (lf 6789122479188201341064) (lf 12685041819) (lf 66528037642343) (lf 10603487262)) (node (lf 35736342732825) (lf 127007486173319) (lf 1099011914909499570) (lf 133053121708086))) (node (node (lf 11476885643) (lf 11611234443) (lf 1728595) (lf 3506487)) (node (lf 10403111059) (lf 7852171315) (lf 1843357) (lf 3416479)) (node (lf 10537361547) (lf 16980091061) (lf 130307900334283) (lf 138549069316126)) (node (lf 106113677910161) (lf 8560262142083443769480) (lf 2040039) (lf 14362001475))) (node (node (lf 17043571204103) (lf 15906349229) (lf 1777877) (lf 3342663)) (node (lf 47832447000599) (lf 1396146674501730326) (lf 1585320401054597152) (lf 133050571571216)) (node (lf 12684861595) (lf 106115557105825) (lf 139104127639725) (lf 15704809578)) (node (lf 8265006124671624773776) (lf 1679563) (lf 136905641238713) (lf 138552290541646)))) (node (node (node (node (lf 4764917767) (lf 16108003440) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 53331750412365) (lf 3326211)) (node (lf 7600770206283894702214) (lf 97318524526737) (lf 53332287348761) (lf 3539297)) (node (lf 6715326495144419672198) (lf 136901614297257) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 1318945) (lf 47834058006599) (lf 7852679267) (lf 16644423800))) (node (node (node (lf 92919001391241) (lf 136355548954736) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 132506252353743) (lf 3195173)) (node (lf 7674638256168252850312) (lf 8855301943827363070096) (lf 123709622395033) (lf 3539313)) (node (lf 7969822190145161576584) (lf 12617924762) (lf 132506789404873) (lf 105563719991326)) (node (lf 53330676293661) (lf 1646665) (lf 66528306159669) (lf 113262583201856))) (node (node (lf 24740957921293) (lf 129204361715851) (lf 118211795902611) (lf 3408193)) (node (lf 14161240211) (lf 12148170901) (lf 1679517) (lf 86871082516496)) (node (lf 10671579283) (lf 106115557138589) (lf 129758144512202) (lf 12215148598)) (node (lf 106113677893785) (lf 13893214411) (lf 1990871) (lf 16107044931))) (node (node (lf 87420906365067) (lf 97318524477583) (lf 16443416725) (lf 3457359)) (node (lf 47830836371463) (lf 12282388647) (lf 123709555343520) (lf 86871619387416)) (node (lf 12684861589) (lf 106115490054304) (lf 9298240007367613317292) (lf 16643981347)) (node (lf 811043) (lf 1941709) (lf 942187) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 1504246261309063182) (lf 68727329366077)) (node (lf 113809185431687) (lf 96768768688270) (lf 1540279456911376406) (lf 3359063)) (node (lf 87421443301511) (lf 35737953558553) (lf 1089997568963535010) (lf 10201096216)) (node (lf 1288047087694594070) (lf 680003) (lf 1657386792259289136) (lf 12886327360))) (node (node (node (lf 11208351879) (lf 16913309820) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 62127843434513) (lf 3547567)) (node (lf 82209907429036952849072136) (lf 106114751783057) (lf 66526963769369) (lf 3424615)) (node (lf 1253401) (lf 106115288604825) (lf 15638257863) (lf 123155772080156)) (node (lf 18144022437905) (lf 118211393167559) (lf 16443662563) (lf 117659958689846))) (node (node (lf 1812062219) (lf 11879653513) (lf 132505178579089) (lf 3211559)) (node (lf 3422773267) (lf 16308936883) (lf 1728667) (lf 3424633)) (node (lf 1270030489893355530) (lf 35738221912093) (lf 8855486620552901755048) (lf 10604027934)) (node (lf 88521357631641) (lf 15638012103) (lf 139104664576181) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 7315365933) (lf 1089988771796639890) (lf 3547567)) (node (lf 99516339626131) (lf 12685058197) (lf 15101173917) (lf 9664225296)) (node (lf 1269899) (lf 9298023808193998979228) (lf 1941613) (lf 14362001443)) (node (lf 106113677861009) (lf 129206509461643) (lf 1117025763931635894) (lf 123159127523406)))) (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 113813078204559) (lf 139104597409980)) (node (lf 96217938911371) (lf 35737416605713) (lf 14430134423) (lf 3539287)) (node (lf 118207768879239) (lf 66524816023593) (lf 958565) (lf 128653061865496)) (node (lf 88521357615247) (lf 1745097) (lf 132506789224625) (lf 15033811040))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 127005875364007) (lf 62128917192721) (lf 3391773)) (node (lf 114909770817679) (lf 132504104607917) (lf 123709622509721) (lf 3342697)) (node (lf 119307280507029) (lf 9150449853405433594024) (lf 15503777959) (lf 133051376877596)) (node (lf 53328528793617) (lf 127007083520135) (lf 16309313715) (lf 126456051843126))) (node (node (lf 10403045515) (lf 8560118009301034123400) (lf 132506252353681) (lf 3309875)) (node (lf 10403094675) (lf 8929043885775664726162) (lf 1843413) (lf 3187075)) (node (lf 10671595675) (lf 12953559197) (lf 7315742819) (lf 131951999451166)) (node (lf 88521357598865) (lf 14027399305) (lf 9298262528114529304756) (lf 136352327729216))) (node (node (lf 918828892453732493) (lf 12685025453) (lf 7852466261) (lf 3342661)) (node (lf 1237015) (lf 31339772698647) (lf 193520556769360) (lf 15369109520)) (node (lf 10805813403) (lf 1441187618913386528) (lf 132507057873101) (lf 1876131)) (node (lf 7084274890716363292816) (lf 5436448843) (lf 1693419988130267192) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 138553498501216) (lf 1543626759) (lf 1543626759)) (lf 1876141) (lf 114363102445710) (lf 3260675)) (node (lf 113810124955783) (lf 62126769446953) (lf 66526426882133) (lf 3473761)) (node (lf 100615985488007) (lf 106115288719529) (lf 2007269) (lf 86871887822876)) (node (lf 87971601793166) (lf 1876181) (lf 132506722107568) (lf 15704899690))) (node (node (node (lf 110510650499207) (lf 136355146301546) (lf 110510650499207) (lf 110510650499207)) (lf 7046766631) (lf 123709085573321) (lf 3490079)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 123709622493337) (lf 3457393)) (node (lf 7969714099905612644488) (lf 12684976283) (lf 66527500754985) (lf 10940039198)) (node (lf 53328528777241) (lf 963883583378350214) (lf 2007157) (lf 136351656640566))) (node (node (lf 13624369291) (lf 15772000427) (lf 63227757748243) (lf 3522871)) (node (lf 12013723795) (lf 7852236853) (lf 2072789) (lf 3383707)) (node (lf 10537361547) (lf 12684992669) (lf 130307900334251) (lf 1425443)) (node (lf 123705863954577) (lf 1663051) (lf 2040023) (lf 15033172035))) (node (node (lf 43432789811215) (lf 15906218125) (lf 14564368533) (lf 3342667)) (node (lf 47830836371475) (lf 1396146124410372118) (lf 1585320401054597152) (lf 136349106503696)) (node (lf 12684894365) (lf 106115288670369) (lf 139104396091565) (lf 16107462768)) (node (lf 8265006124671490523280) (lf 15906480331) (lf 1121530463204868280) (lf 123159664394326)))) (node (node (node (node (lf 9597689991) (lf 16241279077) (lf 9597689991) (lf 9597689991)) (lf 56628540153895) (lf 62127843434573) (lf 3350935)) (node (lf 7600842263877932630150) (lf 132503030849709) (lf 66526426882121) (lf 3162467)) (node (lf 7896026205551489900690) (lf 136901614297241) (lf 1612345848116297766) (lf 105563585773596)) (node (lf 18144022470681) (lf 56630687948871) (lf 7852679251) (lf 16912859260))) (node (node (node (lf 110511187435657) (lf 138554572243056) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 123709085573265) (lf 3260709)) (node (lf 7674638256168252833928) (lf 1466419) (lf 136903761928345) (lf 3277173)) (node (lf 7969822190145161560200) (lf 12617859226) (lf 132506789404841) (lf 10603749406)) (node (lf 35736342700049) (lf 7047028807) (lf 68727597867093) (lf 117660629778496))) (node (node (lf 42333143965709) (lf 15771984011) (lf 16309199059) (lf 3440961)) (node (lf 14161436819) (lf 16443154611) (lf 2072733) (lf 10939924496)) (node (lf 10671579275) (lf 139101174472885) (lf 129758144512170) (lf 12886237248)) (node (lf 123705863938201) (lf 129206509478091) (lf 1990839) (lf 16241279043))) (node (node (lf 96216999387275) (lf 96218744414351) (lf 1761367) (lf 3490127)) (node (lf 47832447049751) (lf 828762948696850582) (lf 1859683) (lf 10939990040)) (node (lf 12684861581) (lf 106115489988768) (lf 1974385) (lf 16644333688)) (node (lf 1368227) (lf 1679501) (lf 207816020082794) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211e37082990f0d 0xe62424c4230809 0xf0c20a484b8796 0x211c2c3484d8832) (w 0x214636b86a4909f 0x196c318c6d70c61 0x196a42ac18710a7 0x214c1b748578dae)) (q (w 0x1996313866490b3 0x1b24319485b86e2 0x1894331485d8d4e 0x1b1a42fc63706e2) (w 0x218e32f88618d92 0x1b2435a48658bde 0x12cc1cc46b58d8e 0x21a6364869490cf))) (q (q (w 0x21b627a886b8d8e 0x6c427a486f8be2 0x21ce29a85ec90e3 0x1b1243ac6310d25) (w 0x1b1c2f848778dae 0x1b5c34948798c42 0x147442886c490f7 0x190243ec53510e6)) (q (w 0xe2c103866d0d22 0x2206364865e90ff 0x1942354c6230d51 0xfcc425487790ee) (w 0x1b5c3594883882e 0x10d421d8398910b 0x189e3138638886b 0x105a31cc25b0515)))) (q (q (q (w 0x3540cb48878736 0x96c39c48898332 0x223608381989117 0x213a441c8830831) (w 0x6b4376484f8a6a 0xb34008488f8362 0x75c0cc48918406 0x192e367864a9127)) (q (w 0xbc208dc11b0335 0xb942e848958612 0x1a9644286a4912f 0x1ad42c148998b02) (w 0x15a62b485350be6 0x1ad60d580f10315 0x226e135826d0c1d 0x1f4244ec1d90331))) (q (q (w 0x164244fc7c109a6 0x214c0c548a18ada 0xd3c3e848a386de 0x229e190821a914b) (w 0x13f2452c35b1149 0x42c0ca48a9887a 0x65a455c7390f1a 0x1da400848ad8136)) (q (w 0x1e1404d87a4915f 0x1d7404780109163 0xc6c09a48b38f0a 0x22de34d8698916b) (w 0x22ee27988b98cc6 0xe0245ec6b90cf9 0x112427e48bf856a 0x19fe34d867e9183))))) (q (q (q (q (w 0x13ca310c6210ca5 0x55c00848c390ea 0x22ec1b748c582a6 0x23263c18010918f) (w 0x423afc75f0021 0x10dc1cc476d8eda 0x232e27284e1086f 0xe6221bc4d1086d)) (q (w 0x229a270c4e509c2 0x12ac43348a7864e 0x1dbe3b780108957 0x219e0ae81610021) (w 0xbd2466c6d70ca1 0x218c2f8487790ee 0x2346466865a919f 0x189432a48d385ea))) (q (q (w 0x235631b82f50c4b 0x18cc46bc6c90d11 0x1a1a46dc48711b3 0x237e36288dd8dae) (w 0xbda470c6210c65 0x42312c6370c4a 0x235c33d46378eba 0x238e14d837e8ebb)) (q (w 0xc2440248e586c6 0xe62473c7bf0f4e 0x126c3db48e989b6 0x1a4a475c7a90f4e) (w 0x215c34348ed91ba 0x1f04184881490af 0xa8410d48ef8f52 0x1fec3b4878d0696)))) (q (q (q (w 0x1e0c45348f184de 0x23ce1a68351104e 0x1e0c3cf829b0435 0x26c14348f5904e) (w 0xb0430c864c91ef 0xa843cf46198c7e 0x1da410d48f591ea 0x19a41c547698ff6)) (q (w 0x804101833a8cd3 0x145428b860e91f3 0x23e647c88a711f7 0x1e0e41387830435) (w 0x23f6190832711f2 0x187e103861f0c85 0x652321c08f032d 0x24060ad88ff8202))) (q (q (w 0x9a419d49038ebe 0xcf2482c34d06f6 0x22e41b7490786a2 0x242e0b1819a9213) (w 0x24363c782590ed9 0xa0a487c0910ebd 0x23c0cd491184b6 0x1ef248ac15f1227)) (q (w 0x96c2b0490f921e 0x246604d819a922f 0x65248dc2a906f5 0x1b5c33c491d82ba) (w 0x1024490c693123f 0x249645e86349247 0xabc1bf49278812 0x11ec0be80ec9253)))))) (q (q (q (q (q (w 0x249c0c5417d85ce 0xe62493c7390f16 0x62a495c41107ea 0x1ce43c6892d91b6) (w 0x24ae218892a925f 0x3b2498c0cd02f9 0x1e7a499c0cf02e2 0x4249ac71b0692)) (q (w 0x1d9400849378eb2 0x24e616e80ec8ecb 0x24c49dc259050d 0x164c1e68548927b) (w 0xb0c19d493f8b2a 0xf442cb49418696 0x188c35b49438796 0x1e3424d879c928b))) (q (q (w 0x9ac13a8560928f 0xed61da84169293 0x252e10782150661 0x25361eb84550999) (w 0x13602680510169 0x6524a7c5931021 0xfd41f54951838e 0x255604d8953899a)) (q (w 0x103c4abc4ab0921 0x118c08284cd07ba 0x256615f833a881f 0x17ca4adc24d07a9) (w 0x454008495d8d8a 0x106c20b495f8232 0x258e28a857a92c3 0x25962f085dd1059)))) (q (q (q (w 0x25943fe85db1005 0xb64170833c92cb 0x25a6122876892cf 0xcf24b5c4a70be1) (w 0x11dc076496d8686 0x174c2eb880288ef 0x25c62ee880492df 0x200a4b9c96f1082)) (q (w 0x1ed24bac7a70bbe 0x25d64ba85e50bba 0x184630986110005 0x165a309c3c30775) (w 0xb420b49778552 0x1064309841492f3 0x25ee23884ea8c27 0xa2a4bec34306d9))) (q (q (w 0x1c4a4bfc1ff0402 0x1e1a4c0c3070612 0x26163c289838612 0xe624c3c3dd0831) (w 0x10442be89898872 0x1334246845b07fa 0x12361f1855c88b7 0x21b44b5c30b12d5)) (q (w 0x1444283486d894e 0x15c2b2498b840a 0x159c2af498d80aa 0x26461f18418931f) (w 0x15942ae826d08b5 0x17842ee898b07c6 0x144029856488b7 0x265618483709327))))) (q (q (q (q (w 0x13de27b886b0be5 0x157a4cbc5350be5 0x221433c49998ada 0x188e3118660910b) (w 0xa1a4cdc02f0511 0x188c35b499d84b6 0x1ade184873c8c47 0x267e2ec85d70f4d)) (q (w 0x26862ea85d30a0d 0x268e2ef85e30a0d 0x13324d2c4d711d1 0x26a60b289a788c6) (w 0xbca4d5c0d90329 0x12424d6c36d11a2 0xa1a4d7c4ab020a 0xa1a4d8c26b04de))) (q (q (w 0xac11949b3847a 0x26d6143828b047a 0x1d624dbc0550515 0x1e6a4dcc01112fe) (w 0x74438449bb850e 0x26f617688e70616 0xdea239c47308cd 0x10e420b49bf862e)) (q (w 0x270e21d81f69383 0xa224e2c58d0af1 0x22041b649c78546 0x14cc28e46538ca6) (w 0x27260ec81949103 0x24da4e5c4cf086d 0x22324e6c0970136 0x25f419e488d812e)))) (q (q (q (w 0x273e18587ce92fb 0x274604b802b0335 0x1a9a4e9c4610999 0xec420c46a78d92) (w 0x275626883988763 0xc2c29a88770bdd 0x275e23a839890ef 0x243e3de8097121d)) (q (w 0xaf24ecc15d0335 0x9242a449db842a 0xe624eec5910b2a 0xe62254c4a9095a) (w 0x2543c344ad878a 0x2786238839893bf 0x17c24f1c4cf13a9 0x16dc2f749e58942))) (q (q (w 0x27a612e828a93cf 0x24da4f5c3e90999 0x26c20c49ed82ba 0x1bfe37f801093df) (w 0x27c61c082e106fd 0x174630582e90ba1 0x18e03183610301 0xcc2104c2090021)) (q (w 0xcc61bf837d048a 0x65a4f9c4490731 0xfe427e49f580fa 0x130e1c683930986) (w 0x65a4fbc2cb0681 0x14120ebc07d03ae 0x1041cc45058a22 0x242427849f98426))))))) (q (q (q (q (q (q (w 0x27f621784f493f7 0x1e5a4ffc69b0d75 0x24024f5c5fd13d6 0xf8c2084a0183a6) (w 0x281624e84f09407 0x81a468c8d106e1 0xb542d086198c32 0x61c46c8484940f)) (q (w 0x282e43a84f09413 0x141a506c0f3030d 0x62a283c5dd0bc2 0xdb2507c2f311c2) (w 0x233c1b64a118692 0x15ee1fe857a919f 0xd02509c1630679 0x28560b184cd0ab6))) (q (q (w 0x13ba50bc2b50b25 0x108c2038a199242 0x121c47684f49437 0x287e0ee837c943b) (w 0x288625e84b70731 0x17cc14685330b2d 0x27ca511c31106e2 0x9cc2bd44438886)) (q (w 0xcea2bdc5970b22 0x13d24f9c2df05d2 0x289e0c48a2590ea 0x13da514c077084a) (w 0x1bea27bc535094e 0xa2a515c6d90342 0x13c20a49b39366 0xc042f84a2d80ae)))) (q (q (q (w 0x15ce2b9855c945f 0x1a62518c1cf0331 0x53c0cb49ff93fe 0x28d61f485649467) (w 0x28de03e81cf0325 0x28e627a89210809 0xbca51dc2bf05e5 0x28f60c388e191c2)) (q (w 0x1a26344886909e1 0x21a624288d90315 0x1602512ca25030d 0x236c0c34a3f8846) (w 0x97c4fb48db81fe 0x290e15983809483 0x1c6a522c4250dc1 0xd941be4a47834a))) (q (q (w 0x147411b82209493 0x1a3434d86ab0a42 0x192434284590906 0x186c30e86910cb2) (w 0x1e2407e80f70006 0x19bc1c542378eae 0x56452381868cdf 0x291c2784a4b8282)) (q (w 0x4443804a4789b2 0x13c443d86508223 0x226428e465185e6 0x3d40e18a1c90f7) (w 0x14d4211887a9133 0x1a3634d868c949b 0xe02527c1e909f9 0x21d40c348a7914e))))) (q (q (q (q (w 0x1e144a380ff148e 0x17743c685df0ba6 0x133c38d878f034a 0x219c0a088c50e72) (w 0x2842433c759099a 0x261438d869d0cca 0x7440e384f10f0e 0x195a462c195033a)) (q (w 0x22442da46578cce 0x135c3cf4a5188f2 0x15541f48a5094a7 0xa4208455590ce) (w 0x27fc2774867882a 0x41c4624a518b02 0x165c1268380918b 0x7ac1be4a55856a))) (q (q (w 0x16bc19c856494af 0x1ce407f8a2494b3 0x292a512c1bb142a 0x1ce407f8a4710ea) (w 0x251c52c85b5142a 0x1e1426684cf0f1e 0x174c2ee878d0bbe 0x22142c0487588f2)) (q (w 0x1e3a52cc4231092 0x14d452c8a5b899e 0x174c3ce85670f32 0x17743c6878b073e) (w 0x1b5c3498a4694bb 0x1a1e07f84870d0e 0x3d40db8689090d 0x1364462871b0e02)))) (q (q (q (w 0x1e14343873902c6 0x1a1e3ce878d128e 0x29742b6879f14b6 0xf5c1f1878b073e) (w 0x17742e9878d10ea 0x176c3ca85550bbe 0x1b8404587388aab 0x104443383ba8d13)) (q (w 0x23161fe839890eb 0x61a2aac7930aaa 0x7a43804a5b81fe 0x297e1bf878694bb) (w 0x1472530c45f0731 0xae44534a638a6a 0x6ac3c386e10e02 0x1d640ce81b1035e))) (q (q (w 0x235c24248a78f26 0xf5c2b24a658d2a 0xc2c0f5870094cf 0x2982534c785130a) (w 0x15562aa879307fa 0x1ce2535c9350f0d 0x23b42774a6d80ee 0x19b41c548ed890e)) (q (w 0x29be18887008cdb 0x29c618881b506d9 0x16dc277886b0bd9 0x26141b64a738c1e) (w 0x29de0d284f094eb 0x1a260d881c50d11 0x6640a480830021 0x1c6c370814b12be)))))) (q (q (q (q (q (w 0x6f40e288ab0e72 0x11fc3ac819d0362 0x29e649084f292bf 0x18d40c44a7b880e) (w 0x102433ec67d0d72 0x248c27a46b980ee 0x1e1c15c86e09247 0x133253ec1b1035e)) (q (w 0x28644244a7f82ce 0x3cc0d58a1c9433 0x2a0e07f82f29503 0x21f253aca750f0d) (w 0x14d4211887b0c06 0x1e6243dc7950f32 0x44243ec79514c6 0x4463c389850622))) (q (q (w 0x2a162f9886306d9 0x19e451c80490811 0x3fc36b81a5046e 0x136447686930e36) (w 0x8de1cf8469148e 0x157233cc0ff0f09 0x83c49f46d787ae 0x23b63c988a714fa)) (q (w 0x2612523c47509f9 0xccc2da4a8786a2 0xcf2544c60f0abe 0x164a545c14d069e) (w 0xdc42f9828d0a66 0x2a363c38985038a 0x1e2c1cf84231431 0x286626683d707c6)))) (q (q (q (w 0x251c3ce887b14a5 0x17743c6839f0ba6 0x1a1c0084a538f2a 0x2a244c680db0f3e) (w 0xe7c52984ff0b6a 0x251c3cc8a190eb2 0x1e542ee878d0ba6 0x180c4394a538bbe)) (q (w 0x13bc34c869b0d96 0x21d43cf841b14a2 0x294c3c583e309ae 0x1e542aa87990a6a) (w 0x133c3c789470f3a 0x1ce234cc5dd0ba6 0x13fc2d78237142a 0x1e342e989470b36))) (q (q (w 0x35c0ca42378bba 0x23b4008873901b6 0xf5c51c8687033a 0x157c2ae85b500b2) (w 0x251c2ef8759046e 0x17743c6839f0ba6 0x50451242378f2a 0x1334370871b0b5e)) (q (w 0xf8c22084d90aba 0x135c3cf82370f16 0x251c34c89dd0836 0x15543c984cf0f1e) (w 0x1e342ef87850ba6 0x1e4c4ea82378bba 0x1e2c1cf887a8d0f 0x1e7c27f83f910ea))))) (q (q (q (q (w 0x1e4c1f089a50aba 0x277234cc78d0f2a 0x1e3c4a3869907f2 0x1e4c11b83990d0e) (w 0x174c3ce85dd0aaa 0x1e4c23c89d4846f 0xe7c4244687846e 0x1a641f1878a8d33)) (q (w 0x21cc36386c90cf6 0xe6234dc3d70b6e 0x1e644ee83f308f2 0x1a1c3c789470d36) (w 0x1e4c11b85a70aba 0x1e743c687950aaa 0x8de2ed85dd0ba6 0x6221f9c311119d))) (q (q (w 0x34449c468780ee 0x141610285048d37 0x173a2e6c5170b99 0x81428445cf8a2e) (w 0xb3e10182ce8a13 0x8ca130c20104c1 0x145c44b423383fe 0x15e628a85788d8f)) (q (w 0x152a2a3c5130a8d 0x14542be454b8a26 0x152628985488afb 0x2682364c0911399) (w 0x8144d14759840a 0x174623c85d090f7 0x1702283c2050a0d 0xe141ed45c18a1e)))) (q (q (q (w 0x14ee286853a87b7 0x882160c1fb0581 0xe1c22c422183f2 0x7e60fc822288b3) (w 0x1402111c3830749 0x14544e241fd83fa 0x140604789e8874b 0x201244bc8f311f9)) (q (w 0x25fc4da48fd937a 0x143e2878a069273 0x2262495c38d1255 0x186c0014899893a) (w 0x187630e80028c37 0xa30ac6150005 0x18ec10340038c2e 0x18ee31e82068c2f))) (q (q (w 0x81a31ec63f040d 0x19ac1c542078c82 0x17fe36985fe8717 0x18a2317c6d50c5d) (w 0x199c31546298cce 0x18fe367869e8c57 0x18ea320c6cf0c89 0x1b0c350463b8da2)) (q (w 0x185636186148c8b 0x18f2001c6b10005 0x1ac41c5463d8d62 0x199e34886728717) (w 0x19b230dc6910c35 0x196430e466b8d22 0x7fe0ff80108c3b 0x42106c20d0021)))))))) (q (q (q (q (q (q (q (w 0x8040084205840a 0x80e10180108403 0x42105c20b0021 0x1cdc00846598ec2) (w 0x19ce3b880108cdb 0x42348c77b0021 0x1c64008469f8eee 0x1ac63bf80108d43)) (q (w 0x42361c7750021 0x2410d40118dbe 0x36006821a8013 0x7f2007c00f0435) (w 0x14220fec50b0712 0x145c2e8421b8a22 0xe961fd83a48a13 0x143a285c35111f1))) (q (q (w 0x6bc514450f83f6 0x1b3e1ca892a8ba3 0x1b4611b879314c1 0x19ae24f84970cd5) (w 0x80a369c3e10ab9 0xdc236ac00d0012 0x15413046df8622 0x1cde13582608e33)) (q (w 0x16123b0c341067a 0x24ba3b8c36f0c46 0x186c327477580ee 0x17c446f84848c9f) (w 0xf761ee88748eef 0x1dee3c984cf0731 0x1c4243875d0815 0x13443bd475d81de)))) (q (q (q (w 0x237e33e840a8eff 0xdba47cc1890e71 0xdfa495c847126a 0x25142c2492f86c2) (w 0x2686028826092ff 0x14cc1b888630be5 0x218e2ca8591051a 0x340078009126d)) (q (w 0xc9c19082af1347 0x26d63c9837d06fe 0x1dc213867d080d 0x26f60798a088cfb) (w 0x1dda4e2c1a10d71 0xca44d1477781ea 0xdf24e6c7930646 0x159c2ae49dd912e))) (q (q (w 0x281e136857c93d3 0x1212512c55d0aca 0x9c0ff4a2981ea 0x1dde185877694a7) (w 0xdce332834306e5 0x128407981a710d1 0x1e142f1879490d3 0x2a26041819894c3)) (q (w 0x21e2547c5fd0f2d 0x28344de86330b3e 0x26f62fc879a90f3 0x1e7a492c9250d0d) (w 0x43c49b4a0d8bf2 0x3bc0cc4a91935e 0xa342c34a9380e2 0x17cc18085eb0702))))) (q (q (q (q (w 0x1b142f686b30d8a 0x2a5e0778194952b 0x2a4e2048a93090d 0xdfa4f6c16113d9) (w 0x289254cc2af069a 0x15c42c94a2587c6 0x211c36f87009537 0x6740f281df0f0e)) (q (w 0xc641be41e583c6 0x6ac3c3870106ca 0x1e4c4d143198362 0x1b7a4d1ca170dbf) (w 0x2a761af8381064e 0xa343c3837f06c6 0x14d4279858712be 0x8e42f74a9f8846))) (q (q (w 0x1c02550c5390b0e 0x744535495f92be 0xae41bf4a6b838e 0x1e1c370871b06ca) (w 0x6740e181c1036e 0x257e0e1895e9547 0x6740d283190e35 0xc9c19086de8633)) (q (w 0xf1c1e18590954b 0x16541e68592954f 0x2aae175813a9553 0x1872556c2b90b2d) (w 0x10242028049002e 0x121c0628458802f 0x2a744da4aaf8906 0x6ec3c386e10572)))) (q (q (q (w 0x2a8c380819d037a 0x116400b8684953b 0x3162418487018a 0x1a0c11b83bd0715) (w 0x1e442418aaf08aa 0x1b7a1c5c79b0f12 0x1b4a558c35f0566 0xd7400646d38ade)) (q (w 0x101402483da9567 0xd7c4d140498812 0xd0c13789fb0f0e 0x187c35743db851a) (w 0x228429e89a48d5f 0x22e645c84f09347 0x2a442484ab586da 0x1e4c4d28aa71523))) (q (q (w 0x15741f083e9098a 0x2ade2b685e11316 0x21ca4f5c16713d5 0x237443084830b3e) (w 0x173255cc6930d2a 0x268c3cc4abb85be 0x268e3c9841b0846 0x5040b18a5b0e71)) (q (w 0x1b7c16f833d157b 0xf6c50b82af0c1e 0x113437081bb151a 0x2284332862710c2) (w 0x2aa438d869d0d2a 0x269426f84ef0a7a 0x2a363c287930ada 0x66c0838101126d)))))) (q (q (q (q (q (w 0x13341eb8a1b00e2 0x19240fc4a1b82c6 0xe8430d8aa105ee 0x5140a1859f0b4a) (w 0x69452d8485090e 0xe863ab878901fe 0x27a30dc9eb1435 0x364480819b039e)) (q (w 0x186c23380070016 0x27e3cd81630806 0x3d44b5859f0909 0xe8439c809f0e02) (w 0x195c46e894510c2 0x1a4c34b86950c4e 0x137c277871b0d3a 0x268c546879909ae))) (q (q (w 0x1e7428c85e30f0a 0x17e43cf89470f1a 0x27e3cd85fd0f2e 0xd541d0c4c90679) (w 0x157436f82c30c37 0x15b42ca82b70562 0x108c21287990dc2 0x1b5a324c98b0836)) (q (w 0x1b5e3cc84050ada 0x13bc3498ab9123e 0x262c2f3839f0c92 0x1e7c3cb809f0f2a) (w 0x1e743cd85f90bfa 0x98204fc9470f1a 0x61a324c34106b2 0xd4419f49a38c4e)))) (q (q (q (w 0x6945058a5a9437 0x282e0a081630e72 0x27a532ca6509e1 0x11b44394aa18bb6) (w 0x237443080c50906 0x13bc3498695123e 0xcf2062c39f0846 0x1d740ca4ab982b2)) (q (w 0x291451c475d832e 0x29163ae819d0392 0x13c44768571114d 0x3fc24388d70d2a) (w 0x1e141cf8a450e72 0x1e5406287990bbe 0x1e344a3859b1542 0xf5c3c487570f3a))) (q (q (w 0xe3c2758159099a 0x17ec3cb8237071a 0x29163cf84ed013e 0x106c42888811141) (w 0x22062788a390d26 0x6740d2875d0e71 0x17fc32281fd1102 0x3143cc839f0a9a)) (q (w 0x1d7630087890eae 0x2a742a283db0b25 0xb1c30683590dbe 0xfac02c8341067e) (w 0x282c26683d70eba 0x269426d84df0e36 0x1e4c2ef8785148a 0x1e5406287990806))))) (q (q (q (q (w 0x251c04f859b1542 0x1e243ab879d0f1a 0x1c6c53b873887b7 0x2f23aec15902c6) (w 0xdb41b5819d051a 0x1e1c4c285f10c0a 0x2374362868f0cca 0x22064f485808c0b)) (q (w 0x1ce41a780830c09 0x229c49b84eb006e 0x252412f83fd0aaa 0x16b419e83410aba) (w 0x1e5c2ef84ed0b62 0x106c278879f0bf6 0xde46b869509de 0x6f41ac82b114bd))) (q (q (w 0xdc26f871b153a 0x1e640ce84250dc2 0x131c06284f109de 0x120c46b8695098a) (w 0xf6c22a845f08ca 0x166c5508795073e 0x1e743ab8789013e 0xb3a01bc9470f1a)) (q (w 0xd0419f809f85b6 0xf6e4618186818b 0x1e1c0888a9d10c5 0xf4415c82b10922) (w 0x106c21288a10dc2 0x4462b68aa71552 0x117e1e583d11141 0x21b418585a105e5)))) (q (q (q (w 0x17943c2849101de 0x262c2af8257153a 0x13bc34e86570bc2 0x117c2b68aa70222) (w 0x17e43cf85fd0f2e 0x17844c541118f36 0x1e7408884c50aba 0x1c042b684df0e36)) (q (w 0x1e4c4d2845f156e 0x17f43cb85f90f3e 0x1c0425380370f36 0xdc3ce845f156e) (w 0x1e7c4d285fd0f2e 0x4463c9879b0bf2 0x19041a889830441 0x8e41d1861714e6))) (q (q (w 0x21f428f82650ace 0x16f42c385810be6 0x1e5443985350b3a 0x1e7c3ab87910bc2) (w 0x21843cc84230bf2 0x1a5c34a8851128a 0x108c110c4ef0d26 0x1e4c54842398f32)) (q (w 0x13cc0ce8a9e84cb 0x22f448f86970d66 0x59426683d71092 0x9941cd83ad126e) (w 0x129c38085e10f2a 0x1e7c4f582390926 0x8e63cc84230bf2 0x1e6421182210f35))))))) (q (q (q (q (q (q (w 0x6740d288aa8443 0x262c29a888084cb 0x1a5c4a285e10f2a 0x1c0423f826509e6) (w 0x13142638221094e 0x4443cc84230472 0x269426d84df0e36 0x17e42fe879f0f2e)) (q (w 0x1e7401b87930f36 0x1e1418582f28223 0x442110c2bf0596 0x120a01bc0370bba) (w 0x24ac3c3411188aa 0x1c6c49a8a708473 0x1e541cf848684cb 0x177c3c285db01ea))) (q (q (w 0x1e1c0dc82388747 0x297211cc6e10e36 0x7943c3823904ca 0x131c2ab85b483cb) (w 0x1b7c1a5833d0676 0x17c43c385b7056a 0x195c36282650442 0x121c34788dd0cca)) (q (w 0x164418580f50ae2 0x12f41e889430e02 0x112427e84d50926 0x8862ef87850efe) (w 0x187424b868508b1 0x50c243848900f6 0x296c07f818b028a 0x1c0425083a2892f)))) (q (q (q (w 0x237424b873903a6 0x1c6c508865b0c62 0x1e143ab878909aa 0x177c3ce8a69033a) (w 0x125e01b878f0f36 0x1b8407f84a10ee9 0x7ac0f687390e02 0x67424b878703b2)) (q (w 0x176c3ca839f0442 0x1e343ce85df0f0a 0x17e43cd85fb0f2e 0x88601b878f0f3e) (w 0x1c04366866504c9 0x99624984bd0be6 0x112c11c8623109d 0x29bc13242398836))) (q (q (w 0x14d411c84fd097a 0x1e7426a85db0f2a 0x1e6c3c387990efe 0xdc3c7879f0bf2) (w 0x24c409f42398442 0x1ce2132c37d027a 0x125e0a08163138a 0x16861a68257067d)) (q (w 0x29b2302caa504c9 0x247c46e84091526 0x181438084a1152a 0xf3c37084970b42) (w 0x1e7427e841b0896 0xdc3c784d50e36 0x2374185895c892f 0x1c042ef83a30f0a))))) (q (q (q (q (w 0x14d424b8493097a 0x8e42ed8795073e 0x17ec3cb878d0f3a 0x1e7c2fc879b0efe) (w 0x8843cc80370f1e 0x107c2b585808473 0xe2c2df88728747 0x7f435183a30cd6)) (q (w 0x1e541cf853510fa 0x214443089450bb6 0x196c32f866111ba 0x1e743c4879103ca) (w 0x1e6c2fd87970f1a 0xdc3c7879f0bf2 0x79611c82210f32 0x249c1cf85db0f29))) (q (q (w 0x1b840798077084e 0x7ac0f687390e02 0x8e40ce81e503b2 0x17e43cd82210f32) (w 0xdc3c784030f1a 0x26f43cf41e58f3e 0x3b20f2c1e50bba 0x33609e813f019a)) (q (w 0xdc3c784d303c9 0x137426c8398806f 0x15941fe8a0683cb 0x292438d42218aba) (w 0x1e642a088a08473 0x1c021d1c41b0846 0x454080878d093a 0x65c012807d126e)))) (q (q (q (w 0x44450c4497832a 0x404233456b873e 0x1c426687010336 0x15ac20483d7093a) (w 0x247c3c6839f0d32 0xe7c36b456b91ba 0x247c2eb878d0ad6 0x17544c5879502c6)) (q (w 0x1e4c4d283a309ae 0x17f43cb85f90f3e 0x125c370456b8f36 0x13cc277819d0376) (w 0xe8c38d856b0d26 0x1e5c0b189a509be 0x1ce42fc85fd0f3e 0x1e3c3cd80370f26))) (q (q (w 0x115c07b8488892f 0x15ae2b7855c88af 0x12e625f84b90731 0x212a2d0c32b0701) (w 0x1b7a302c47507f2 0xf842b94623848a 0x19062ea80368ae7 0x1e1c38088990f09)) (q (w 0xc764e6832d063a 0xcec19f80db059d 0x15042c087988cd7 0x259c36f46998a66) (w 0x3fc2fb831d1496 0x15743c286090aea 0x1241f886990bb2 0x1e403d861d0cee)))))) (q (q (q (q (q (w 0x1014204845707ae 0x1e543ab8789073e 0x247c34e86270c82 0x1a5c4a2869311ba) (w 0x137c38d81a509e6 0x1e5c3c989a50746 0x175c3c64049806e 0x1e3c320898b0092)) (q (w 0x17e43cf85fd092e 0x1e52024c0370f36 0x1e34540839f0baa 0xe8c25f84b10e02) (w 0x1e5c0248493134a 0x125c2fc85fd0f3e 0x1e6c01b87930f1e 0x17e4269879e8093))) (q (q (w 0x27a2024c0490f36 0xba42e7407987ae 0xe3c1c9877a80f7 0xe8e2ed8504863b) (w 0x29421f8c0f1030d 0xfe41cc44578ace 0x125e2fd879687f3 0x1ce2258c163067d)) (q (w 0x6f40d8871b1466 0x15c43114641833a 0x183a311c5910b2e 0xd341bd46778aee) (w 0xdc2e980488d33 0x22c0e48196806f 0x53c04581968093 0x70439c871b0dc2)))) (q (q (q (w 0x1a8e0ce81ab036e 0x1b5e20883c510e9 0x1b5a25fc4bf1349 0x17f43cb83e30c0a) (w 0x1e2c3c985d50bae 0x23e236bc79b006e 0x1154266814113da 0x219c1cd80710906)) (q (w 0x24da3bac411082a 0x183a3bdc0870102 0x1274514484b8aea 0x218e1f18220909f) (w 0x17da320c6890c81 0x13ac1a986230b9e 0x37c19e860d144a 0x14449b8165099a))) (q (q (w 0x219c1c6838f078e 0x157443a8411082a 0x16122e7c3e30aca 0x21d6279886d93fe) (w 0xdf41bd819d051a 0x21d243ec9cd06a2 0x10ec3708847038a 0x218c43e8787134a)) (q (w 0x159413685670f32 0x1e2c1f1855d0836 0x211e3c98759006e 0x19941b681e51269) (w 0x1e1c0e284f30d3a 0x11e42fb8301139a 0x15b42c486e10732 0xfec42384410872))))) (q (q (q (q (w 0x159413685cf0836 0xdc3c583e30aba 0x1e4c3ac85d70baa 0x1e6c547878f0dae) (w 0x120c00e82228b13 0x14420a45cf890a 0x211e1f385650daf 0x15aa431c7931349)) (q (w 0x26a449b456b87be 0x211e1f1884710ce 0x13c2072c0e501c1 0xd7c36f487590d6) (w 0xdf41568ab090fb 0x106c22b48818702 0x14d41f188470aba 0x1e5401b878b0f32))) (q (q (w 0x21f61b1887c9157 0x17e43cf856d0919 0x1e3c01b878b1156 0x141c2c4879d0f36) (w 0x2202246c5e10f26 0x212c36f488183ce 0x22ae193832110fa 0xa5c30f48f99102)) (q (w 0xd444ee49278522 0x13cc0ce895f0f0e 0x15d42c086bb116e 0x211c2ae841b0ace) (w 0x14d42fc879f07c6 0x141c01b878b0f32 0x1c042f087950f26 0x2adc3cf46bb894e)))) (q (q (q (w 0x129c38086bb0bf2 0x1e6c3c7848d0926 0x147a246c5890f3a 0xcea10fc537043e) (w 0x1234547453786a2 0x6ec11c448d8f36 0x168c1794239833a 0x195c07a830b109e)) (q (w 0x168e34988dd0d3a 0x1ce435dc0ff0315 0x1064132807103a2 0x1dd443183a9079e) (w 0x1b8411c83a987c6 0x1e3c180898511f2 0x8e62f187850f3a 0xdc43c388ab0751))) (q (q (w 0x1c6a423c0370f16 0x1b840dd884f89be 0x22044c248ab91f2 0x295443e48f98602) (w 0x21cc530492b936a 0x183419e493192d6 0x1e542ae8a1901be 0x178c43d81630d92)) (q (w 0x168c43487850e72 0x1e7c3c989310b3e 0x17f43cb83e30bf2 0x1a5443080370f16) (w 0xea44c245a380e2 0xc043ca85e30f0a 0x21843cc85f110e6 0xf8c3ba86050d2a))))))))) (q (q (q (q (q (q (q (q (w 0x189c34988dd0f3a 0x1e4c01b878b0d3a 0x14e4149863a8753 0x1e142f988470ce2) (w 0x14642f182390446 0x19943cc87570f22 0x1e4c302869510c2 0x218c21d86e1077a)) (q (w 0x1a4c46e83e30eea 0xdc3c5869d0c4e 0x1e6c1d485bd0b6e 0x115c2ae42398f3a) (w 0x8e43ca898b0a6a 0x167c2418485003a 0x10642d187010752 0x218c21d83c30dc2))) (q (q (w 0x1e343ce87750836 0x1e3c2c4848d128e 0x1e5c1f185f90f3e 0xdc3c5879b0bfa) (w 0x237434e86270f32 0x28bc1be401d8d26 0x1e1c45583510b6e 0x67435187010c82)) (q (w 0x1e2c34a8861003a 0x12344a3879d006e 0x17e43cf878f0b12 0x763cd85fd0f2e) (w 0x135c44082e50b99 0x1c043c386e11156 0x13bc3518641085e 0x1e2c3cc801d09e2)))) (q (q (q (w 0x16242468947006e 0x1e5c2fc879f0f1e 0x228200ec79b0bfa 0x21ec2918a8d0836) (w 0x742b6855d1316 0x17f43cf879707c6 0x12343c689470bf2 0x1e4c3cd85890f3a)) (q (w 0x763c780370f16 0xe2a11cc3f513ad 0x106c21484110736 0x21cc30185bf14a2) (w 0x1a4c34a88dd10c2 0x1dea149c3e30a6a 0x133420a86e108ca 0x13bc3ae841b085e))) (q (q (w 0xdc3c583e30526 0xa4e3ca87990b36 0x22c39c81a5109d 0x1ce418c86788717) (w 0xc660ce80ef0332 0xea623281650999 0x70436481010e01 0x10ce219898888af)) (q (w 0x275a246c9fb0f0d 0x9142cb445f88be 0x106402b81968a47 0x16260a4871a8a73) (w 0xd022d1c53f142d 0xa4c3cb4641859a 0x15ac36842938bf6 0x1e2c24b82370b5a))))) (q (q (q (q (w 0x1e743cf8293006e 0x17743c685d3128e 0x10e4501456b8bb6 0xdc3c5856b0ce3) (w 0x1e343ce879f0526 0x174c2ee89470bb6 0x188a33cc78f003a 0x188e09e813705c6)) (q (w 0x188c0e88a6b0919 0x3d414687390e02 0x121c2cb80ef01fe 0xe6c1e383c9078a) (w 0x13c434988dd0cf2 0x1e2c2b584390f0a 0x1e743cf8293006e 0x17743c685d3128e))) (q (q (w 0x1e3c00e85df0bb6 0x1b8422b8194891b 0x2aa447682b90e72 0x115e3448787033a) (w 0x1b8436481bb0b11 0x23b422b82b90e72 0x115e34487871552 0x1c0438d835d1369)) (q (w 0x22c37081c10376 0x15c445386df0e72 0x1a243c38a5508ae 0x1ce222bc19d0872) (w 0x165c49b8a7d1112 0x10541e383ab07ce 0x12340ce8457082e 0xdc3c5856b0872)))) (q (q (q (w 0x251c3ce879f0526 0x176c2ee878d0ba6 0x1e7c24b878f003a 0x15741fa89e08527) (w 0x1e4c11b85550b5a 0xc2c47c8700846f 0xe6c24343e78f0a 0x13c41c584170632)) (q (w 0x1b1436588dd116e 0x10bc37083e70be6 0x177c01b878b0836 0x14d42ee89470f1a) (w 0x1e742ed87950f32 0x2a1c2f943198ba6 0x159c34a8a7310c2 0x14d418c8a5109de))) (q (q (w 0x176c3ca85df0f32 0x174c3ce85dd128e 0x8dc55386708633 0x226c13042378ada) (w 0xe2e19e833f0b52 0xf9e1a1835114e9 0xf941f38abd0715 0x23744d284390eea)) (q (w 0x1a7434986650c4e 0x177c3c2879309e2 0x1e742ee89470f1a 0x1e2c18c82370ba6) (w 0xd944da4237806e 0x7140dd87870e36 0xf9e5518701033a 0x24ac3c381bd109d)))))) (q (q (q (q (q (w 0x1c041f386e10882 0xc6411b819d1546 0xdc3c5801d0526 0x27fc27a401d8f1e) (w 0x126c27a42378b02 0xc661cd89608527 0x125a055c0ab0089 0xe4c2bc43e787c6)) (q (w 0x12364ff858688af 0x105a24bc42f13fa 0x44c0ca45558756 0x16261ae81808ad7) (w 0x10dc1e283e70821 0x1e4c01b878b063a 0xf9e00e877f0f3e 0x18cc22a88d70911))) (q (q (w 0x1e3407f86bb099a 0xe9c0388739145a 0x1e1436489370736 0xea44338411082a) (w 0x17ec3cb83e30bbe 0x10dc1f384fd033a 0x1e4c01b878b063a 0x28343cd877f0f3e)) (q (w 0x7600e84d3003a 0x283a01bc87d06f9 0x9cc307431d81e2 0x10bc43689fc87cf) (w 0x19c60fe851c8c47 0x19e62fd83e30f61 0x18da344c259067d 0xc443db46a38292)))) (q (q (q (w 0x1b8612d83408da3 0x1e12351c14b0d45 0x97c1a0471b84b2 0x129c1888ab48e73) (w 0x139c27183988eaf 0x1dd60b184cc8ebb 0xcfc3bdc2db0681 0x3c00686368eff)) (q (w 0x109437147878f5a 0x1e460ac833e8f1f 0x1e1a3c9c2a90505 0x90c14147958012) (w 0x1e7e04687848f2f 0xa1a423c0850511 0x96c19f484f8556 0x21a62c7828890c7))) (q (q (w 0x21b60ae81010335 0x1062294c52910d1 0x8cc14548698126 0x220612e887d9366) (w 0x2752444c02f0515 0x3cc49648a788ea 0x5340e681969157 0x23b604d8416839b)) (q (w 0x23e60cb80890dc5 0x24ae28285b50bcd 0x18da496c2c70675 0x24d60af893182b6) (w 0x24de2b383d7122d 0x5ce1bf81730169 0x1a8a3cac7ad0f29 0x1cec3818049111a))))) (q (q (q (q (w 0x6f40d881c30e3a 0x1a8c0244947833a 0x252619383808d47 0xd743c3495d8566) (w 0xab43c3495f86c2 0x257c1be837f0642 0x6ac381478792ba 0x674351873b0f0e)) (q (w 0x18da351c9470f42 0x65c0cc810102c2 0x694381873b0116 0x674351871d036e) (w 0x1e1e190837c8d47 0xab4497495f86ba 0x1c744af8009125f 0x2574446873b034a))) (q (q (w 0x251c3d0819d0f5a 0xa9c3c249618d46 0x1240cc802102e6 0x6ac0db873b0e3a) (w 0x1a8c04389610e06 0x1260ce89470f42 0x105a0b9c2cd0679 0x139c1cc83c50f3e)) (q (w 0x10fc27e8a470f5a 0x1a8e0ce80490f52 0x28b406a802d0c6d 0x22c0cb8199082e) (w 0x1243d4843f033a 0x105c1fa84ac8117 0xf1445343f5882a 0x67c38e44ad8f5a)))) (q (q (q (w 0x22e045873b0d46 0x1c0c51084ad0d9d 0x67427e8a470116 0x1eb402487a9087e) (w 0x17542f088ea8093 0x12744cf87b68117 0x23414444ad894e 0x1b3e29782328d47)) (q (w 0x18da3cfc2430465 0xa0a040c0870102 0x36c19d49478452 0x2243c74961867e) (w 0x1c5a3c7c7851162 0x10e420848b18376 0x260e16f82ce92d7 0x80a4c2c5670b09))) (q (q (w 0x24fa4c4c0d7004a 0x27624cfc20f053e 0xb6c1b349b5822a 0xdc24e2c26f137b) (w 0x35c10148d391a6 0x133423883f893ab 0x247608a891c87f3 0xa2a4ecc2590189)) (q (w 0x234a4eec20103fe 0x24429c48d3860e 0x278608c81988a73 0xfe24f4c3fd0af9) (w 0x27ae20c84150786 0x15924f6c161032d 0x182c03d49fd87c6 0xcf4028873680f7))))))) (q (q (q (q (q (q (w 0x281e13a857c8e6f 0x282e0ae80d90335 0x119a324c6490679 0x285e53f8a0d88e2) (w 0x2866002800b0241 0xeea4e0c3ab1381 0xf141dd4a25878e 0x28a62a08590878b)) (q (w 0xfde2af83f70ac9 0x161a35cc4270d71 0x96c00e4a2f884e 0x8de2118236948b) (w 0x1b92523c0ff0909 0x29263e0873d035e 0x283a525c5710abd 0x108c2034a0f81fe))) (q (q (w 0x20ac1cf840a94a3 0x281c19f4a5d8fde 0x1f32503c3f70abe 0x1a4252fc6f5054e) (w 0x2986410800d0012 0x29a6150829b0011 0x29ae150829b14c1 0x29b6150829b0da9)) (q (w 0x3400482010505 0x29be006800903fe 0x662538c1630681 0x294a539c107012a) (w 0x294e1438283009e 0xcfa53ac2590401 0x25845294a7782be 0x29be0078a6e94fb)))) (q (q (q (w 0x94453eca7d067d 0x24006866c950f 0x2a363a4800f0e92 0x183c547c4790b99) (w 0x2a4e007875e9523 0x1f1412882590012 0x240068a92952b 0x2543af4a938f8a)) (q (w 0x165c1fd8962953b 0x2544d843fb8b26 0x23c04a820c92c7 0x2a760478a9c953f) (w 0x1efa43ac8750be1 0x57c3af4aa18936 0x37c2664aa382b6 0x1f1c1cf87be954b))) (q (q (w 0x2ac62ed85dd154f 0xa0a55bc2e10675 0x2a4255ec245047e 0x2a2255fc3590aea) (w 0xd643354ac1839e 0x2b1601d81369587 0xcfa4cfc577133d 0x251a563c2511362)) (q (w 0xb6455b4ac9851a 0x109421787ee956f 0x2b36116828a9597 0x165a567c1d30331) (w 0x10bc27b44438886 0x164a569c1c115a3 0x23c0084ad58ada 0x66a56bc0950112))))) (q (q (q (q (w 0x2b6e08c8ad9812a 0x80423189551369 0x96c12c816315b6 0x259c167833c92ab) (w 0x65c028833e936b 0x262419e4add82be 0xdf24c4cadd032e 0xff42bc4add8696)) (q (w 0x2b7e307825b07fb 0x1aa570c2e5156e 0x1592035c18107fe 0xac31c4ae384b6) (w 0x2b9e36489dc95cb 0x14c2495c5db1255 0x29ba574c5db0436 0x2bae1a6834b157a))) (q (q (w 0x26ae00589ab12a5 0xe8a576c3290701 0x3744b085b504b6 0xff430740dd82e6) (w 0xa0c12d83fa82e7 0xd2c570837c87fb 0x2bbe26385b495c3 0xa02423c227108d)) (q (w 0x2bc61518227010a 0x1116222844b0731 0x2bce012802b0511 0x13ca1c9c39308a1) (w 0x14d42c14af58846 0x2be601f813695ef 0xdea57dc35b0f21 0x14941414afd86a2)))) (q (q (q (w 0x172c1aa860e95ff 0x2c0e2fe87509603 0x183a291c5430a45 0x11341cc4b058ada) (w 0xf461e8854a960f 0x10523bbc4a10eed 0x23420a4b0987c6 0x12843814b0b887e)) (q (w 0xf342a54b0d8f6e 0x126c250870a8a97 0x1c4c24e8814961f 0x129c3844b11961e) (w 0x2c444028b138fee 0x203c24e870e962b 0x1c4424e8812962f 0x2c6e02882829633))) (q (q (w 0x9d4141822f127d 0x1f3a58ec20f04d6 0x2a862ec85e51542 0x2c7e1b0835d1519) (w 0x230258dcb1b0511 0x1d42590c38d1442 0x90c1444b238bb6 0x150c1fd42498492)) (q (w 0xfc60cf83f0964b 0x2752593c08f1275 0x2ca619e833f04b2 0x223c36e81c50e89) (w 0x2cae12d89f2911f 0x13f2596c4230f49 0x41c31b44a98952 0x14443ac4b2f8202)))))) (q (q (q (q (q (w 0x21ee288887a8eb3 0xe92283c5110a0d 0x11e403d43a584e6 0x223e4478a4880f7) (w 0x25724afc1dd12bd 0xbc3674a4983ce 0x22e2f1808a8d9f 0x2cba587cb0f1625)) (q (w 0x3c36a4b138212 0x2cbe21c8a288dab 0x267a560c1071581 0x85455f499f842e) (w 0x2a0624e8a80957f 0x2b821fac47507e9 0x5744d54ae1842a 0x2c961078b249357))) (q (q (w 0x48a1eec38d07b9 0x37208fc11f000e 0x18141fa40dd859a 0xfd600589d88247) (w 0x15e23abc1c30ead 0x252c34c49d984da 0x252e2d48aba8d33 0x2aee40b81a50e65)) (q (w 0xd74073814900d5 0x176c3d7406b8016 0x2cc60c7828681cf 0x1e7a599c3e313d5) (w 0xdea295c02f0a56 0x2cde5378b358626 0x2ce628985150b25 0x2cee3fa839f1061)))) (q (q (q (w 0x294a59ec1b70e3d 0x2541014b3f80aa 0x2d0e0a581969683 0x4240ca4b45811e) (w 0x14ee357853a968f 0x2772357c0971381 0x1f9a5a4c113022e 0x224a5a5c6ed084e)) (q (w 0x2644bc48938112 0x157c1fb857c969b 0x20b429a8840969f 0x20a429a883696a3) (w 0x2d5600789dc96a7 0xa6c1508a69001a 0x3400786b096af 0x26125acc8230012))) (q (q (w 0x96c53e4985928a 0x2d76129828296b7 0x2d7e220843d03e1 0x2e2200c40100d9) (w 0xd2c5374b61811a 0x35419e4b63869a 0x1c6638c833c96cb 0x19da4dfc2b5137d)) (q (w 0x16e44134b67951e 0x29825b4c8231042 0x3c35888c90b72 0x16e65b48009001a) (w 0x8125b4c25b0abd 0x1444004800d001e 0x2db616186d496d7 0x1fc25b7c00f03fd))))) (q (q (q (q (w 0xdea5b8c6f5084e 0x2dce1a5894104f2 0x266e04c899b0831 0x2dd619482a106f5) (w 0x17ba5bbcb0d0f4d 0x2a9419e4b798a6a 0x50c30e4aa582ca 0xfa453f4143828a)) (q (w 0xcfc1ab8b6c8c3b 0x2141454b7b8682 0x2dfe165833a96fb 0x17325c0c9270cdd) (w 0x115e0b98a9108ae 0x2a425c1c9930c71 0x157a5c2c45704e6 0x165a5c3cb4f04e6))) (q (q (w 0xa844a34b89887a 0x2e360b28a529717 0x2c8a5c7c39f0e81 0x91c1324b238bf2) (w 0x2e2a5c8c1eb0702 0x7ac1c04b9384b6 0x2af45b54b95864e 0xd5419e4b97956e)) (q (w 0x3400486c29733 0x25825cdc81b001e 0x241004b9d84a2 0x89c1414b9f801e) (w 0x17f427888129743 0x2e9648d801c9747 0x7fc10087930dbd 0xda5d3c35f06c6)))) (q (q (q (w 0xde59c83750552 0x2e941b1835f0012 0x14e409281349753 0x13e422880450982) (w 0x17dc2c882b906ea 0x145459c83bb01da 0x145c1ca83970a26 0xd945d3800d0722)) (q (w 0xd7c2ec85d70baa 0xe565d48ba506c6 0xd8c1ca8037001d 0x164a01bcba506be) (w 0xad45d285430c1a 0x294c00e4037806e 0xe5e2238398872b 0x7fc10087931399))) (q (q (w 0x15dc006800f0012 0xdc19483230a2a 0x13061a8860e8777 0xaa427ccb3914dd) (w 0xdc19483230dbe 0x164c2fa86768a73 0x14e41b182af006e 0x37c4a940378776)) (q (w 0x3fc07887088777 0x3c004876c8a73 0x6dc36c46df801a 0x3cc3d349cd8376) (w 0x1bb25d2c5390e06 0x425d3c1a70356 0x202c36f4ba9801a 0x29860078a608dbf)))))))) (q (q (q (q (q (q (q (w 0xdfa5d5c0ff05e9 0xe7c46f4bad83aa 0x2ec60128194975f 0x2ece082810f0401) (w 0x1161e780ad0089 0x213a056c2a706fd 0xab41bf4bb58112 0x2ee61cf8408976f)) (q (w 0xa225ddc9b30039 0x7640cb4bbd844e 0x29cc0a588ae977f 0x2f0e12d8afa9783) (w 0x5344c4c9890329 0x2f1e153878c978b 0x1b025e4c27514f9 0xa8c3b44bcb924e))) (q (q (w 0x2240e64bcd853a 0x2f460a888ae979f 0x160e2f786070b05 0x65a303c14911fd) (w 0x97414348ff8112 0x24ee03f893a97a7 0xa1a5eac231115d 0xf5c5284bd78126)) (q (w 0x2f6e0a589f497b3 0x13325eec3e50829 0x2f7e23285b50ab6 0x1da25f0c09913d5) (w 0x15825f1c2a5053e 0x15821efc56f07be 0x13f25f2c56f07c2 0x138c222443f887e)))) (q (q (q (w 0x139c51084fd09c7 0x1fdc375872517cf 0x6740d881ad0346 0x2fa60d487090ff6) (w 0x1c925f5c4ff131d 0x6fc0dc87090c0e 0x25404786eb115e 0x64a5f6c19d0112)) (q (w 0xbda5f7c1010292 0x2f043924bf1843a 0x3540df81b90e12 0x2fb40ce8199032e) (w 0x2fb619387689783 0x257c1bf838106c2 0x1c41444bf383ba 0x10c621883dc97eb))) (q (q (w 0x257c150829b0ed1 0x8741404bf397e6 0x1baa5fcc07117ef 0x174c4734bfb8112) (w 0xa6c16c876897fb 0x2ffe1bf837d0542 0x300616d82d91235 0x602601c42f09e5)) (q (w 0x10a45c0427184e2 0x301655489a49703 0x15b46024c078c1a 0x302e013879e9813) (w 0x2de252bc32114ad 0x250c4624c0d8b6e 0x2e943a148c58b2a 0x231623a88c4981f))))) (q (q (q (q (w 0x1582608c5f91005 0x2c1a609c26904e6 0x17ec3ff4447888e 0xb94170860e960f) (w 0x17cc23785c085cb 0x11342cb446f8bde 0x1da229ec53d089b 0x15141cc45c18b8e)) (q (w 0x1d0c5e0878c982b 0x305e0298c129783 0x211260cc1b90e49 0xdb260dc8370bf6) (w 0x193c1604c1d8612 0x1ee42fd87b08c9f 0x30862fd87c8983f 0x1e52611c6bb0f41))) (q (q (w 0xfea612c35306ae 0x1c44514c2784a2 0x126c21287f29853 0x72615c4f109e6) (w 0x17e43da4c2d958e 0xd041358366985f 0x18b40a34c31867a 0x9b419f41478c2a)) (q (w 0x94400e461584ea 0x30ce2fc88408c5b 0xa2261ac5fb101d 0xe1c2444c378132) (w 0xa2400e4c398706 0x30ee1468071043a 0x7ee0fd80c70c9d 0x72327c5430b2d)))) (q (q (q (w 0xa541b84c3d8506 0x3106316833a987f 0x310e07f88e114b5 0x72622c0931365) (w 0x17e441a4c47971a 0x2bcc00e4c498bf6 0x3136522833e9897 0x96c19f89bd0681)) (q (w 0x2df612d8b7c989f 0xa8c4234c51803a 0x3156522834098a7 0x2fc262bc0990515) (w 0xafc5f84c598c42 0x18ca5f8c3410506 0x126c37b4c5998b2 0x1bca615cc2b09e2))) (q (q (w 0x316e56586e90846 0x232462ec5f90d21 0x31862fd87b898bf 0x318e42185fd1071) (w 0x26b2619cc331089 0x165a632c30701ea 0xa741434c67856e 0x1b443814c6984a2)) (q (w 0x273c38246d19302 0x3d437e49819302 0x2e7a4e7c47f174a 0xd5436f4b9f801a) (w 0xb540fd4c6b86b2 0x1fb42fe87f098db 0x1c6638c833a98df 0x17f4530c82114c1)))))) (q (q (q (q (q (w 0x1bdc18486e298e3 0x25fe4bf863498e7 0x20ea63ac5450b2d 0x17f440d4c778bfa) (w 0x2bd44ff8a3e98f3 0x33c23e80ec93ff 0x108c2468af4819f 0x10e021813a88fb)) (q (w 0x185a246c8531421 0x95419f4c7b868e 0x2f460aa8bd098fb 0x157a63fc03d0169) (w 0x2e6230ac61504ae 0x1d92640c00d16da 0x2ea23b2c16702ca 0x7ea5d4c009001e))) (q (q (w 0x71436d4c8385a6 0x40c3364c85837a 0x20fc2fd8832990f 0x322e163833c9913) (w 0x1fca646c3530ed1 0x1a82647c7a50612 0x32460068009001e 0x1a7a51bc14b146d)) (q (w 0x324e0068009001e 0xfea64ac1bd0e45 0xbda64bc59304ea 0x69438f4c99857e) (w 0x32761348b9e9937 0x23ec22b82b50da9 0x17f43ff4c9f86a2 0x2d9a651c8031943)))) (q (q (q (w 0xdc41b4ca586c6 0x1b6a653c8391066 0x5ca654c1a5035e 0x1c62655c21506be) (w 0x79c1bf4cad8daa 0x32c655d8754995f 0x1d523c3c34b0f0d 0xaea659c74d0bf6)) (q (w 0x1b7215dc211042a 0x19f2458cca91162 0x6843934cb587ae 0x32e61f48208996f) (w 0x1c1265dc34d176d 0x1bf265ec1b10356 0x1bea65fc1b10386 0x1c5a660c1ab034a))) (q (q (w 0x330666086fd036e 0x1d32649c81d1925 0xab45d64b039606 0x33165cf85369987) (w 0x331e38481c10dd5 0x1b6a664c6ef1751 0x27364e686fb0382 0x201a665c5350f8d)) (q (w 0x1bf2666c715093a 0x1b62667c1af0382 0x333e66786dd0356 0x298245fc317117d) (w 0xab41bc4cd18bf2 0xd745304cd383c2 0x329610a8ca499ab 0x882631cc4918c5))))) (q (q (q (q (w 0x9c266bc4cd0b66 0x334a138c36106ee 0x7844974cd386c2 0x3346668878283c3) (w 0x1bd2559c3611565 0x20ea66cc7f1084a 0x159266dc83f0bf2 0x245b74cdd84be)) (q (w 0xf9c0b94b6f801a 0x2a3c1b1884a87cf 0x2a3e29f83fa9097 0x2ea266fc20f056a) (w 0x6bc65486ef12be 0x32a6506861c9753 0x1ca46484ce198c6 0x8861f082209923))) (q (q (w 0x27b258bcb170ffd 0x5742b549ed80fa 0x24a61b0892899c7 0x11213bc2770801) (w 0xbac0674045803e 0xbae17689ce819f 0x3292200c1c717dd 0x85442549cf806e)) (q (w 0x2f6e0e48bda9097 0x1aa5b2c0d716c9 0xc9c5c8406b842a 0x2fbe0058ce09723) (w 0x14ea49fcb39127d 0x8545b3450d8a1a 0x2d9e0ed8be68a77 0x1aa5f3c4c9067d)))) (q (q (q (w 0xe44590406b8396 0x2dce1898b729643 0x882462cb391189 0x109420342218da6) (w 0x33860298a16994b 0x157c19d85150da9 0xe3c1c94ce59282 0x283650689528727)) (q (w 0x2e7a673c2030681 0x1b546624ce984da 0x33ae29a8496998b 0x3382676c26904c1) (w 0xc5c57e4cef8016 0x2e3e5c7874a99e3 0x33a41368c9f19e1 0x2a4447d8a1b067a))) (q (q (w 0x22f45dc4c9f86a2 0x2b761898adc99e3 0x330a17cc2f90675 0x69c36d4cc3869a) (w 0x33d62fc881699e7 0x1cca515ca2b0df9 0x2d6267bc755033e 0x298267cc34d0696)) (q (w 0x1e4267dc34d0696 0xd741bc4791869e 0x28ac0cf8cf299fb 0x33fe2138bb899e7) (w 0x2d3a680cc390fa9 0x12843874d0384ea 0xa8400e4d058ffe 0x342611289109a0f))))))) (q (q (q (q (q (q (w 0x342e6838c63003a 0xbfa686c2c90405 0x96c6724d0f821a 0x262c1bd829b19cb) (w 0x34441bb8b5a9a23 0x178c631801d1a16 0xd3412d8b4e9a17 0x178c4c58d1198c6)) (q (w 0x318a685cd0b003a 0x24fc59c8a6f0ae2 0x7448d82a90626 0x24fe2f18d0b137e) (w 0x2ce45b18d0918c5 0x24fc1ba8d0b003a 0xdf41898cd086eb 0x262c688829b0542))) (q (q (w 0xd3418b8cd08627 0xc4c4f8837f0702 0xc4e1ba85e3003a 0x22c43768cb70e89) (w 0xaa44f884f89163 0x7227cc8bf003a 0x85c157837f163a 0xc4e1ba831309f2)) (q (w 0xdd640b849b100d 0x238a189c5df0625 0x17e441f44f986c2 0x22fe2fc8844907f) (w 0x1cba471c19f0e4d 0x2cc249fc711033e 0xc5c5488c9f19d2 0xd4447d8afd166a)))) (q (q (q (w 0x2dcc0c682fe963b 0xa845c28b6d1732 0x23ec58e83770536 0x137c0f8418d86a2) (w 0x126c6754b1d854e 0x1a7c33986b10022 0x2c7408688af121a 0xa9c146818d033a)) (q (w 0xbfc06a894104b2 0x2e145cc837716e6 0x74150829b16da 0x134c189835111f6) (w 0x33a417c418d8626 0x2bf459a83171522 0xc4c1a888fb031a 0x33941508d08831b))) (q (q (w 0x2e1218bc3511096 0x17940c6837f15ba 0x744c5831706a2 0x267c59b418d8626) (w 0x63218bc9bf0552 0x23ec00e83170bbe 0x2e20c6c31306a2 0x6cc36e40418082)) (q (w 0xc4e6798a2b0e2e 0x63218bc2a10701 0xd8c5db418d8bc6 0x250615983789097) (w 0x2f4a4cfc251173d 0x8045a749bf80fe 0x1d7c18886fe9457 0x32f465f873c95bb))))) (q (q (q (q (w 0x2cc65f78c5c963b 0x2b5a59ac1c10dc9 0x1bfa54eca9d038a 0x65c0af8aa30386) (w 0x338c58e819d153a 0x232256bc19d163a 0x318a59bcbef1662 0xb240b2834104b6)) (q (w 0x17942ef801d166e 0x42454e8198966f 0x73c4804b73833a 0x6744808b72970b) (w 0x28c60448a3096e7 0x2ede19f83591901 0x2b5a5e9c08903ed 0x17f43e44ad796e6))) (q (q (w 0x2edc12a8c8096e7 0x2ede1d388e884ab 0xcfc19e82c90401 0x26164c2856098bb) (w 0x321a63ccc791041 0x17f44194c818212 0x133422a8a64990f 0x2cd659a870494cb)) (q (w 0x327e0ce8b4713ea 0x32de07181db0269 0x1bfc3368c810329 0x4240db87049903) (w 0x6740a581990e3e 0x326c39e4cd1809e 0x52c08486fa9937 0x8945c18b728297)))) (q (q (q (w 0xb2c4c58a930f9a 0x9525b9c2590682 0x2e0c2af82250a2a 0xa3458d4b8384b2) (w 0x96419f834306de 0x198c45b8af499cb 0x31146378ce519d7 0x2e0c63c8255044a)) (q (w 0xd64165898b16e6 0x96419f834106aa 0x2f2c2374255831a 0x17bc1b6837105ae) (w 0x2dce2ef882c85af 0x2cda51ac25d1469 0x9560b3801d04aa 0x96c5e5c2c90681))) (q (q (w 0x80c100834099cb 0x1f242fe87cc99e7 0x1c3c2fe87109a17 0x344e08187571a23) (w 0x344c17f83011509 0x894685849b0592 0x177c6518c79173e 0xd045cc834306b2)) (q (w 0x2a161648ce518ba 0xe7c11b80791471 0x14d454240798846 0x20a42fe8b72950b) (w 0x33cc2f28a8519ca 0x95400e8b37031a 0x15941f18764950b 0x17f4361825b00f2)))))) (q (q (q (q (q (w 0x22bc24d85df0d22 0x19cc2f28535040a 0x7412a8a8502ca 0x6f40d8871680f3) (w 0x70c64042559936 0x2a161ad8c5c8ce7 0x2dce3af81b10cd9 0x2dca640c4df04a9)) (q (w 0x320264dc15702a6 0x2cdc0c6807915ae 0x2e0c6434079803a 0xd04165898b1076) (w 0x177c63b4ad784b2 0x1a7c6728b839066 0x1e400e8b3715ae 0x2cde0b2869e95af))) (q (q (w 0x1e603c8ad702ce 0xee208dc08f0235 0xfa441b43b98786 0x177c4208a170bfa) (w 0x177c4204ad78016 0x1e7467288370bfa 0x179403c8ad70d62 0x56c0af86b08f3b)) (q (w 0x31de0b386b095af 0x1e63ce807902ca 0x213a36bc0590dad 0x96c673479d80fe) (w 0x40c17f4c8199ca 0xc3e1878c3e8207 0x30fe15282250505 0x16450bc00b142d)))) (q (q (q (w 0x1a263448c5c99cf 0x32a66728ca91901 0x317662e8ce7067d 0x301a63ac43318e9) (w 0xd0c4fd828d1672 0x244c48c83ea93f7 0x2a9e55387bc9227 0x3202608cc11100d)) (q (w 0x262c631801d146a 0x20b42fe882899cf 0x1a2424d89fa905b 0x17940c68d0b1946) (w 0x32a403c801d19ce 0xf524fdc01d0bca 0x27ea654c54513f2 0x10cc20849fb8bbe))) (q (q (w 0x26340b28c5e99cf 0x317e631898b13f6 0x26364cc898d0401 0x263434885fd0d85) (w 0x262c4fd816502ce 0x26362ef807918be 0x27ee0e281c30db1 0x67464f810913ea)) (q (w 0x27d4339875e93eb 0x6740c1856b032a 0x6f40e1814a8ad7 0x6740278cd10332) (w 0x53c0de86a08297 0x338c2b5814b0ebe 0x137c3e8414b833a 0x32045428c628ad7))))) (q (q (q (q (w 0x6ec372467384aa 0x1f124facc850e3e 0xe5a542c7490362 0x13426c80bb007e) (w 0xaac3ce806100fe 0x1342ef8672809b 0x13b44478255150a 0x740c6814b163a)) (q (w 0x326c03c898d033a 0x6344c6814b04aa 0xe5e17082fe8297 0xa241458245133d) (w 0x1e7612c83408ce7 0x1acc362858306d5 0xdae35688510cca 0x160e28985150b21))) (q (q (w 0x285a356ca450abd 0xa34141498d87ca 0xbae1758c0e933f 0x2622157c2af173d) (w 0x4645444a8582c6 0x303e284837c9513 0x66a515c20b1455 0x8145154c5f9432)) (q (w 0x56c0af869e9457 0x326e12c887c990b 0x3b20ebc15f03ad 0x327e09b813d05c6) (w 0x5ac02e805f10fd 0x17e4c087a080bb 0x5ae0d681a30db5 0x1d1236dc0770df1)))) (q (q (q (w 0x21fe667870b174e 0x725d3cba90dbd 0x6c43e44ba98552 0x7143784ccf901e) (w 0x338e667874c99a3 0x1c7c382819f0e79 0x344e0d486fa99e7 0x275268ac2b3017d)) (q (w 0x33444074d178232 0x1c2c0df86ec99a3 0x230c34349fb93f6 0x344a68dc4251a33) (w 0xc9c18b4d138346 0x293e2258a4e862f 0x1f0439381a30e89 0x23540c3425584aa))) (q (q (w 0x14f6155853c91ab 0x34760718105026d 0x347e3a084230e9d 0x72186c30d0c2d) (w 0xa9400e4d218556 0x27ec59a87c09a47 0x3496531874a966b 0x349e0ce80ad10fd)) (q (w 0xdc264acc950f79 0x6d438b4d298da2 0x33ce6798d130dfa 0x344e39981a30fa1) (w 0x34ae16382510da9 0xcf2547c20f151d 0x2ef2695c33f1a56 0x72c5e24d2d854a)))))))))) (q (q (q (q (q (w 0xd0c53e41cb869e 0x6025e2c36d051a 0x153c57b4d2f825a 0x1c5c0dc86dc8a9f) (w 0x2f165e283709a63 0xc264acc950fcd 0xf9c34c4d33810a 0x142a34cc35102e6)) (q (w 0xd4448d82a9150e 0xabe15a82ae8a17 0x29f416382a10da9 0xd4447d825b0a6e) (w 0x6545e9819a9a6b 0x34de53e801c97a7 0x34c25cbcb970039 0xa345fc416b82d6))) (q (q (w 0x195c1b8818b05ea 0xa2a5fcc6650c4e 0xb2417d8203004a 0x34e60128acc9a63) (w 0x1cea69dc2870039 0x72175cba505d6 0x23642444ba5853e 0x34f61cf848891b3)) (q (w 0x34fe014801f07a9 0x1f943d28a0f0e81 0x1d2c50787ae9a83 0x283c3814d438ffa) (w 0xa1400e4d458dfa 0xa1c0138232850b 0xca41918a6e9a8f 0xa0c60582869a93)))) (q (q (q (w 0xd44191866a9817 0x23ec6a44d4b95fa 0x352c1288afd06a2 0x353603b818a9a97) (w 0x161c2c282670a19 0x1dc14c88a284cf 0x353e52f879a8a1b 0x13f26a8c0950f35)) (q (w 0xf943484d53918a 0x2dea1dac415076a 0x221c3f84b7b82b2 0x5340e48194910f) (w 0x6540a486908393 0x1a4251bca371582 0x1bd26aac08300fa 0x6f439781c5146e))) (q (q (w 0x6c43a881c30e22 0x2f6c3484a37833a 0x1bd451b8101020e 0x7143a887110e5e) (w 0x28de0d881c3037a 0x6745a1808f0f35 0x41c08086909687 0x355e153879a97b7)) (q (w 0x1bd40ce8d551465 0x2d0c5ed87110382 0x65c044879a9ab3 0x70437a8d5901aa) (w 0x6745a18bdb0e22 0x1546ab89ba9687 0x1bd45ed807d032e 0x1cbc0db81bb0e22))))) (q (q (q (w 0x28dc3e6819d1686 0x334c1598a609377 0x4ac09680e9016a 0x2d0e1908a608257) (w 0x2d0a6acc1590e5d 0x356e1c08b43864e 0x355e3978d5700ce 0xd7453082b318fd)) (q (w 0x355c095818106c2 0x3a42c4412b8e5e 0x356c05482b314c2 0xd846978cd28153) (w 0x356409580a900ce 0x69438886f50e5e 0x26ec3a881ab035e 0x2a651b87cd033a))) (q (q (w 0x2d0c0748a4314c1 0xf466a412b925e 0x2d0c09581350302 0x2504530412b925e) (w 0x2d0c07481790b13 0x2c467e8a6082f3 0x4ac0bc8135007a 0x1bd4397892f1686)) (q (w 0x6543a881af034a 0x2a451b87cd033a 0xf44af8a608163 0x1622095cb43026a) (w 0x2d0c095817101d2 0x4dc30280be8257 0x2f3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,8296332496021207130562548075782162),(14,174),(27,139104932995265),(32,62871559003804801206173836),(33,65289410679062857111486612),(34,114910240563337),(36,932345188155047969),(38,596756014164352414424990097547),(46,25942769214230293005457472896413699647148721913873),(47,9150449851754151936057),(49,58337054090517623562469515),(53,7121258451406152687760),(60,9150666050926625734753),(61,16443654333),(64,7637771781922016583734),(69,127008626122806),(79,1089975025887764626),(84,1089954130602762273),(85,7379494858986439647366),(86,869298093920878737),(88,8928917770138328768545),(98,1089971176791556242),(102,534854176828936409132123234440),(103,134700644655253),(110,1099011912359075987),(114,64383048328715367900954771),(115,133602877423670),(129,6789226075724599992467),(136,1540347076943732806),(141,7932924206644854997131),(143,963870386419859607),(145,125358889885838),(149,40213061803446946267663166335014281330),(161,123615100178952994481725446),(163,19948530528354027813552134),(165,9150620989088540336225),(181,711654512695713825),(185,9335151511563211866284),(188,4624825192889087474409777593942152),(190,12684796050),(198,16644579511),(228,87421711728785),(229,12953313437),(230,123705729720462),(235,123705729622155),(240,106114483200145),(242,15302459549),(252,1324114368224616454),(253,34456821063449881121734662),(254,194621209395299),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,16242262243),(271,13208413748962376736809),(272,138554237534413),(273,12027736546106405347334),(281,1035927981128999046),(283,34156139369260888915304480),(284,125358889853128),(292,128104850071694),(298,1008911880251736097),(304,1053937981860438154),(306,7969862735736417230984),(307,500915584819723041118006952914951292125218),(312,58337496888945382551404692),(315,130302598029450),(322,96768433111182),(329,12987052816778589241376),(343,8892357570357997478059),(349,1080963428250927248),(352,1378164161628233746),(359,1089971177462849682),(363,4192975679358904340354670985729690661581766688),(370,139104060121269),(373,963870386419859479),(380,103366509650090),(390,960678044181140015910979174434),(391,11806461178465904492561),(393,711654513233231905),(395,869290946692645017),(396,113808983597127),(398,16926990841650492131713038),(408,74960522106096258303393944),(437,888878731603387024313852297264),(441,15975731583899931115552),(442,9298167937122211668057),(453,76473524262190796718162058),(457,1008923428546789520),(458,96768433021074),(459,6973693518111768363158),(464,13624639666),(465,16309371107),(466,130307833077937),(468,16309108883),(472,1040449725315760270),(474,73148535419309650628165746),(476,1035942827086372998),(477,8634004066435935133834),(482,1035947225669755014),(488,1117024664621359272),(493,3579028655864109285398),(494,1035945575999725773),(495,1085496716705767594),(499,9335151511563211866289),(504,10551785325185745502233),(505,36574286084320138514137113),(506,1089971177127100555),(507,129207784546474),(508,1026935627563204762),(509,9298244509318241452204),(510,76171219011297048329027750),(512,716158662683549838),(519,68916704750315353595338895),(536,1035951623716331725),(537,1085492868750647503),(538,1026937277300465809),(539,1026944424327389391),(543,1013428677307007121),(545,8892375604000980631728),(546,1026944424327389329),(547,1085492868750647441),(550,1085495067035435153),(555,626472622208523650349258932396),(556,1522279351851835410),(557,9298217484420801749146),(559,9335137998015148269772),(567,931043344219167655751412285492),(569,1103514963975757970),(571,977380085656101010),(574,4169432588351221137440),(582,10588994084000590200861),(587,34155991763778151360233489),(596,8412728725739174199456),(597,1026940026482163865),(598,819708464468508697),(600,12617859231),(604,1121521666105114777),(607,1139547610224992409),(608,139104597409985),(609,9150598488137598763160),(624,139103523578056),(625,1026944424125636753),(635,299615645461932312132019552281),(636,869290946961080477),(640,1058442130840871051),(642,15705358563),(643,1859799),(644,16645005501),(645,1139543209829327001),(646,279798327561780294207553060881),(647,526949196901974034),(657,1121528812326559913),(660,8892380109248801398926),(661,128106460790951),(667,139101174382762),(668,963853886832238615),(669,9335169527061702738093),(670,1085494517279613073),(675,1080992019110232232),(676,1117020816129196200),(677,1117024664621293736),(679,111225640025577310462435376),(682,936862535436583047),(692,309521583996834513706558095408),(693,105563653374016),(697,139103993348301),(700,1080994218401956012),(701,9298244509318241878224),(702,1135039063399170220),(705,16175112400),(720,1121502421899804825),(721,1085497268072095913),(732,76171477310752275358351477),(736,76473598089713781719760982),(742,1117027414004367540),(743,846849518089030855946956030024),(744,3579064710499651502097),(767,217711624732778),(770,15302598865),(771,720663362091032723),(776,14351864145614343323654),(777,8486466158039661658246),(778,129207784284314),(779,14315123789751604543522),(780,282280554021248159845097685010),(781,139101845495986),(782,15772303499),(783,15089887040847405711394),(784,3449143),(785,34156139337730741036646417),(786,1292563332980850710),(787,3547423),(788,3547409),(789,3547417),(790,1417387),(791,3416349),(792,3383583),(795,819735405792378934),(796,129204361674894),(797,14499591230488700059682),(798,14794739135668052885538),(799,3187043),(800,133602072543379),(801,788217906391629963),(802,3252579),(804,9335106441478050889866),(805,3186995),(807,1121528812326486185),(808,29319698004843549425926166),(809,1400655222267117600),(811,3547447),(812,80273610948675),(818,3547457),(819,3318087),(820,14315123807345938333762),(821,1089974476131958954),(822,711649014735487006),(823,15052993570294320398402),(824,108211921663782136115421254),(825,8412548562510410989710),(827,1139544862318100653),(828,932356735510749238),(830,34155069322960886986653713),(831,3514703),(835,10551893412126692425745),(836,846777347004907654),(838,3514711),(840,1089951383434608754),(844,626472622282310626644432699544),(845,116560246309013),(847,1080944184179867760),(848,702641815480746012),(849,932341891634348177),(850,3023207),(851,3449191),(852,3481959),(854,15839617250),(855,1085481323139948679),(856,1116972981198831736),(858,10551974489564368805902),(859,7084261359569871495198),(860,34155069304946488477171729),(861,10551929453568162258958),(865,1053922586415644778),(867,1135043461982617785),(868,113810124980367),(871,109413622153383),(872,1116992773347090489),(873,132506923581645),(874,1026919683100868776),(875,114363102224523),(877,9297807599670978142223),(879,1008905284121591904),(880,129204563075226),(895,684627416971264024),(908,1053945678844510380),(909,100067034882102),(923,8633877962898730598543),(924,129204562903179),(939,544988885588344857),(940,2040035),(942,125359426699421),(943,864771402066083904),(944,1053940181017772170),(946,113260100632654),(948,963869287847886934),(950,1008886590141939808),(951,125903880405126),(952,34156139261156903793066016),(954,14094516383),(955,4464634531228745654297),(957,103915996922010),(959,12148097178),(961,1135006073687965820),(963,106115020095641),(967,6715330993792620306486),(968,12953403549),(969,1085473624813813926),(970,819754099772031030),(971,1049435481946013865),(974,97868280184971),(975,1049465169229701254),(1046,133056612319334),(1055,138554572169328),(1059,792729753027223687),(1060,12322934001327489499206),(1061,1139516820207960209),(1062,113813011112078),(1063,1085463728873414798),(1064,3383655),(1065,2629919),(1066,1445673074652561430),(1067,2810177),(1068,1292568831210160160),(1069,1950094376537817120),(1070,2941215),(1071,1292568830941724704),(1072,3449209),(1073,129205234163866),(1074,1445722008624889912),(1075,114363102478471),(1076,932356186829086859),(1077,3088737),(1078,87421443268750),(1079,36574286124865180886564896),(1080,12986944725439260139551),(1081,13872496542763753201752),(1082,4464634536726706454560),(1083,299616552525258912430752473110),(1084,2454456314850465775970684909076505),(1085,1859767),(1086,8486322025257252274310),(1087,1008893188151312417),(1088,71032878224384719387189382),(1089,8412692695292820635790),(1090,3023183),(1091,8929160958470892666951),(1092,896312544523829383),(1093,129204093173790),(1094,932333094467477639),(1095,1008911880251637793),(1096,133602676392070),(1097,1013406134097330321),(1098,11437526296992653131814),(1099,869296444452053116),(1100,29319661219450040407744537),(1101,139104596893867),(1102,1013416029701980302),(1103,105561438552128),(1104,1139543212648366288),(1105,19647258394216945615552526),(1106,103914385932352),(1107,125359426838728),(1108,1085491219751624864),(1109,26599578080260235488075790),(1110,932341340871843994),(1111,963850593868234838),(1112,1008893188419747873),(1113,6715330995444975190070),(1114,55314591967526261657600136),(1115,3514721),(1116,176478126538784),(1117,176478126473248),(1118,3481935),(1119,138555109081203),(1120,1085491219751575712),(1121,157786428801056),(1122,132505715474608),(1123,3579028674007997480992),(1124,1134987379708313724),(1125,1139536065151508687),(1126,3383607),(1127,36574286084320138514333728),(1128,1400655221998616608),(1129,19647073926779507122053142),(1130,16926990787607296603275286),(1131,3449175),(1132,1292580927314640918),(1133,26599578080272879938953242),(1134,3383639),(1135,23879015370781403396653070),(1136,1292563883072307222),(1137,8264843959342521901081),(1138,1139516820342284448),(1139,9150548936445525671993),(1140,139103523471560),(1141,9150593984536427307062),(1142,936862535235526815),(1143,9150593972441799458873),(1144,963876435814391894),(1145,869298644347723900),(1146,1135013221050491004),(1147,932341891634380959),(1148,55012581873554787681091600),(1149,16980418748),(1150,74961296747737513472761911),(1151,788217906391629969),(1152,87971601784979),(1153,58034343015762250095968320),(1154,106115221569709),(1155,139101174382746),(1156,1589806406616612896),(1157,10671538318),(1158,1008900334574157920),(1159,7084265876919165763648),(1160,129204428857510),(1161,70729687633364822512582806),(1162,96217938968715),(1163,129758144315567),(1164,932341340804694166),(1165,1085473625686343855),(1166,118208238706835),(1167,3383631),(1168,2892111),(1169,29319698112943135964528654),(1170,12359674331350228484113),(1171,123616834470152191827386402),(1172,1085473624679514269),(1173,614092012926716688527107997874),(1174,133603280724138),(1176,6715331000392441970742),(1177,954867036932235413),(1178,819742553758810166),(1179,129204361207883),(1180,8486322025257252348046),(1181,96768768483467),(1182,113811266068619),(1183,8928926776787827171359),(1185,132505715417264),(1186,3481969),(1187,1040428282691272873),(1188,869291496448458905),(1189,136355885252787),(1190,10335445067),(1191,8707908161061572706400),(1192,716158662750707862),(1193,1053957775351300234),(1194,118209245438111),(1195,68916704763853643288092822),(1196,12617859123),(1197,65289669010057027776749704),(1198,869287647553724561),(1199,106115020071065),(1200,12617859219),(1201,851276548451590279),(1202,7651246166),(1203,12416622746),(1204,7896039728446677811286),(1205,1085481323207401670),(1206,11946639421),(1207,16711041110),(1208,136355750281302),(1209,8053997654),(1210,7651115062),(1211,1085495067505336495),(1212,936862532081139847),(1213,1135030265561317532),(1214,11806717932574542856224),(1215,1292595222710714416),(1216,1116998270905163831),(1217,1103514961828012178),(1218,128457039213589584102948912),(1219,113813212414094),(1220,103364831731866),(1221,16242229475),(1222,133055269953675),(1223,129207784259693),(1224,129206509420686),(1225,129207784038539),(1226,11806461178466844147744),(1227,13872496541113814548536),(1228,1139543212648317098),(1229,932356185352691847),(1230,129204428857486),(1231,96218677297201),(1232,1053937981860438159),(1233,1950076232918056982),(1234,16980410568),(1235,118211057238163),(1236,14430060691),(1237,1053955573241077907),(1238,19647258430258388293386262),(1239,68916704763853643288092819),(1240,103915594293390),(1241,96218677321870),(1242,8929070910122409279634),(1243,788221204657979531),(1244,80273879416966),(1246,9298023808193931870364),(1247,1058442681200550027),(1248,1085481323139809415),(1249,554660311611782603133963960472),(1250,9298023808193931911324),(1251,788222854663643278),(1252,1013416029702013078),(1253,125359426773199),(1254,702645114417979425),(1255,1139543762806513837),(1256,932336942758183047),(1257,133605092835482),(1258,98416425255046),(1259,125358889861320),(1260,1080994218401956011),(1261,8855301946026721869968),(1262,788210208669253766),(1263,864778549227216960),(1264,968361891486351495),(1265,15302664392),(1266,13872496542762007986201),(1267,1693488158186733624),(1268,138554573168812),(1269,1026934528051200142),(1270,87971601719435),(1271,932356186829086879),(1272,106115020226720),(1273,16443154602),(1274,864776900026572833),(1275,133602945089690),(1276,954875282531164297),(1277,1008889889078911009),(1278,129207784562858),(1279,4169450606599229530144),(1280,123705729687699),(1281,129206576603334),(1282,1585320400987095065),(1283,9298240006267967193242),(1284,26599578134303431016529942),(1285,116009148244110),(1286,73148646126795141430788234),(1287,26296202859679909463449614),(1288,11806479192865420607517),(1289,12617924767),(1290,1058470721096138911),(1291,133055269912715),(1292,963870386017198219),(1293,139101174317210),(1294,29319698144468883111936022),(1295,869298094524833945),(1296,1026944424662892697),(1297,7626978365443625745080110658355225),(1298,1049465171377447046),(1299,29319698112917294823981070),(1300,1121528814205796553),(1301,9298240006262598221958),(1302,114363102093451),(1303,13577312602188029493265),(1304,788217356233130129),(1305,87971601817742),(1306,129207784300683),(1307,1089933788496535585),(1308,29319698112943136233275424),(1309,1396214294534086678),(1310,16926990841650492131721238),(1311,13577312604388730871887),(1312,1094503914349478027),(1314,1925291),(1315,12617969311018801094687),(1316,106114214731921),(1317,1085496717980573866),(1318,299615645646426784365235789894),(1319,1013428676904296593),(1320,12322934001327489499150),(1321,792729753094414482),(1322,1085481872358973600),(1323,1013416031648391321),(1324,34156139369260888311283782),(1325,10551929453568162258970),(1326,827016490278240978391219650574),(1327,8929021365024385925136),(1328,1089970077414260850),(1329,13208413754460270772294),(1330,61056435924611024069853206),(1331,129207784259659),(1332,8412584591307564245127),(1333,73147133340642768407642226),(1334,68915892971992665942253714),(1335,8412526042313250930856),(1336,11946770591),(1337,788217906391621767),(1338,96218744242310),(1339,103365502820491),(1340,184174707867680),(1341,3579028681705518268430),(1342,103365905604778),(1343,14094516363),(1344,3579060207452397232153),(1345,11437373169657520209951),(1346,12617777311),(1347,103365905604781),(1348,968361891486376071),(1349,106114818760861),(1350,810742502202261534),(1351,9298244509318174343337),(1352,9335169527061367193780),(1353,864790096045736000),(1354,7084360468456138932288),(1355,87971601793047),(1356,132504104575136),(1357,1085496718383251629),(1358,58034896418080613427060769),(1359,815247750492995727),(1360,864791740279365696),(1361,864778550032515136),(1362,13557530771),(1363,8486466157489234174016),(1364,132506990485680),(1365,74054676273597726984421512),(1366,1085495067505336465),(1367,103375628089503363965288518),(1368,1094480267869478976),(1369,8412584596254762442891),(1370,3579064702805016510496),(1371,12416622762),(1372,12617924765),(1373,9298167905236373741599),(1374,101716571013289),(1375,1139547061408850093),(1376,87421443252359),(1377,9335142472474495918250),(1378,65289410570967669760229511),(1379,96218878525582),(1380,1040427732599906353),(1381,1080977166776803345),(1382,824254950485901447),(1383,1013397337601654926),(1384,299615645461932298936269348881),(1385,36574175471427282584936465),(1386,1139543212648366256),(1387,1116980129165262968),(1388,788217356300238983),(1389,968370137823658119),(1390,58034047809302028981575737),(1391,76473561182700541968744619),(1392,9335133471322622255264),(1393,129207784521903),(1394,1058442129834098823),(1395,7637740263871517638790),(1396,1053969871657287846),(1397,68915893012528361056362666),(1398,1121502421899878560),(1399,1099011914909237403),(1400,788223404620783751),(1401,96768768532615),(1402,1585329197751590944),(1403,13577348635934797389872),(1404,65289410570967669760229521),(1405,16979935389),(1406,139101174431920),(1407,8597223194668955984042),(1408,139104932954293),(1409,133056611729438),(1410,1139544862318485692),(1411,128657222770774),(1412,129206576603278),(1413,1013423729169260689),(1414,9150404799260976144438),(1415,1008923974476701785),(1416,1117015863091470423),(1417,716156463526002742),(1418,1117015867252736089),(1419,8634085150470546735193),(1420,8929233021562488823895),(1421,96768768655499),(1422,864778000075071521),(1423,7121294485151041167390),(1424,1085491218744606873),(1425,127004197232670),(1426,9298280541963685331113),(1427,96768768598155),(1428,846772947549085830),(1429,134705946468527),(1430,7600878275629433888822),(1431,1121528814205788361),(1432,9298249001916980838525),(1433,1058471270650429582),(1434,1008911879848984609),(1435,1080949131982192752),(1436,16175112368),(1437,9298194954321929101383),(1438,7084252339176946802713),(1439,792729752087707787),(1440,6604722595743782789258),(1441,8929093428119875035250),(1442,788217906391654539),(1443,824246703410593945),(1444,6752296548333794738314),(1445,8265069165717538734161),(1446,936862533691826311),(1447,9298240006267967209642),(1448,9150675058121249792105),(1449,9150639029324163661929),(1450,564555066033151200969620537478),(1451,8412584591307564245134),(1452,1116991675178483832),(1453,129205234172079),(1454,1058442681200779430),(1455,72845492303137862524829848),(1456,62871780364736984255660168),(1457,8412584596255299461288),(1458,12617703571),(1459,1026944420635943057),(1460,129758144512175),(1461,124806650757288),(1462,1026921332368310440),(1463,1026919682631073959),(1464,8929151952371149840465),(1465,58034269170230913495998497),(1466,1121502422705234089),(1467,9150548930945954291766),(1468,13872496542763753201720),(1469,1026921331764297885),(1470,1058442130840756359),(1471,133603280740522),(1472,153824247165813226898073070772647151149090),(1473,131957100306544),(1474,87421443268753),(1475,9298240006267967250602),(1476,1085495068646301872),(1477,1040437628540108969),(1478,96768768688283),(1479,8486430102296889712670),(1480,1013428676367556761),(1481,1058472918978519209),(1482,1013416030842986649),(1483,124806986301610),(1484,139100369076378),(1485,1053941280395296874),(1486,103365838479507),(1487,1026919682631098536),(1488,792729753094529159),(1489,12987597822153831677984),(1490,16174686381),(1491,4543737650481146651058823999266847),(1492,16174817457),(1493,11437373169657520111647),(1494,869298093987979409),(1495,255041945144283802426570653710),(1496,720663361889624199),(1497,968367938397724810),(1498,1085463728873529489),(1499,9335079440223802351815),(1500,12322888959833724805134),(1501,11409891470),(1502,792729753027199111),(1503,1013416029702013070),(1504,7895593808851984695313),(1505,139103992930461),(1506,11806704430571753766944),(1507,963876435008823382),(1508,1067449880455520426),(1509,100616723710099),(1510,7896017208799139078230),(1511,1013406134097387665),(1512,963856642323038294),(1513,554655172496268449266531500182),(1514,69823362077430136337154134),(1515,932341891634380939),(1516,12323339334091253866510),(1517,8928940288138948984946),(1518,114363101986955),(1519,73753441172555982942978195),(1520,8412647653796840947847),(1521,8892294512816187367510),(1522,132506923409578),(1523,13624639658),(1524,963817603619627039),(1525,129204025663587),(1526,64684652625860011387723862),(1527,138554707198091),(1528,93698245062271110415310870),(1529,7896075754493575372886),(1530,96768768655375),(1531,792729753094307879),(1532,8782716688776668839248514517295126),(1533,7895994680903249608720),(1534,8966081495708430155833),(1535,64684652639370260715405398),(1536,1085473625216540847),(1537,1585329197751205905),(1538,1139543212715442352),(1539,1139543212178251952),(1540,1139543212648333488),(1541,8597218666330316988586),(1542,13873054991866326212664),(1543,1117027410715803808),(1544,138554707198038),(1545,129206173704365),(1546,8892380107599735521449),(1547,1058443230822129803),(1548,7895909072372920229905),(1549,138555110015096),(1550,11806461178467179749408),(1551,138554170064950),(1552,128655746375744),(1553,708159737625585710627062800398),(1554,851280396406726710),(1555,76171219020335033976479915),(1556,43221496398194943306489878),(1557,106394622638968621897539616),(1558,11611095182),(1559,133053121798198),(1560,9298023803246062305434),(1561,138555110080632),(1562,128657893859424),(1563,932341891634348167),(1564,188022327369750),(1565,3288653839),(1566,11812552870),(1567,1085468127255675049),(1568,12617924781),(1569,26296202859679909463449626),(1570,932341341543014539),(1571,11812552859),(1572,16242262141),(1573,11812397191),(1574,15772123290),(1575,76170997470223628762316954),(1576,129203757523079),(1577,96218610016391),(1578,15772041370),(1579,932341341542989959),(1580,1292624905967648790),(1581,1080977169931051089),(1582,8929188005362055463046),(1583,64684246680382504472526987),(1584,138550679789622),(1585,16913416426),(1586,26296534923593984359268377),(1587,1085495067505139857),(1588,96218878451854),(1589,1139533863711998048),(1590,35365286378642323902906374),(1591,133056612122702),(1592,1089970077414260843),(1593,9150404794861318774800),(1594,72846193301955953277927593),(1595,1116977929538027640),(1596,16242262245),(1597,960671696029296936800586317853),(1598,103365704106123),(1600,8670793969592901386374),(1601,34456821103982277768069126),(1602,1080951332146298992),(1603,131957099749488),(1604,138554573144176),(1605,133603280724122),(1606,7896057738446536679510),(1607,9150512902143969075257),(1608,810742502202245148),(1609,1080962878159519856),(1610,8265069192108703334433),(1611,9298244509318241558704),(1612,1396214294466838550),(1613,8486322025255373201542),(1614,1026919682966642856),(1615,534854175943384603354314457224),(1616,128657222688854),(1617,133056612188246),(1618,12322861933837510909966),(1619,8633945489401927565418),(1620,4888595568657767060404891605606545),(1621,9335151511563211907253),(1622,70730573009529115946352808),(1623,869298093987930257),(1624,9298167906338033598497),(1625,138554169868318),(1626,61357154665405053803905041),(1627,55616380669045303061651592),(1628,1058457524204880006),(1629,106114483224721),(1630,864774697848676383),(1631,711652310518341665),(1632,711654513232846881),(1633,106114483216529),(1634,9335079428127026675880),(1635,7895891089862395871265),(1636,810742502202146832),(1637,8486367031562886520896),(1638,9298122867041077305433),(1639,8634085138372831223839),(1640,8634085111984552419361),(1643,76171292834334577591214234),(1644,8929151952371149709393),(1645,138554707411056),(1646,129207784521867),(1647,9298244509318174482601),(1648,1089988767366897803),(1649,8634085138376321482785),(1650,1058446529491320979),(1651,8892357580805170086086),(1652,1067478468093370536),(1653,1445717609303105568),(1654,1053939631262097546),(1655,133055269429387),(1656,15680196381248863199246),(1657,864778000343957537),(1658,138553498427488),(1659,9297870667660967288857),(1660,1116998823144915064),(1661,1089977225380692082),(1663,100949475365900790123339790),(1664,188030850195478),(1665,76171182140359338062487722),(1666,8634040080387332194393),(1667,12953460905),(1668,1058446529558601897),(1669,133056612008000),(1670,100617327558790),(1671,6789226075724599992455),(1672,133056611680280),(1673,9298023790048297885727),(1674,62871263824369476659413128),(1675,968372336846889098),(1676,29319402960508515843784721),(1677,3579024152264481914897),(1678,65289927079803932852248712),(1679,8855364983771751915550),(1680,16174686353),(1681,16174686377),(1682,886434587192676242981432901662),(1683,67706967188404633487999009),(1684,96723215973969593341706272),(1685,8966144543903720997018),(1686,1085463728806281351),(1688,6752314571529672384650),(1689,59848285179029953738506375),(1690,9335147005212053856428),(1691,12617908394),(1692,824254950485975175),(1693,11812552846),(1694,12618036865013211848726),(1695,8560262142083443318919),(1696,4340945741489597362302450498011150),(1697,4665484102188652763256395961466894),(1698,3691789782859409328379071029248014),(1699,69519950035413760916914343),(1700,75264044855604722401665196),(1701,76473745659151227567866031),(1702,10551893412126692392977),(1703,1089968424253653008),(1704,1089958530595741810),(1705,1085491219214500000),(1706,8928940284290255675506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd439781e10255 0x1f340ce81af034a 0x4ae05880a9146e 0x13c0a48d510d21) (w 0x28c43cd45898332 0x1cbc0dd86f5125f 0x2c409587510b12 0x662058c0a9033a)) (q (w 0x1cbc0ca81491aaa 0x7040db87510dea 0x2a405887110356 0xa843cd40a9833a) (w 0x2a426a88128163 0x1bd426784448257 0x1c44095872f0366 0x52641080a91026))) (q (q (w 0x26240368d1519f5 0x58c4f684d107a6 0x1bd44108cc3114e 0x1d44388872f0366) (w 0x204c27e812b127e 0x4ae0a4819d0152 0x1e6a0a4c20f19f5 0x5260a4837f0536)) (q (w 0x57c39c4445833a 0x2f6c0858bee8b13 0x29ac3cd410b8256 0xdf41c0810b06be) (w 0x4ac08084451686 0x114132410b833a 0x2aa022c4fd1722 0x29841738135003e)))) (q (q (q (w 0x91c49981348157 0x12f425b80ab0422 0x42c44e8195008a 0x11145a1838106fa) (w 0x4ac0548813033a 0x6740588380808b 0x1cbc0d08d4e8157 0x9bc0558a6106ba)) (q (w 0xda40ce838106fa 0x2d0a022c0450ea2 0x4ac0ce80450292 0x2ae26a872e808b) (w 0x1f3405488130372 0x27b4058c6f5008a 0x2f6c497410b833a 0x1cba085c0b10216))) (q (q (w 0x42c3a881a316ce 0x1f3405488131042 0x2cfa058c0b1008a 0x6d4055410b8016) (w 0x1143e680b10e22 0x25d2022c0a91026 0x96c4d940a981e2 0x248a058c01d0157)) (q (w 0xa34614412b8846 0x18a405341498f9a 0x8b431c40a78d02 0x111646e848486bf) (w 0x12de62b80930405 0x18a616480d50681 0x1ce60b280d912a5 0xa2a44ecce10515))))) (q (q (q (q (w 0xbec5b68283182e 0xbf462b48a784b2 0x21f2491c2c90406 0x2b1c006492f84b6) (w 0x101a499c2591366 0x24846524885910a 0x1f1a49fc42509e6 0x15c450349418bb6)) (q (w 0x24644a949898abe 0x281e69185969377 0x282c2334a318a86 0x290e04d801c946f) (w 0x2d52535caf30335 0x2e7a59fc00d0012 0x725aac32d064a 0x2adc3354b919816))) (q (q (w 0x305e6a3828297df 0x17da614c9190039 0x17da291c5430a46 0x34fc4e04c7f864a) (w 0x1b5c049805a99a7 0x7266ac3e5145a 0x24c00e4ce18516 0x16d443d892a99fb)) (q (w 0x17e368805e9257 0x4da68ac6390039 0x23042704d2f81da 0x17d62fa83d49a7f) (w 0x101a6a3c9170039 0x15042cb4925924a 0x35460a088de9a9f 0x148a638cc711735)))) (q (q (q (w 0x35562c1800f0c12 0x241cc85c90a45 0x35544dc85831382 0x175c1ee841507ca) (w 0x17da20ac5d51486 0x5744d2854112ce 0x10542e58583041a 0x2460488bdc882b)) (q (w 0x160c20a86af1349 0x2cbc4d240918122 0x17262c58b90882b 0x31c2357c5831349) (w 0x15dc2e986090a46 0x132407045238ada 0x1332070caa5098a 0x8342338a2d07ca))) (q (q (w 0xb84192811f01c2 0x172c2fb82d905c6 0xe3c2a08cd30a46 0x10542bb80910d5e) (w 0x160c2e985d90bae 0xa3459c89a48123 0x223c21c8a9306de 0x3861a18441087a)) (q (w 0x384291c2171349 0x106c279869d0cca 0x10f4220888f0872 0x386048843d18d6) (w 0xcea291c4390a45 0x148c47d86d5173e 0x2692070c09101c2 0x38410985238872)))))) (q (q (q (q (q (w 0x8644d240e18122 0x386048843901c2 0x1274688832d18e1 0xdb433188b710e2) (w 0x1abe1808d0b1946 0xd0c0e2828d118d 0x202c47d86ef1672 0x110421e85230f8a)) (q (w 0x2a1a048c0910836 0x96c3c54523853e 0x1bbe04887591332 0x24437785d318dd) (w 0x1e2e26485648123 0x234e07881a911a5 0x2f12516c2a30039 0xa431c4a8784b6))) (q (q (w 0x31ae64787bc97bb 0x31c625080f30909 0x1d0a6aac2990b09 0x2fee0d181b917f6) (w 0x134c4008a510fed 0xf5c14189c517c6 0xd0416d80df099a 0x196c48f807102d2)) (q (w 0x1f943df8bfb06de 0x254457815b0136 0x2544578961011e 0x2f341414bfb811e) (w 0xf8c6514d57813a 0x2c06f8d57099a 0xcfc1a082db000e 0x18c43a181890282)))) (q (q (q (w 0x1c43df836f0cb6 0x29f457583809aaf 0x2ff2575c25b0552 0x2a1c00e4d598bbe) (w 0x2bfe2c78afe9ab7 0x13326aec4f30fed 0x2a6c3b44d5f87c6 0x2f8c14189470a4a)) (q (w 0x30643df4a9b84b6 0x1c2260cc34b06a6 0x6cc3df87f714ae 0x2d8a6b0c1b90376) (w 0x75c45749499292 0x1fdc3a18a011582 0x6745e389f083af 0x1d0c47f878c978f))) (q (q (w 0xdfc1a78725033e 0xacc1c083270e12 0x67465d8bc70ed2 0x22bc04180b49ac7) (w 0x358c0af815b00da 0x67c3fb87430986 0x92c3928709036e 0xdfc1c0834f064e)) (q (w 0x2f1c3b482b315da 0x1c22041c19d1976 0x6d40de81a303ae 0x1e3205ac0830f7e) (w 0x75e05a8725179e 0x1efc0eb8be90e85 0xd4c49941d78106 0x100408388af1652))))) (q (q (q (q (w 0x740a680890326 0x70c0d887090e86 0x2d439281d70fee 0x6743fd80830f7e) (w 0x2d65f9801c8107 0x7143df81bb0e4a 0x20c3fb8cc70dd6 0x41c0a681948327)) (q (w 0x2d43df41d7833a 0x1bac0eb8743035a 0x29cc3c640b58106 0x2d439281a10e86) (w 0x2d604186eb033a 0x1d0c0a68bb10399 0x1c240d981a70e4a 0x20c375819d016a))) (q (q (w 0x17640c640b58326 0x75e0a6833e831b 0x6cc0d387250e86 0xcac1918709193a) (w 0x91404186eb0ff6 0x92e0ce837f06fa 0x6744808a77115d 0x2f4419f4323816a)) (q (w 0xc8c3a181a10e4a 0x1bac3fd8331193a 0x9140c680b50106 0x92c0ce837f06fa) (w 0x65403581208497 0x1c940d38bd10e86 0x92c1908d610e12 0x20c375819d06fa)))) (q (q (q (w 0x2e52035c18d016a 0x1da40d9870911e2 0xd3c60c834d0e4a 0x64c04186eb00d6) (w 0x2d6590875c80d7 0x1ac3df81ad1781 0x22d2035c0830dd6 0x622041c039021a)) (q (w 0xd5c646419390be 0x3b623d80ec8497 0xc8e1c783cb1a5d 0xcc613089a118bd) (w 0x9441a6829b14f9 0xd2c1a687688797 0x11ee2fd88068803 0x130e13a827316b5))) (q (q (w 0x1ac2698af50fed 0x22d606f82ce90bf 0x293a576c4d31821 0x2c862708a4f897a) (w 0x7543fb8ad10dd5 0x2fb2568c06b03b2 0x180c2f74b958642 0x18625e0c53515ee)) (q (w 0x1b34332836d05a6 0xa5c148850f0bde 0x25142a7851e8523 0xdc432d866110a2) (w 0x174c40285350522 0x1ac3b387f90186 0x279c0b942979006 0xa5c3ff454f8a6a))))))) (q (q (q (q (q (q (w 0x2fac57b42978ffa 0x21444a282910a3e 0x25cc32d86610a6a 0x30c14b825b178a) (w 0x1ac3fe82f105ea 0x153a061c7f90ece 0x15fc5e2897304a2 0x201c543836d0686)) (q (w 0x1b1454387ff0bf6 0x1ac06188cd0cb6 0x200c2ed8d590ffa 0x30e3df878d0f4e) (w 0x2f9a148c7590abd 0xa1c11e876906aa 0x96c3ac85650c72 0x294457687f6852f))) (q (q (w 0x15941eb829700e2 0x96c14885750eb2 0x239c2cd878d1946 0x1d644fe4297923e) (w 0xa5c3f2878d04b6 0x30442cd8ca311ce 0x2c2465042978b36 0x1f9420d86eb011a)) (q (w 0x1fdc57a84f31806 0xa5c349878d00d6 0x30c2cd8aed0186 0xbc412d8958852f) (w 0x328a2a7c8cd1946 0xa5c035865b150e 0x1e343df80c30b36 0x186603886388aeb)))) (q (q (q (w 0x2e343a1823d0312 0x1da4370814102c6 0x96c1ac8355057e 0x2334651854f05e2) (w 0x1e9c03585750c62 0xa5c061859b0f1a 0xbc61188c56852f 0x30c2cd82971821)) (q (w 0x2dd40b18d2a8187 0x23f456842978ff6 0x2a1440281d10e12 0x2b844b44297852e) (w 0x153e1be837f11ca 0x15d614d85c107cd 0x15d41bd83cb112d 0xc9c1bd4575900e))) (q (q (w 0x153c0f885750542 0xa5c2fd80a3100e 0x5a427687ff0afe 0x201458a89968aeb) (w 0x233469586c50652 0xbac46a82f50282 0xdec3a181e70602 0x1ac1538bad015a)) (q (w 0x176c3fe87fb0f4e 0x30c650878d1006 0xc0427b432989da 0xa845ba837b100a) (w 0x56469545c180d6 0x1c945f987090b82 0xca4375842f0aea 0x176c3fe87fb0f4e))))) (q (q (q (q (w 0x30c650878d1006 0x15d61a8847a8653 0xca606187ff0652 0x170606185750ffd) (w 0x1a6440285b710ed 0x1c242ed87fd0afe 0x7ac17585fb100e 0x30c19487f703b2)) (q (w 0x1e9c3ff8ca11006 0xca665088030ba6 0x1704194854f08f5 0x30c3c6857f0ffe) (w 0xcec4788b8c8653 0x34d45a785af0dc2 0xca41e5825b0afe 0x262a2a7c0c30f1a))) (q (q (w 0xd442008b4f1726 0x1d0a2e0c3cb04b6 0x153c60846998312 0x63c5ea828a90ef) (w 0x59c45748e582be 0x218c4b086390462 0x300c3fb48fd84b6 0x62431884d30d26)) (q (w 0x1d0c0a0806b00e2 0x1bac4b088e511fa 0x2ffc4318a7d054e 0x1e2a472c25b0676) (w 0x218c43b88e51316 0xca412d854f0b82 0x30e3c6857f0186 0x161460885670981)))) (q (q (q (w 0x18d43f28945084e 0x1d0c457818918ae 0x2a7c0a0804f058e 0xcec4b086eb13e6) (w 0x23c4153876910c6 0xa0c038828d0542 0x1ac12d86390796 0xca6061821d0f1a)) (q (w 0x1f942fd885f100d 0xce406d88af18ae 0x1ffc061821d0f1a 0x18c4349804f0652) (w 0x1d0c0a080710312 0x30343fe454f80d6 0x328c40385db02e6 0xc046a488050bf6))) (q (q (w 0xcec128827b06f6 0x62431988610a9e 0x15fc3fd806b00e2 0x50419487ff0f1a) (w 0x268c366454f8e86 0xc045ca85ef05d6 0x14d45cf82a106f6 0x5cc40285b70b8e)) (q (w 0x15fc3fd806b0ba6 0xca42ed87fd0e86 0x11ec3c6833b04a2 0xa022e0c3290ffe) (w 0xce406d82c714da 0x8743c687fb0b82 0x328c2a781410186 0x1ff2140c1630652)))))) (q (q (q (q (q (w 0x1e343d385db052e 0xc7214bc3291946 0xc045ca870917ea 0x1ac69582a106f6) (w 0x30c10e87fb0f4e 0xcfc128833d057e 0xa5c3a1878d0502 0x115c5ba8b9e8503)) (q (w 0xa5e128817305be 0x15d419482811945 0x5ca140c3290ffe 0x1f92194c2150b96) (w 0xa6437586a310be 0x8740358371051a 0x17ec40387bf0186 0x2f322a7c78d0502))) (q (q (w 0x1bac35183e706aa 0x1f9426987f71806 0x21842f785b710be 0x15fc035854f0cbe) (w 0x17ec40380c3043a 0x328c2ed87fd0a6a 0xb5a2a7c78d0a9a 0x1a7434a866510c2)) (q (w 0x1d9c3fc85350a9e 0x17f42fd87bf00d6 0x153465185db0ffa 0x2ff42fe89730502) (w 0xb5e140854d1946 0xa0c2bf8759170d 0x1ffc061821d04b6 0x218a2a7c78d05ae)))) (q (q (q (w 0x157c2b2860d0992 0x1e342a7875904b6 0x25922a7c2d70ffe 0x201c608859b1782) (w 0x1c945fd87428aeb 0x5040ba83430312 0x1c403586e10676 0x96c141828d0c72)) (q (w 0x1c945fd8d5682eb 0x1ac1a1835b013e 0xa0c14686390502 0x1ffc061821d04b6) (w 0xaf22e0c78d05ae 0x22bc10886a396fa 0x218c4b0866b009e 0x5d42d78abf0b82))) (q (q (w 0xa3431c857f0aea 0x30c10e825b0506 0x218432d8631100a 0x2a1c33089450cbe) (w 0xb5c3ff854f11ce 0x1ac3c682810f7e 0x84410a86a282eb 0x2584335804f115e)) (q (w 0x18e4140857f10c6 0x30c10e825b0506 0x15d63c682d70ffe 0x22bc351c0950e85) (w 0x1b840a0804f0312 0x87431c8071013e 0x2a1c32d86310186 0xb5c3ff854f11ce))))) (q (q (q (q (w 0x1ac3c682810f7e 0x56c34c485f8aea 0x1704370806b0282 0x1ff42ed857510be) (w 0x157c5c3856715ee 0x1984318894502ea 0x20144738a870cb6 0xa0c038828d0a9e)) (q (w 0xb5c3ff825b0c72 0x30c10e82810f7e 0x30e035857f0f1a 0x5d61aa89f30c1d) (w 0x2a42140c25b1331 0xa0465142d785ca 0xfea172c0c31002 0x28421fdc5931792))) (q (q (w 0x1ac3df88e710ca 0x77c05a454f8bd2 0x77e1728c10816b 0x96c608856d02e9) (w 0x77c10d898b1536 0x77e3c680c31002 0x189c45786b50d45 0x13d42db869d01ba)) (q (w 0x1ac3fb8b1510de 0xb960388709100a 0x2c6c2cb841b09f6 0xc041bf80370512) (w 0xdec11f824d064e 0x1da43c68351056a 0x30c40081df0f4e 0x1706291878c8aeb)))) (q (q (q (w 0x1a66061880106a2 0x15b4351c4c71255 0xb1c2e38b990982 0x200401b86990aea) (w 0x34aa2bac1df0186 0x1a6610882c70d46 0x250c212813705c9 0x26943fb80ed03ea)) (q (w 0x1bac3f284d309be 0x21400f80950132 0x9644578af3177a 0x1a643b48be314fa) (w 0x1fec30780dd0ada 0x2f8c3048c0481bb 0x1e9c47380dd0b8e 0x20042ba81df0ff6))) (q (q (w 0x3760ef85d30186 0x6240c580fb0285 0x106c2708d5c81f7 0x22dc30685951552) (w 0x174c473836d0cc6 0x1efc0ef87fb00d6 0xd545f183430aea 0x1e3406e80c31002)) (q (w 0x3741ac85c081bb 0x2c1a06ec0c31002 0x14fc605814384b6 0x37440388f10802) (w 0xb9600e80c31002 0x172200c0dd08f5 0x153c1de821f0b7e 0x18bc2e989730a92)))))))) (q (q (q (q (q (q (q (w 0x197427f814110a2 0xb442af86e10cb6 0x162c4e2836f0dd6 0x305c14682ab17c6) (w 0x1f543b387f90ffa 0x77c2cd87a700d6 0x30c40080dd100e 0xb943df83430a66)) (q (w 0x7420087ff04b6 0x77c2ed824b0e4a 0x174152879680bb 0x7420087ff04b6) (w 0x1e3202ec0c31002 0x201c2fd87ff16b6 0xcea10fc05d01ba 0x2f8c16381438286))) (q (q (w 0x77c02e821f003a 0x30c40080dd100e 0x18e4017899080bb 0x62434380710fca) (w 0x5940b38743115e 0x1b840a0806b02c6 0x196c23d86310ffe 0x374035834306de)) (q (w 0x77c5f182c7051a 0xaa43df82ab0dd6 0xb1c0a180c31002 0x77c061880117c6) (w 0x1ae3c680dd100e 0xd9a0a1cc2707f5 0x22bc575834102a2 0x89c05782111122)))) (q (q (q (w 0x1fec2ed89bf182e 0x164c2b88b5b0b2e 0x50c12d82870506 0x1ac0ef80dd00ba) (w 0x87e3c680c31002 0x42c529815b0139 0x16bc4c9410b850e 0x87c08586e11122)) (q (w 0x96c1418287004e 0x77c06e805d0286 0x1e3403580c31002 0x10341d488ae843f) (w 0xa1c0138597127a 0x1740a1825b0506 0x30c40081df01ba 0x17610f878d00d6))) (q (q (w 0x1ae1ab835314dd 0x3182061c5fd0f69 0x1e5206ec7b109a6 0x1c7452a892912be) (w 0x6ec3d087b30e06 0x1b8c0e2842f0382 0x13c420d819d0092 0x29f43c2404989de)) (q (w 0x5cc1f3860f04da 0x1a5443085ed0b6e 0x2cb20a1c7b30a6a 0x1ecc0a184ef0092) (w 0x125424c866e8093 0x77e03b89248287 0x142eb85d31419 0x30c3d8421f800e))))) (q (q (q (q (w 0x196c3628a228497 0x11b42cf8aae85cb 0x19ba1dec6850906 0x1ec21fdc421083e) (w 0x176c12544018bfa 0x1b8401589d48497 0x91464e441f8c72 0x2bca210c37f06fa)) (q (w 0x10642ac838b074a 0x121c1cf87a5082e 0x183c278869311ba 0x6742ed85a90f5e) (w 0x3bc3d682c70842 0x1ea424e802d1436 0x1744ea8025177e 0x1c0c1a8833d1a2e))) (q (q (w 0x30041f3438b9626 0xaea217c2150662 0x183c217841f0ada 0x26d4167898315fa) (w 0x35c50d838b1a2e 0x286c38d8351067a 0x7560e881d50322 0x75415dcc2f0f71)) (q (w 0x1e9433c84188717 0x1ebc243839f0736 0xe2c2cd85db12ea 0x1ee4278869311ba) (w 0x6440ce80ef03aa 0x1c0c0ec87a9095a 0xfd431b419183a2 0x7562ee8119022a)))) (q (q (q (w 0x9641fa85db1271 0x10be284892a8717 0x18dc06c80c30ba6 0x1ec40ea8b2913aa) (w 0x246404d838b083e 0x92415e447b926a 0x309469544958b1e 0x1eb406e82a503ee)) (q (w 0x1ea446587b881bb 0x3743d98ad30ad2 0x174c3db8b7700be 0x125457487af0186) (w 0x1eb420f81910f62 0x1b8c14687031232 0x9a404d81970166 0xb45798b4d18ae))) (q (q (w 0x24644e88119020e 0x9242a540c3800a 0x3762ea85310b1e 0xa2a061c1630185) (w 0x64604d887d0a5e 0x2892061c0c308f5 0x107c4a9447b8a4e 0x2c0ae8a0b0336)) (q (w 0xe2c48a44958186 0x125624a8637126a 0x121c19e83730d1d 0x254c5bb805f0b62) (w 0x1c0028a0d043e 0x1ebc1cf805d0f42 0x143d2841f0496 0xa3402e80ef033a)))))) (q (q (q (q (q (w 0x2efc0e9811915e6 0x125406181970336 0x39e1cf80e6843f 0x24c210fc163043d) (w 0x92e10f8095011e 0x10021b9c6e11355 0x190415d44018dc2 0xaee4a9825b09a6)) (q (w 0x119406f84010f69 0x11944a942bb8576 0x18dc12582ba8803 0x30c10f808f012a) (w 0x13342388a36843f 0x2ee41eb807102c6 0x11fc2cd891f080a 0x1a4c279424b873e))) (q (q (w 0x1b8c212824b0577 0x12b43d78703039e 0x1ea406187a50116 0xdba045c19d043e) (w 0xd543ca87a11592 0x218c55f8a1b0686 0x17e43d887b904b6 0x58c2ea859b0bfa)) (q (w 0x92c3d7869d0cca 0x67404584f50d26 0x1e9410f87a9084a 0x1ce4506408b8186) (w 0x58c48583f5083e 0x22c3718089039f 0x22e23f859b0186 0x240453988b31465)))) (q (q (q (w 0x7040dd87030e3a 0xdca125c21f0f52 0x190c0ca88b313aa 0x22c0618935032e) (w 0x73e04a81ce8117 0x11fc2cd80c30116 0x65408a88b28117 0x22c02e8935032e)) (q (w 0xdcc04a89e086e7 0x242a1b9c08b00ba 0x254045805d0232 0x32941eb89a6883f) (w 0x1b8c2798693123e 0x66c038878f0112 0x24d41fa81d50c6e 0x1741b9819d083e))) (q (q (w 0x30c3d2859b0116 0x1002045c21f0f52 0x2c0ad864104b6 0x75604580c30f6a) (w 0x2e40e4838d00d9 0x89c011802b0a92 0x96414485970c6e 0x1ecc6348bb50556)) (q (w 0x1e3c21284230dc6 0x1ea406187a50836 0x1ed42e985db043e 0x18da0e4c1d50116) (w 0x75448a890b012a 0x67412588f883ab 0x58c0ea80ef143a 0x174c47587a90392))))) (q (q (q (q (w 0x1ebc1cf821f0bba 0x30c3d287b50bb6 0x278a045c08b12ea 0xa5418640c38892) (w 0x7261b7836d051e 0x1a244b081670d3d 0x96459b41d5845a 0x756116868903aa)) (q (w 0x7541aa83591925 0x177c66d41d5844a 0xbf41a041d583aa 0x5440aa869e843f) (w 0x177c2f2889c8497 0xa3e12c800b03aa 0xa0c55e826f1925 0xbe417f429585c2))) (q (q (w 0x20ec4888c8685f3 0xdce643883a861b 0x1d3c3f781ad175d 0x25404c814107ae) (w 0x96c431856500e2 0x262c41583730c72 0x20cc5338a5c8803 0xdbc32d85fd123e)) (q (w 0x1c404a874f035a 0xd0c1998c570516 0xa3415186f30802 0xc364c5883b061a) (w 0xa0c139855f06e5 0x20041868c9304a2 0x177c2f1898b0bca 0xb2434f82c303aa)))) (q (q (q (w 0xa3e0c687cb051e 0xa3c17f829505f1 0x96c5c141d583aa 0x1e720eac1d5051f) (w 0x44c08b869f190a 0x21541b6411383aa 0x34e4027869e852b 0xdba17cc1d50516)) (q (w 0xd2c3e581a310aa 0x26c45298b3f051a 0x5043a78343103a 0x1a7c125804f0e5a) (w 0xd0417c8225045a 0x75431480ef0226 0x1d3c0d688a28227 0x29b404786f30f96))) (q (q (w 0x34c4038807f051a 0xb0c17d828b0506 0x3bc40e83430226 0x34c2089c1d50c52) (w 0xcfc17d828b009e 0xa3c0ea81130676 0x1cac0d187c88227 0x1f3c0d1873083ab)) (q (w 0x1d4402286ba8497 0x32f43e0428f8f6a 0xbee284833c85f3 0x14c2186c5d30b52) (w 0xa944a34373875e 0x13042ab85368803 0x176c2d385af0a0a 0x11c622f86ee883f))))))) (q (q (q (q (q (q (w 0x1b224ac5e11005 0x12e05e80bf0096 0x2ec05c803f03e5 0x134c26f89a500da) (w 0x2ee4428584807f 0x4ea054c47f0151 0x248427a40bd8076 0x12660ed8af883e7)) (q (w 0xa3a256c60d12c1 0x234444a44e18136 0xd6c0eb45278612 0x15265a8858683af) (w 0x10822a7c16311fd 0xc722b4c37d05b2 0x275a2bac3070352 0x4e609a813907a6))) (q (q (w 0x29da1e9c1510301 0xe74133425f84be 0x3fc46c86ba84cf 0x169e4bd84cc873b) (w 0x14322dfc6051189 0xa7c36a450d835a 0xb0c61f82830b83 0x1d140d482f88c53)) (q (w 0x1c4217ccb1d0e16 0x1e62317c7150bf2 0x2d2c40841138226 0x109c204465d98b6) (w 0x8fc4b38b9e8cf3 0x14c42ab8ae88d0b 0x168c114853f128e 0x155e07a84868a7f)))) (q (q (q (w 0x9242a345a3893a 0x22b406a81988a8f 0xd445f346898136 0x1a7e42689a48d33) (w 0x2d5c16f833d0992 0xf2c12d81730512 0x8b400e46b586a2 0x1bbe5ce801c8dd7)) (q (w 0x1c3a379c2590039 0x68c0da874d168e 0x12e405e4703833a 0x27cc656431f863e) (w 0xf9c1568ced0566 0x2702156c3510572 0x59434883e78132 0x252c1cc82e9067a))) (q (q (w 0x346c58142e98b9a 0x5040b186f50e13 0x204c554833d0556 0x269426986091296) (w 0x318c63c84790a12 0x27ca284c04518de 0x173421982e90dae 0x31e4284847909b6)) (q (w 0xa9453042e998c6 0x18242918aa908f3 0x172c284c9a500f6 0xba66318c7905d2) (w 0x165a291c3371719 0x10cc2e6c57708f2 0x26942a084d7082a 0x15042e68a28882b))))) (q (q (q (q (w 0xe7c2d187b48b9b 0x20b42ec896f1a22 0x2f1412885d516aa 0x1a4c180866511ba) (w 0x181427985f70d3a 0x105463785cd0836 0x6f463c89a50a82 0x134c40984df0e5e)) (q (w 0x105663180371a16 0xc941cf88991a21 0x17dc4b7882d064b 0x106c30285d50122) (w 0x134c40980371a16 0x15042ec87b50b96 0x168e6318c79134a 0x20b44b784250649))) (q (q (w 0x342c2ea80910bee 0x172c2698813006e 0x26942a085d90f6a 0x216a192cc6318f2) (w 0x2e8c688869d060e 0x1bd419284930972 0x168c2cb828d0556 0x136c41a85d90f6a)) (q (w 0x6f463c89a50a82 0x134c40984df0e5e 0xc9663180371a16 0x318c19285090829) (w 0x264506432598f2 0x31bc21c8886882b 0x3fc0388077090e 0x1bd43da8b03051e)))) (q (q (q (w 0x31e44d285e70a7a 0x1a4c46e869d0c4e 0x2104651849b09e2 0x318c2698813064a) (w 0x11e46034509808a 0x1c2223cc35506b2 0xb3c19e814102c6 0x1bd463783eb154a)) (q (w 0x9642cb84470866 0x298433582a50a8a 0x204c26b89a509b6 0x11e429d804509a6) (w 0x14f6631832518f2 0x260425380a90ca1 0xb7460080bd1a22 0x131c19e89b5057e))) (q (q (w 0x2c0c28483ad0922 0x204c4d283251082 0x31e423c804509a6 0x2a629e87b518c6) (w 0x2bcc0548955039d 0x16fc55286911336 0x31e423c8a7d04b2 0xf9c10140a998c6)) (q (w 0x13241f5833d058a 0x136c53e82590152 0x318c63c8479134a 0x118c4d740a98a7a) (w 0x1c4402e820d074e 0x129c24d8cd519a6 0x13cc5d18cd90926 0xc241b88663116e)))))) (q (q (q (q (q (w 0x162c1d28d0b00de 0x2a414682a90556 0x210441a87b50a7a 0x204c26f89a509b6) (w 0xc9429d804509a6 0x318c63c84790c1e 0x343c388406f85d2 0xdc45b68a230602)) (q (w 0x14ec14682a5074a 0xba463c84790c1e 0x52c116818d1a16 0x218434e86650bc6) (w 0x25d424d84f10d2a 0xc94420806f05da 0x11463184d31026 0x31bc66c8bb88153))) (q (q (w 0xa240388099010a 0x13c4349891f0152 0x25d4416822d0936 0x1bc17685e30296) (w 0x21042698813008a 0x2b0a037cc63064a 0x305422140a9842a 0x31e425f8090839f)) (q (w 0x2e8a048cc63006e 0xa3c24d86310d26 0x204a174c813008a 0xc962698ba30936) (w 0x721d2c1670d21 0xb5c1bd406f80de 0x31ba1f3c3511a96 0x106c2118085082e)))) (q (q (q (w 0x20ec56984f70dea 0x15e2221c04500de 0x110a23cc9d90152 0x2aac30744438616) (w 0x7d225fc2d71522 0x298409b82271a66 0xd441aa835902fa 0xec255810f097e)) (q (w 0x137c40984430e22 0x31e44b7897309a6 0x7423c8183000e 0xeb4631806f071a) (w 0x5f64b282ed00ba 0x2834221c14107b5 0x1c00284030846 0x1ec35785f689ef))) (q (q (w 0xcf4563834306a2 0x106420d83cd0992 0x2641d584171106 0x11441d84f718de) (w 0xe3c269881301fe 0xb3c63c817d08fe 0xe3400e84791602 0xbb40038c6300de)) (q (w 0x13dc1da8c6e8a13 0xba440983cd00e2 0x179c269823106e6 0x11fc07f85091082) (w 0x86c176801d02fa 0x1bc41d883518c6 0x5f60c18007008a 0x28e4416855314c5))))) (q (q (q (q (w 0xec018839b075e 0x624388822d00e2 0x50407780f3003a 0x31bc506842309ee) (w 0x1c002806f1076 0x189c26988130936 0xc9434988510d3a 0x1ed42ec88411946)) (q (w 0x318c41a804502fa 0xa3420d854881e7 0x26414484170bc6 0x3cc1d5801d045a) (w 0x318c1928697128a 0x114037883b106a 0x1ed42ec88411946 0x5f43da85e502fa))) (q (q (w 0x25c2f28a0c81e7 0x1c00281170336 0x854167417d82c6 0x1c002864904c2) (w 0x1ad421b89c285d3 0x2f6c5a6802b09be 0x25540cd8197141a 0x5f406282e9012a)) (q (w 0xe3c079875102c6 0x140378c7918c6 0xba406240f3800e 0x26920bec00702c6) (w 0x3ce6318c7901e6 0x1e21b9c1650749 0x134c40985e30bb2 0xdcc0378c6307ea)))) (q (q (q (w 0x20b21d2c01d01e6 0x5c0a143af873e 0x1014241848907b2 0xe7c349891f11ba) (w 0x300a00bc42315ea 0x23437a82991212 0xd0c00b8c6f0c26 0x115406f84c5067a)) (q (w 0x20d440f87df0ef2 0xdcc022806f1076 0xe9434880c1003a 0x318c269881301e6) (w 0x10200bc82d1946 0xa6437a808d0876 0x29841b7806d051a 0xcf45cc834306b2))) (q (q (w 0x2c041518c9c8083 0x31a423c887d007e 0x1bd42ec8b85011a 0x300c4208b190836) (w 0x31e41928ba309e6 0x114037883b106a 0x204c26d8691003a 0x254c6518c6309a6)) (q (w 0xdcc1d28d0b002e 0x10c38840c181e6 0x48c180830714c2 0x2c0c0388a83158e) (w 0x34448987b5051e 0xafc4ea82c9058a 0x199431386570082 0x254c26680c10d3a))))))))) (q (q (q (q (q (q (q (q (w 0x114037883b002e 0x3cc1d2869106e6 0x137c63c89a509b6 0x746858ca318c6) (w 0xdb41a1860e802f 0x1a7443a86650b6e 0x2104192849b0612 0x178c2ea87b508f2)) (q (w 0x1bc41a8ca3002e 0x134c40984db008a 0x2e8a00bcd0b18c6 0x2d4425385f310d6) (w 0x25cc4ba8d111302 0x254c1d389af12de 0x5c23f84630bc2 0x136c4d284d31026))) (q (q (w 0x20ec41a8c7918c6 0x1a441b9804500de 0xcf200bc0f3074a 0x1061a88a1b052e) (w 0x3cc1b9801d002e 0x5e0378c7918c6 0x203a037c4d318c5 0x318c41984d315ea)) (q (w 0x30634e80170bfa 0x106c2128c670de1 0x5c2fe854309e6 0x134c40740f38d3a) (w 0x2e6c06080f3052f 0x30600b85fd18c6 0x3ce33b8af51065 0x15042cc82b10de1)))) (q (q (q (w 0x13cc419841b084a 0x3cc4d2860915ea 0x318c1ac84d3101e 0x1a7400b85fd18f2) (w 0x1c3c2498c7e81e7 0x15044078a0509e2 0x172c19484d3134a 0x318c07980c106aa)) (q (w 0x1a7400b85fd18f2 0x3ce24d84f08183 0x17f463184d3101e 0xaac2cb42b1802e) (w 0x20dc34e82b0864b 0x30600b85fd0182 0x22f45dc85d51059 0x66a194c6bb0c6a))) (q (q (w 0x58c5814097812e 0xd4468587030346 0x17f4631835b0e56 0xe3c4d243a5802e) (w 0x134c3ab880e876b 0x58c04b8a0c87b3 0x31c42428b0301de 0x328c68289e50b3e)) (q (w 0x25e68880170bfa 0x2832081c2c90205 0xbfc19a83331246 0xc6c0818209021a) (w 0x96444e44f7844a 0x89418d810309ee 0x17f41ac8b9b003a 0x17946318355002e))))) (q (q (q (q (w 0x178c1d78c6e8207 0x3bc58181631232 0x2374241848518e2 0x233c1b6859f0cb6) (w 0x40c6888d050622 0xd0c1d285e51946 0x20dc63183511a16 0x7400b85fd0bb2)) (q (w 0x12142698b168207 0x328c63280f50b4a 0xdb432d88dd024e 0x6d408187b1060e) (w 0x5c2fe835b0e56 0x318c1a88d0b0686 0xf6441b41278bae 0xd0c00b85fd024e))) (q (q (w 0x49e63183511a16 0x134c40781bd1569 0x1cac1a88d0b0686 0x5c2fe8c6306b6) (w 0xd4468588370612 0x17f408187b118c6 0xe7c0884225802e 0x2d82088cc6f12a6)) (q (w 0x136c03689a50876 0x1bc41fa803d0222 0xdbc14682990a46 0x1a74349866511ba) (w 0xd44685835b0686 0x40c1aa83591736 0x1c3c11285d71946 0x20cc6318c79024e)))) (q (q (q (w 0x6f427880170bfa 0xd44685835b0e56 0x20b463180170bfa 0x301a036c2250baa) (w 0x2e6c63c806d054a 0x5c2fe835506b2 0x318c14b801d18c6 0x13ca036c0170bfa)) (q (w 0x22dc07d866f0856 0xdb432d86630c62 0x44618484a50946 0x20cc04884250651) (w 0x328c07f88a30532 0x203c08888370bae 0x1dcc40c86f100de 0xd4468583430fb6))) (q (q (w 0x1ec4631835b0e56 0x17f4093870f0206 0x50a048c06d002e 0x193c41989270852) (w 0x1f6c3b988190836 0xdb418184f30223 0x228c318865b0d26 0x175c65180ff0d76)) (q (w 0x2e6c1a88d0b0686 0x1ec4631835506b2 0x17f4407806d0206 0xe9c6544143802e) (w 0xe6420d87ed1066 0x13cc1f6841d0852 0x22dc07d866f076a 0x17432d86630c62)))))) (q (q (q (q (q (w 0x126c25284a306da 0x203c0a188370612 0x1f6c3b9881918f2 0x1cac1a88d0b0686) (w 0x124c08187b106b6 0xd645cd82a300da 0x318c1aa80170bfa 0x1c3c63c8c631642)) (q (w 0x24400b85fd024e 0x20dc24d8ca28123 0x5c2fe85d50bc2 0x1314248414380da) (w 0x2ecc1da8bb7044b 0x1ec2fb43298bce 0x50c194807b865a 0x92419b825913d6))) (q (q (w 0x2e6c63c87ed1366 0x40c631835506b2 0x5c2fe81270e1e 0x1ea0a1c06d0926) (w 0xd541ac8b9b0492 0x124c093870f18c6 0x17f4048807100da 0x11344d2407b802e)) (q (w 0x22dc1248af51066 0x20dc184836d0cc6 0x342c1a18c7900f6 0xa8c08187b106a2) (w 0x1c40a180770de2 0x17f41ac8b9b0122 0xa5c6318355002e 0x1ee00b85fd18c6)))) (q (q (q (w 0x66c43681070411 0x2ee414c80a68123 0x1754603882d1066 0x318c1a88d0b18f2) (w 0x328c63780170bfa 0x20dc196813b0066 0x328c212827b0936 0x37c231880f0682)) (q (w 0x1bc439c8a0101a6 0x2243618c6f12a6 0x24403880950136 0x1ec581816307ea) (w 0x318c1aa83591736 0x17f4093870f0206 0xce0368493002e 0x6e44078b210de1))) (q (q (w 0x72036c72b037a 0x49c387806d0066 0x318c1a8835b1a16 0xce00b85fd18f2) (w 0x1b604a81170335 0xc4443c407b82c6 0x5c2fe8d111a0a 0x328c0b18b030282)) (q (w 0x24418a8d0e8123 0x8b42f285d9106e 0x59436182150e32 0x17f4019833d02ce) (w 0xc6c17f40a7802e 0x2692069c10d0456 0x2a4406784db063e 0x34c5cd8ce91136))))) (q (q (q (q (w 0x1b0c0ac833b021a 0x34e19e816702ca 0x17642f28091106d 0xcc05380d3067a) (w 0x318c63c80170bfa 0x34e2ec8836814f 0x115c2f284151a59 0xcfc674826d04c2)) (q (w 0x2a4400282c918f2 0x40e63180330586 0x20dc08185e50121 0x176405380170bfa) (w 0x40e2ec81028123 0x45e01982731a6d 0xe6c1cf896b0fd9 0x17ac28e89a50992))) (q (q (w 0x17f463c8c630b3a 0x11dc09e4127802e 0x93c15b81f50106 0xe409385ed0a66) (w 0x20b408b8b9b08ae 0x218435385e305fa 0xce408682c906d2 0x20dc26f8ca30206)) (q (w 0x24418085d91522 0x29c16180170bfa 0xac201ccc630066 0x176441b80390d2a) (w 0xe665180170bfa 0x106c37880350171 0x13d414680a500e2 0x18cc34a83710312)))) (q (q (q (w 0x1bac01840838cbe 0xec313818900e2 0x120c4d2869d0736 0x235c2f8859f0562) (w 0x2a4413b808310c2 0x17f463c8c63106e 0x4340028033002e 0x17f440780390bb2)) (q (w 0x50404882c3002e 0x137c65180a70206 0x318c269818318c6 0x203c24d80d28073) (w 0x5c2fe803900de 0x58c58185e51946 0x317201cc0a70206 0xe436181670bca))) (q (q (w 0x5c2fe80a70592 0x134c66740398066 0xe40ce8a851606 0x17f4631818d1a16) (w 0x1a1a01cc033002e 0x11e2037c29912fe 0x318c26d80390afe 0x246042801c8107)) (q (w 0x19dc2238d21007e 0xda401980831066 0x58c0b281670d86 0x17f426b8c7909b6) (w 0x20e6318609002e 0x1fb41d58ce708f1 0xe404186f11a36 0x5940b386c30282))))))) (q (q (q (q (q (q (w 0x2c0c0ac872b0346 0x31e44d284db02c6 0x134c40784c909ae 0x20e00b85fd18c6) (w 0xeac0438435082d 0x1741d68956810f 0x3bc07880ff0e1e 0x17d409d40a58f62)) (q (w 0x124458b803b097e 0x17ba01dc4930c1e 0x20cc2a088370612 0x105c2998c6f0846) (w 0xec010802507aa 0x183c06785b70f62 0xf6c20d80330106 0x13c4249863310c2))) (q (q (w 0x2940c386310d26 0x1b0c26d89a5098e 0x31e401c816502ce 0x56439581a30282) (w 0x134c40781631606 0x8600b85fd18c6 0xeac65180c118dd 0x61c3138021075a)) (q (w 0x136c4d284c7014a 0x2c0c39586c30346 0x5940b1815902ce 0x17f463c8c630282) (w 0xfa010c039002e 0x2f404282ab17a6 0x26d4174853b0d36 0x136c2eb833f067a)))) (q (q (q (w 0x1c00284df09a6 0x20cc378848b134a 0xe420d8423084a 0x31e401984d706d2) (w 0x17f463184d3101e 0x1c5068c6f002e 0xee002802112a6 0xfe0be89550961)) (q (w 0x34446948c3b0639 0x20dc05e8309112a 0xafc34d85d70916 0x135c3d8833d136a) (w 0x2c0c4a98c79134a 0x140038a0d007e 0x199401980390042 0xec279869d0cae))) (q (q (w 0x1cac269880f037a 0x5c2fe8c6309be 0x845068953091e 0x183a01dc007000a) (w 0xfe19e84791306 0xfa041c0990039 0x1c01d80831382 0x136c01980210072)) (q (w 0xee6318c79134a 0x20da053cb650335 0xdc424d828d0222 0x22dc32d84f109e6) (w 0x26b432a88cd068a 0x2e607f81bd1506 0xc0418380430e1d 0xb140918b9b0172))))) (q (q (q (q (w 0x2e7419e82bf01a2 0x29c581801d1652 0xcc651898d0d86 0x269401080390f62) (w 0x1cac269880f18f2 0x5c2fe8c6309be 0x220c11240438076 0x269426b83a7109a)) (q (w 0xf945b286c28173 0xcc02180b9109a 0x17f46318c79134a 0x3442021c03b002e) (w 0x2c0c15f840f0aea 0xfd404d833d0d86 0x1ec40198c79003a 0x8400b85fd0072))) (q (q (w 0x2e602180710076 0x15d418081390e1d 0x7d415f80d1141e 0x2ca404d833d1606) (w 0xda40198c79011a 0x134c40781bd09b6 0x17f463184df0e56 0x1b0c00e8071002e)) (q (w 0x10c05c8ca3131a 0x17f401080390f62 0x1b0a021c03b002e 0x741fa833d0776) (w 0xe4010803b0086 0x8600b85fd0066 0xc0404b83c70921 0xaa42cb8af3194e)))) (q (q (q (w 0x11e42bf891b0a16 0x843e480331892 0x235c43083db0836 0x1a4c27884930c66) (w 0x131c05281870c62 0x59c36184db134a 0x50463c803902ca 0x1cac0b18b03034a)) (q (w 0x318c269880f09be 0x316a01dc0170bfa 0xaa413d82a70d3e 0x14dc38c803b07ce) (w 0x132401087c90066 0x269426380a507b6 0x5940b386c309b6 0x2c0c0d28c790072))) (q (q (w 0x1cac269880f02c6 0x5c2fe8c6309be 0x1094637403b8282 0x2bf415c86f110ce) (w 0xec4c182d91956 0x2940d283db0836 0x131c2648b030d86 0x5040b2816302ce)) (q (w 0x136c01087c90072 0x134c4078c79134a 0x17f463184df0e56 0x72021c215002e) (w 0xcf4162803f1802 0x1f2401c80330086 0x17f463184db0042 0xabc63a403f802e)))))) (q (q (q (q (q (w 0x72021c47919d2 0x10c5488b2f0082 0xb3c0058aa507d6 0x135c4d284db067a) (w 0x31e401c866b18c6 0x843e48033007e 0x1fb2020c0170bfa 0xcac21181f1010e)) (q (w 0x9b41ed883305ae 0xec05289cf120a 0x131c19c8b030d86 0x5040b2816302ce) (w 0x19ac210819d0082 0x134c26f880f007e 0x1f2426d89a509ae 0x31e463180390042))) (q (q (w 0x5e01980170bfa 0x863ff8d050909 0x5a019c4450cb5 0x174c00b40398bbe) (w 0xfe1ad8ab88077 0x1bb403e808904c1 0x58c0dc81970682 0xd441ac82550f82)) (q (w 0x1c62020c727033a 0x22c412a80ad1096 0x134c01f8041150a 0x22b44d54041833a) (w 0x14401289a10402 0x58c1a08195032e 0x6741a8835904aa 0x2b4156837e8087)))) (q (q (q (w 0x59c0b188b104aa 0x10c47d819d067a 0x10602084ed007e 0x1c7c39e81a10dc9) (w 0x2b4189404382d6 0x5640b183210e32 0xcf419d842104d2 0x21e0ce837d06fe)) (q (w 0xa8404bc5fb1735 0x153c37840a591ea 0x1c3c0cf81b31966 0x6743958b9b064e) (w 0x2e61a7834d0696 0x6cc67b854f0df1 0x17ec39988f30e2a 0x67405283810172))) (q (q (w 0x2e61a7834d0696 0x58c05ec9ed0ec1 0x6cc67b86f90183 0x67439988f30e2a) (w 0x30437840cf869e 0x1c3c0cf81b31966 0x17ec3958b9b064e 0xd2c020819d019e)) (q (w 0x2efa060c34f069a 0x33e0b183410e6e 0x6ec0d0880f1966 0x1cac5cd82b30de2) (w 0x33c3aa40d38082 0x1be40dd81a1102e 0x17ec39987830566 0x2e4060838101a6))))) (q (q (q (q (w 0x6741a5834d069e 0x29438c40b98082 0xcec04382690432 0x1040ce80b906fe) (w 0x58c2a780bc810f 0x68c0dc87550df2 0x26ac10440b9833a 0x268404d8051004a)) (q (w 0x1be205eca33032a 0x6b440b871516ce 0x2f465981b10352 0xd4c1ab83410f06) (w 0x1f4405c873302b2 0x21c020819d104e 0x32cc26a8cce8173 0xd5c1a08b9b017a))) (q (q (w 0x1040ce815906a6 0x2f604380b90bf6 0x2b04060c9ed0d85 0x32cc38786f11202) (w 0x1cac0d181b50372 0x2e42fd87c9017a 0x2e60438041033a 0x2f636185fb1191)) (q (w 0x2cc2067c2571495 0x130c5b440d38c02 0x43659c85be8207 0x882088c5830af5) (w 0x6bc68d41178ae6 0x49e1e783228247 0x24ca0a1c03708e1 0x109c037416b82be)))) (q (q (q (w 0x1360ed804c80df 0x5aa0a5c5e90295 0x6b4037416b811e 0x5f612d898880df) (w 0x7520edc0b90679 0x76c0ac8d130bf6 0x21c05c8a131966 0x21640c440418082)) (q (w 0x2e62ee805c810f 0x10401c801714b6 0xc242e9883683ab 0x18c432d836d03b7) (w 0x1ec41a481d50443 0x5c3e488390e56 0x5640a080410072 0x122428d81f8844b))) (q (q (w 0x191c160846f0196 0x18f431d864d0d7e 0x3fc5d58c43046a 0x98c1a285dd00ba) (w 0x2114184837106da 0x188446b865b0076 0x754319863110c2 0x1ccc3dc8781104a)) (q (w 0xe411285fb0fa2 0x50402080170b36 0x59405e801302b2 0x1b1c13241f982ce) (w 0x133c4f183cf1256 0x1c540f584fd098e 0x5c24983750942 0x896422882708fe)))))))) (q (q (q (q (w 0x205c115c1eb181d 0xc04185871509e2 0x115449585b70be2 0x5c4228225090a) (w 0x1a4c43081f90082 0x75431988d70c62 0x89623f80ff0282 0x892127c34d1881)) (q (w 0x22112c0170ba6 0x24aa12bc3270642 0x1c3c22a89e50b6e 0x93c12b82618042) (w 0x3fc23f80170602 0x5a127c8371036 0x98641b847f04c2 0x126c115c22b101d))) (q (q (w 0x20dc2db85f104db 0x11fc00b82610d46 0x9b441b426181fe 0x9b4278822a84db) (w 0xc2c38784c71256 0xec41b824f04c2 0x235c34982250bf6 0x754319863110c2)) (q (w 0x2f40a08041002e 0x11fc0fc816702ca 0x7e617d892a83ab 0xb446184225802e) (w 0x6c0a381fb02d2 0x296c35d80c7008e 0xdb44d6865b0c62 0x1f44184833d0686)))) (q (q (q (w 0x8ae3c087e301fe 0x23cc13283cf13c5 0x7ae0f5833d09fa 0x1c52115c8270456) (w 0x124c1ba822b18e2 0x3fc23f8a470912 0x1f44184897c8457 0x128438a81eb83d6)) (q (w 0x209c23f849306ea 0x7ae41381ea849f 0x7ac130c4bd13c5 0x8ac3478665104e) (w 0x211423f822508aa 0x307c00b859b03aa 0x7ea0f5c0410072 0x4a454182d5002a))) (w 0x11c07f830b0eee 0x2b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,231995117505164469872048795447259275529596228610498575),(11,1982698),(14,174),(16,846821716927538641056337379350),(25,1445703864736694294),(27,139104932995265),(28,1917111),(29,2040042),(31,16980000925),(32,15704932385),(33,864778000343892001),(34,16241279009),(36,42041703724415605495724336862223597622),(37,515044718053547161499015979144),(38,72846193135295276053045387),(46,14362787926),(47,1116998272919207993),(49,58337054090517623562469515),(53,8412566574709897232541),(54,824254949747802247),(55,34156139256653302219358225),(60,9150666050926625734753),(61,100617059295367),(64,7637771781922016583734),(65,13892706439),(67,19647258394216945615585294),(69,100067303481398),(72,9731956871),(75,1053941280395296893),(79,1089975025887764626),(82,76170960581241830085353644),(83,846764151456030862),(84,1139543758846927018),(85,129204361699470),(86,869298093920878737),(88,15771967630),(90,1085492869622636697),(92,16308944982),(93,34156139261164601313984526),(94,1135035758756839558),(96,70728064121712008609448042),(97,132506453811409),(98,1089971176791556242),(102,534854176828936409132123234440),(103,132506923581613),(105,1089988767366824061),(110,571996610170284746407102693518),(112,76473745654660274002067614),(114,64383048328715367900954771),(115,8965937322789081505846),(118,98966516703378),(121,1585333595798167584),(125,8296213649545309759541139105619982),(129,129207784300717),(133,62266173752290751940788358),(134,16175014064),(136,1135039612953886928),(137,16107626608),(139,15772434637),(141,7932924206644854997131),(143,963870386419859607),(145,436892596644823057),(147,517519691585273118271856623762),(149,34155733468823776454246414),(156,68916298818366239090589844),(161,76473745654670720771915854),(163,19948530528354027813552134),(164,4908818546559033628816563004235798),(165,1035928528602734689),(181,1026919682832326795),(185,9335151511563211866284),(186,139104060088490),(188,4624825192889087474409777593942152),(190,9298217483318605488282),(198,1581239),(200,62569253788949747051257990),(201,19647110820264355939172366),(228,7870367244415686452791706793541649),(229,12953313437),(230,123705729720462),(231,72846193360505497414140073),(234,76170960513674085738668063),(235,139099630723229),(237,8966171520414125596727),(239,24181431311140196295327761),(240,106114483200145),(242,15302459549),(245,5111781309110168779464887941914655),(249,1508759207389298720),(252,74962366987686806317056154),(253,34456821063449881121734662),(254,194621209395299),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,16242262243),(271,100616723816602),(272,710651033426903510309187018784),(273,12027736546106405347334),(274,9150639020534580789402),(277,3813770463153039567512823390649313772360171551),(281,1035927981128999046),(283,34156139369260888915304480),(284,125358889853128),(292,128104850071694),(293,9150449837458353037343),(295,53174231439369957342087172974839259168),(298,1008911880251736097),(299,8412584594056007590023),(303,129205234032779),(304,125359426838681),(307,33615875857147258226051416261281351975910085296162),(312,58337496888945382551404692),(320,1139543212648317103),(322,96768433111182),(327,86447125146319662665621518),(328,136905037275306),(329,12987052816778589241376),(330,19647258430245742634549270),(349,226505905537056),(352,1378164161628233746),(370,1020135437826175646525613670425),(373,963870386419859479),(376,1040445325121503367),(380,1008911880251703329),(390,16443662490),(391,11806461178465904492561),(393,711654513233231905),(395,869290946692645017),(396,113808983597127),(398,16926990841650492131713038),(402,1085495067505189009),(408,4746613740603850056077746822660248),(431,1058446529491222663),(437,888878731603387024313852297264),(441,133051309932658),(442,9298167937122211668057),(453,6715403057437596565643),(457,1008923428546789520),(458,96768433021074),(459,6973693518111768363158),(462,26297162157928485549760526),(464,13624639666),(465,16309371107),(468,16309108883),(472,1040449725315760270),(476,1035942827086372998),(477,8634004066435935133834),(478,15054083459546891345990),(482,1035947225669755014),(485,12953444525),(488,1117024664621359272),(489,6936696433976766783628),(493,3579028655864109285398),(494,1035945575999725773),(495,1085496716705767594),(504,10551785325185745502233),(505,36574286084320138514137113),(506,1089971177127100555),(507,129207784546474),(508,1026935627563204762),(509,123314603015258981840576578),(510,76171219011297048329027750),(512,1085494515534741673),(527,139104530227393),(528,8412584595705812050080),(535,74962366987686806317146290),(536,1035951623716331725),(537,1085492868750647503),(539,1026944424327389391),(543,1013428677307007121),(545,5718927555996428787734),(547,1085492868750647441),(556,1522279351851835410),(557,9298217484420801749146),(559,9335137998015148269772),(567,931043344219167655751412285492),(569,1103514963975757970),(573,128107467563142),(574,4169432588351221137440),(582,10588994084000590200861),(586,133056410042454),(587,34155991763778151360233489),(588,65289410557456870878118033),(596,8412728725739174199456),(597,1026940026482163865),(598,139104127107219),(600,12617859231),(603,62568515887658852229988495),(604,1121521666105114777),(608,139104597409985),(624,5801368372192018433410412634103822),(625,1026944424125636753),(636,869290946961080477),(640,1058442130840871051),(642,15705358563),(643,1859799),(646,34155069282443883503075345),(647,526949196901974034),(657,103915661418651),(659,36572404367797585294180384),(660,8892380109248801398926),(661,128106460790951),(667,139101174382762),(668,963853886832238615),(671,72846303919362302492926121),(675,8855486620551022502030),(677,1117024664621293736),(682,936862535436583047),(683,12617969311017995788313),(692,8412584595705744941216),(693,105563653374016),(702,1135039063399170220),(708,129204562944139),(720,1121502421899804825),(723,9298167931629888307354),(732,76171477310752275358351477),(736,72846193157825370428661928),(740,8892398124748231852202),(743,846849518089030855946956030024),(744,3579064710499651502097),(767,217711624732778),(770,15302598865),(771,720663362091032723),(776,14351864145614343323654),(777,8486466158039661658246),(778,129207784284314),(779,14315123789751604543522),(780,129204361674767),(781,139101845495986),(782,15772303499),(783,15089887040847405711394),(784,3449143),(785,34156139337730741036646417),(786,1292563332980850710),(787,3547423),(788,72846193171336169176514726),(789,3547417),(790,1417387),(791,138554706690072),(792,3383583),(795,819735405792378934),(796,129204361674894),(799,3187043),(800,133602072543379),(801,788217906391629963),(802,3252579),(805,3186995),(809,1400655222267117600),(811,3547447),(812,80273610948675),(814,1080987069696835665),(818,3547457),(819,3318087),(820,14315123807345938333762),(821,1089974476131958954),(822,711649014735487006),(824,108211921663782136115421254),(825,8412548562510410989710),(828,12322933991431280402446),(830,34155069322960886986653713),(831,3514703),(834,8412548558112096051354),(835,10551893412126692425745),(836,932341340871843987),(838,3514711),(840,1089951383434608754),(844,139101845594282),(848,702641815480746012),(850,3023207),(851,3449191),(852,3481959),(854,15839617250),(856,1116972981198831736),(859,7084261359569871495198),(860,34155069304946488477171729),(861,10551929453568162258958),(865,1053922586415644778),(868,113810124980367),(871,109413622153383),(872,1116992773347090489),(873,132506923581645),(874,1026919683100868776),(877,9297807599670978142223),(879,1008905284121591904),(880,129204563075226),(885,12282290311),(887,12617883795),(889,1400971),(895,684627416971264024),(908,1053945678844510380),(940,2040035),(942,125359426699421),(943,864771402066083904),(944,1053940181017772170),(946,113260100632654),(948,963869287847886934),(950,1008886590141939808),(951,125903880405126),(952,34156139261156903793066016),(954,14094516383),(957,103915996922010),(959,12148097178),(961,1135006073687965820),(963,106115020095641),(965,129207784259739),(968,12953403549),(969,1085473624813813926),(975,1049465169229701254),(1055,138554572169328),(1059,792729753027223687),(1060,12322934001327489499206),(1062,113813011112078),(1063,1085463728873414798),(1064,3383655),(1065,2629919),(1067,2810177),(1070,2941215),(1072,3449209),(1073,129205234163866),(1075,114363102478471),(1076,932356186829086859),(1078,87421443268750),(1080,12986944725439260139551),(1081,13872496542763753201752),(1082,4464634536726706454560),(1085,1859767),(1086,8486322025257252274310),(1087,1008893188151312417),(1088,71032878224384719387189382),(1089,8412692695292820635790),(1092,896312544523829383),(1093,129204093173790),(1094,932333094467477639),(1095,1008911880251637793),(1096,133602676392070),(1097,1013406134097330321),(1098,11437526296992653131814),(1099,869296444452053116),(1103,105561438552128),(1104,1139543212648366288),(1105,19647258394216945615552526),(1106,103914385932352),(1107,581900733988161334595084804235),(1108,1085491219751624864),(1109,26599578080260235488075790),(1110,932341340871843994),(1112,1008893188419747873),(1114,1089987120515678387),(1115,3514721),(1116,176478126538784),(1117,176478126473248),(1118,3481935),(1119,138555109081203),(1120,1085491219751575712),(1121,157786428801056),(1122,132505715474608),(1123,3579028674007997480992),(1124,1134987379708313724),(1126,3383607),(1129,2398324453952576544793),(1130,16926990787607296603275286),(1131,3449175),(1133,26599578080272879938953242),(1134,3383639),(1135,23879015370781403396653070),(1136,1292563883072307222),(1137,8264843959342521901081),(1140,139103523471560),(1141,9150593984536427307062),(1142,936862535235526815),(1143,9150593972441799458873),(1146,1135013221050491004),(1147,932341891634380959),(1149,16980418748),(1151,788217906391629969),(1152,87971601784979),(1153,58034343015762250095968320),(1155,139101174382746),(1157,10671538318),(1158,1008900334574157920),(1159,7084265876919165763648),(1160,129204428857510),(1162,96217938968715),(1163,129758144315567),(1164,932341340804694166),(1165,1085473625686343855),(1166,118208238706835),(1167,3383631),(1168,2892111),(1173,74962403921718345767469234),(1174,133603280724138),(1175,8671005642625087815814),(1179,129204361207883),(1181,96768768483467),(1183,3579024175354293133326),(1184,133603548512320),(1186,3481969),(1187,1040428282691272873),(1188,68915893012523413186805913),(1190,10335445067),(1191,8707908161061572706400),(1192,716158662750707862),(1193,1053957775351300234),(1197,65289669010057027776749704),(1198,869287647553724561),(1199,106115020071065),(1200,12617859219),(1201,851276548451590279),(1203,12416622746),(1206,11946639421),(1207,16711041110),(1208,136355750281302),(1209,8053997654),(1211,1085495067505336495),(1212,936862532081139847),(1215,1292595222710714416),(1216,1116998270905163831),(1217,1103514961828012178),(1218,128457039213589584102948912),(1219,113813212414094),(1221,16242229475),(1222,133055269953675),(1223,129207784259693),(1224,129206509420686),(1225,129207784038539),(1226,11806461178466844147744),(1228,1139543212648317098),(1229,932356185352691847),(1230,129204428857486),(1231,96218677297201),(1232,1053937981860438159),(1234,16980410568),(1236,14430060691),(1237,1053955573241077907),(1238,19647258430258388293386262),(1240,103915594293390),(1241,96218677321870),(1242,8929070910122409279634),(1243,788221204657979531),(1244,80273879416966),(1245,70729908868184121032229002),(1246,9298023808193931870364),(1248,1085481323139809415),(1250,9298023808193931911324),(1251,788222854663643278),(1252,1013416029702013078),(1253,125359426773199),(1254,702645114417979425),(1257,133605092835482),(1258,98416425255046),(1261,8855301946026721869968),(1262,788210208669253766),(1263,864778549227216960),(1265,15302664392),(1266,13872496542762007986201),(1268,138554573168812),(1269,1026934528051200142),(1270,87971601719435),(1271,932356186829086879),(1272,106115020226720),(1273,16443154602),(1274,864776900026572833),(1275,133602945089690),(1276,954875282531164297),(1277,1008889889078911009),(1278,129207784562858),(1279,4169450606599229530144),(1280,123705729687699),(1281,129206576603334),(1283,132506722107561),(1284,26599578134303431016529942),(1285,116009148244110),(1287,26296202859679909463449614),(1288,11806479192865420607517),(1289,12617924767),(1290,1058470721096138911),(1291,133055269912715),(1292,963870386017198219),(1293,139101174317210),(1294,29319698144468883111936022),(1295,869298094524833945),(1296,1026944424662892697),(1299,29319698112917294823981070),(1301,9298240006262598221958),(1302,11879653521),(1303,13577312602188029493265),(1304,136905372598441),(1305,87971601817742),(1306,129207784300683),(1308,29319698112943136233275424),(1309,1396214294534086678),(1310,16926990841650492131721238),(1311,13577312604388730871887),(1312,1094503914349478027),(1313,13892837519),(1314,1925291),(1315,12617969311018801094687),(1316,106114214731921),(1318,299615645646426784365235789894),(1319,123708548259985),(1320,12322934001327489499150),(1321,792729753094414482),(1323,1013416031648391321),(1324,34156139369260888311283782),(1325,10551929453568162258970),(1327,8929021365024385925136),(1328,1089970077414260850),(1329,13208413754460270772294),(1330,61056435924611024069853206),(1332,8412584591307564245127),(1333,6494042131302062342279),(1334,68915892971992665942253714),(1335,8412526042313250930856),(1336,11946770591),(1337,788217906391621767),(1338,96218744242310),(1340,184174707867680),(1341,3579028681705518268430),(1342,103365905604778),(1343,14094516363),(1344,3579060207452397232153),(1345,11437373169657520209951),(1346,12617777311),(1347,11806974649298175066144),(1348,968361891486376071),(1349,106114818760861),(1350,810742502202261534),(1351,9298244509318174343337),(1352,9335169527061367193780),(1353,864790096045736000),(1354,7084360468456138932288),(1355,87971601793047),(1356,132504104575136),(1358,58034896418080613427060769),(1359,815247750492995727),(1360,864791740279365696),(1361,864778550032515136),(1363,8486466157489234174016),(1364,132506990485680),(1366,1085495067505336465),(1368,1094480267869478976),(1369,8412584596254762442891),(1371,12416622762),(1373,9298167905236373741599),(1378,65289410570967669760229511),(1379,96218878525582),(1381,1080977166776803345),(1382,824254950485901447),(1383,1013397337601654926),(1386,1139543212648366256),(1387,1116980129165262968),(1388,788217356300238983),(1389,968370137823658119),(1390,58034047809302028981575737),(1391,76473561182700541968744619),(1392,9335133471322622255264),(1393,129207784521903),(1394,1058442129834098823),(1395,7637740263871517638790),(1396,1053969871657287846),(1397,8892389114797714956448),(1399,1099011914909237403),(1400,788223404620783751),(1401,96768768532615),(1402,1585329197751590944),(1403,13577348635934797389872),(1405,16979935389),(1406,139101174431920),(1407,72846377854976078946623658),(1410,1139544862318485692),(1413,1013423729169260689),(1414,9150404799260976144438),(1415,1008923974476701785),(1416,1117015863091470423),(1418,1117015867252736089),(1419,8634085150470546735193),(1421,96768768655499),(1423,7121294485151041167390),(1424,1139536065151049873),(1425,127004197232670),(1426,9298280541963685331113),(1427,96768768598155),(1428,846772947549085830),(1429,134705946468527),(1433,1058471270650429582),(1434,1008911879848984609),(1436,16175112368),(1437,9298194954321929101383),(1438,7084252339176946802713),(1439,8412526041763293757582),(1440,6604722595743782789258),(1441,8929093428119875035250),(1442,788217906391654539),(1444,6752296548333794738314),(1446,936862533691826311),(1447,9298240006267967209642),(1449,9150639029324163661929),(1451,8412584591307564245134),(1452,1116991675178483832),(1453,129205234172079),(1454,1058442681200779430),(1455,72845492303137862524829848),(1457,8412584596255299461288),(1460,129758144512175),(1461,124806650757288),(1462,1026921332368310440),(1463,1026919682631073959),(1464,8929151952371149840465),(1465,58034269170230913495998497),(1468,13872496542763753201720),(1469,1026921331764297885),(1470,1058442130840756359),(1471,133603280740522),(1472,153824247165813226898073070772647151149090),(1475,9298240006267967250602),(1476,1085495068646301872),(1477,1040437628540108969),(1478,96768768688283),(1479,8486430102296889712670),(1480,1049465169229775018),(1481,1058472918978519209),(1483,124806986301610),(1484,139100369076378),(1485,1053941280395296874),(1487,1026919682631098536),(1488,792729753094529159),(1490,16174686381),(1491,4543737650481146651058823999266847),(1492,16174817457),(1493,11437373169657520111647),(1496,720663361889624199),(1498,1085463728873529489),(1500,12322888959833724805134),(1501,11409891470),(1502,792729753027199111),(1503,1013416029702013070),(1505,139103992930461),(1509,100616723710099),(1515,932341891634380939),(1516,12323339334091253866510),(1518,1058455325584441479),(1519,73753441172555982942978195),(1520,8412647653796840947847),(1522,132506923409578),(1523,13624639658),(1527,1089974476333301930),(1528,93698245062271110415310870),(1531,792729753094307879),(1532,8782716688776668839248514517295126),(1540,1139543212648333488),(1541,8597218666330316988586),(1545,129206173704365),(1547,8486322025807343861928),(1549,138555110015096),(1550,11806461178467179749408),(1551,138554170064950),(1552,128655746375744),(1553,708159737625585710627062800398),(1556,113810125045910),(1557,106394622638968621897539616),(1558,11611095182),(1560,9298023803246062305434),(1561,138555110080632),(1562,128657893859424),(1563,932341891634348167),(1564,188022327369750),(1566,11812552870),(1567,1085468127255675049),(1569,26296202859679909463449626),(1570,932341341543014539),(1571,11812552859),(1573,11812397191),(1574,15772123290),(1575,76170997470223628762316954),(1576,129203757523079),(1577,96218610016391),(1578,15772041370),(1579,932341341542989959),(1580,1292624905967648790),(1588,96218878451854),(1589,9150512907648506642489),(1590,35365286378642323902906374),(1593,9150404794861318774800),(1595,1116977929538027640),(1597,960671696029296936800586317853),(1598,103365704106123),(1599,9187577554574280925337),(1600,8670793969592901386374),(1601,34456821103982277768069126),(1604,138554573144176),(1605,133603280724122),(1607,9150512902143969075257),(1608,810742502202245148),(1610,8265069192108703334433),(1611,9298244509318241558704),(1612,1396214294466838550),(1613,8486322025255373201542),(1615,534854175943384603354314457224),(1621,9335151511563211907253),(1623,869298093987930257),(1624,9298167906338033598497),(1625,138554169868318),(1626,61357154665405053803905041),(1627,55616380669045303061651592),(1628,1058457524204880006),(1631,711652310518341665),(1632,711654513232846881),(1633,106114483216529),(1634,9335079428127026675880),(1636,810742502202146832),(1637,8486367031562886520896),(1638,9298122867041077305433),(1640,8634085111984552419361),(1643,76171292834334577591214234),(1644,8929151952371149709393),(1646,129207784521867),(1647,9298244509318174482601),(1648,11409866894),(1649,8634085138376321482785),(1650,1058446529491320979),(1653,1445717609303105568),(1654,1053939631262097546),(1655,133055269429387),(1656,15680196381248863199246),(1657,864778000343957537),(1658,138553498427488),(1659,9297870667660967288857),(1660,1116998823144915064),(1661,1089977225380692082),(1662,13892706443),(1663,100949475365900790123339790),(1664,188030850195478),(1665,76171182140359338062487722),(1667,12953460905),(1668,1058446529558601897),(1670,100617327558790),(1673,9298023790048297885727),(1674,15771943054),(1676,29319402960508515843784721),(1678,65289927079803932852248712),(1679,8855364983771751915550),(1680,16174686353),(1681,16174686377),(1682,886434587192676242981432901662),(1683,67706967188404633487999009),(1684,96723215973969593341706272),(1685,8966144543903720997018),(1693,11812552846),(1694,12618036865013211848726),(1695,9335137994166656237728),(1696,4340945741489597362302450498011150),(1697,4665484102188652763256395961466894),(1698,3691789782859409328379071029248014),(1699,15839617226),(1700,75264044855604722401665196),(1702,10551893412126692392977),(1703,1121528812326690992),(1704,46848790428935384109146126),(1705,1085491219214500000),(1706,13577312604387119996945),(1709,1441281077737357344),(1711,129206710821018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0c2f8801918d9 0x205a094c0471756 0x5438a81eb09e2 0x1a4c52d86bb049e) (w 0x1994313862b0cae 0x1154115868f11ba 0x5c2cd8845044a 0x307c0ea847f0082)) (q (w 0x1aea00ac7e30072 0x31c3188147008e 0x3fc1b689ad0cb6 0x51e2ed8016818f) (w 0x5600b85d30029 0x7ae00b82210315 0x196c0fd863114b5 0x1cac1848a11135a))) (q (q (w 0xb442e98353106e 0x1f6c07f80170b36 0x31a110c3430bf6 0x1f6c3b9801703b6) (w 0x3fc1a181eb00ea 0x307c0ea833d0082 0x31e00a85fb0072 0xa6441b8b251911)) (q (w 0xdb41b78309051a 0x31c52d86310cb6 0x8846188b9f02d2 0x7ac03a80731036) (w 0xd0c1a0826b0f92 0x307c07f81d5067a 0x542fd80410072 0x1d618685b480e7)))) (q (q (q (w 0x1d42328c530179 0x31e1a08259002e 0x20dc52d83090919 0x8842e9872b028a) (w 0x4c0638b9b06a6 0x141403a8465017a 0x1f2403986f1028e 0x542fd8041002e)) (q (w 0xd0412c833d04d6 0x7401c8c1f03aa 0x1ce05288468027 0x31e1cf80770739) (w 0x1bc20edc0991779 0x76c3f680c700e6 0x1d422a8465017a 0x10400b85051052))) (q (q (w 0x17ec40d8b9f04b2 0x9ac1a580a5002a 0x307c0ea8341067a 0x176c009801d0072) (w 0x177400b4013802e 0xe4009805d002b 0xc1c019836c8027 0xce38a80f50fa2)) (q (w 0x2f4039c10715b1 0x205a0eac16304b2 0x128442241eb986a 0x82019c7150066) (w 0x20dc07a836d10ae 0xcc2fd870f0f92 0x26ac05e40219302 0x7644e4809b004a))))) (q (q (q (q (w 0x5a019c163177e 0x4c6598a13085e 0x82110c03b002a 0x1043b0803303aa) (w 0xd0c0b18341183e 0x1740098cb31426 0x115401d8039002a 0xce00b822108ca)) (q (w 0x14419881d3032d 0x9ac01c803304b2 0x32cc0b183411426 0x2992019c0150026) (w 0x268402c819b01de 0x284c13580410ec2 0x4c65981630682 0x17401d8c1b0936))) (q (q (w 0xcc0f58039002a 0xd2c0528a6a8067 0x75405e8021012a 0x1154232803304b2) (w 0x5402e803b0442 0x284c1a0834304d6 0x307c0098cb302c6 0x4e0208039002e)) (q (w 0x17cc3e585351281 0xdb454a87cf054a 0x1a3c46e86650d8a 0x134c58a4021890a) (w 0x10400b82890042 0xd0c1a08b9908fe 0xcf41a8803900be 0xc3449584550026)))) (q (q (q (w 0xac077847f002e 0x48400b85d30336 0x860cd803908fe 0x8406c860b1255) (w 0x5c2e9847f0336 0x802010c013067a 0x26c04a895308ca 0xd0412c80170042)) (q (w 0x2992010c01d02c6 0xce3e7889f0936 0x80408084651375 0xd0400e825900e6) (w 0x86010801702c6 0x4a02cc14f12a1 0x126c45c410189a6 0x66e18b801c8243))) (q (q (w 0x1c642e382a91955 0x23ec1bf82690842 0x4c00b83510a6e 0xcf420f8aee83ab) (w 0x126c43a422186a2 0x5bc26981f0844b 0x1ac443a890c8457 0x2140f68b1102ca)) (q (w 0x225c11f82890456 0x2e7c1508afd0602 0x8430080410e32 0x16dc29b805511f6) (w 0x5c11085c30b8e 0x4c1a8833d03aa 0x75600985370c5a 0x7b61ac835516d5)))))) (q (q (q (q (q (w 0xe7437b8071138d 0x1fca063c39f018e 0x80411380c717c2 0xd645ac801d04b2) (w 0x131419e8b990682 0x208c22a8041098e 0xe43db80210ea6 0x4c2ed882f08ca)) (q (w 0xf6a063c03b002e 0xeac40a84110836 0x208c4d284d30992 0x33b2115c7530282) (w 0x1bdc127caa90556 0x205457a8123107a 0x182c30484d30676 0x4c2e987f30082))) (q (q (w 0x2bc45ac4265802e 0x8ac13289a484d3 0x296c35886310d26 0xc340a0816702ca) (w 0x1d4c3db892b01fe 0x5c06385d31046 0x11fc00980410072 0x93c37140c78042)) (q (w 0x23ac3d485d10092 0x253a024c5e90f5e 0x17bc14685330a6a 0x1f0440688ef06e2) (w 0x218432d869301e6 0x12452d86330c62 0x182c30484d30676 0x754020803911d2)))) (q (q (q (w 0x4c2e285170b6e 0xc340b381410bb6 0x31c2f4847f1256 0x8943a24049802e) (w 0x1cec39e830909a6 0x8402080390092 0x11fc49585b703aa 0x5c00980c70bd2)) (q (w 0x8ae35b873a8093 0xce3d080ff0065 0x1cf43a2812106d9 0x203407f8d3c849f) (w 0x237445b80f30f52 0xca132c65b0cc6 0x17a4127826506da 0xe400b85db12da))) (q (q (w 0x75401086010082 0x134c2638455018e 0xce02484c50026 0x3fc46e80e70905) (w 0x126c0798a650d26 0x5c01988ef0456 0x75401080410072 0x131c22a80c70bd2)) (q (w 0x124262801309a6 0x12609486ba8067 0x7e2073c5db171d 0x296c523814108aa) (w 0x1a74349862711ba 0x4043e0849b01e6 0x17a423f8041002e 0x75401c87a1018e))))) (q (q (q (q (w 0x4a628d82228203 0x32e09480cb0911 0x1324094c3a300e9 0x31ea0fcc017098a) (w 0xc3c30881c9068a 0x1b8c07e80f7028a 0x1c4040818b0312 0x1d6c3d1884d0752)) (q (w 0x199431381f90f56 0x1c744d280f30d3a 0x5c3d687a50f52 0xcc06380410072) (w 0x4c26f84d30202 0x189c32b80488103 0x2824532868f0fae 0x115426384c5148e))) (q (q (w 0x166c2f885b71256 0x17a423f8041002e 0xc2407f801309a6 0x12606381010102) (w 0x121c023801b1905 0x1aec52d8a831a02 0x189c32b88dd06da 0x12436686c50cca)) (q (w 0x11fc02080170b36 0x404040830901fe 0x640fd4049818e 0x2eac5418345008e) (w 0x195c1b686bb14b6 0x4a200cc6650c4e 0x1c40a0884d098a 0x10400b86bb14b6)))) (q (q (q (w 0x126c40589a50102 0x4c26980c70092 0xb0400080ca81ef 0x199c360864b08de) (w 0xd1c103861f0c2e 0xdb41b8823505a6 0x188432d8bab1506 0xc2407f86330c62)) (q (w 0x6434786cd01ee 0x20243eb876b0e4e 0x166c024849b093e 0xcc3008041002e) (w 0xc2400984df09a6 0x606381010102 0x1c8c07980190d39 0xc2400087d30fce))) (q (q (w 0x40426984df0102 0x4c02080170b36 0x3ca000c033018e 0x6606380410d3a) (w 0x3e428d850f1129 0x11541df84850b9e 0x187c4958675077a 0x17cc2f8823b0b6e)) (q (w 0x1a4c34a88dd10c2 0x11fc00b834501e6 0x1d1c39a873b0bd2 0x98c32b849b0066) (w 0x64332836d06e2 0x31c000822b0e7a 0x10401c802103aa 0x6426987448033))))))) (q (q (q (q (q (q (w 0x4c000803f0e2e 0x5c01c80b90042 0x4e05784508003 0x661a888fb1989) (w 0x1d52010c29b0039 0x238c38540338db6 0x2e1c143403f9982 0x1260ee84f88083)) (q (w 0x2bd2040c253182d 0x1ef205cca511242 0x2c04e40c788fa 0x8ac3a940cb800e) (w 0x1f2c184883c81ef 0xf2c00e40f98f66 0x4060828cb681fb 0x72094c4ab1a39))) (q (q (w 0xa942e04145854e 0xb345ef83408393 0xc244d641d582ca 0x7ee25b828a83f3) (w 0x81e039886d0ebd 0x272c0fb85fb0ad5 0x2d3457987c90166 0x246445682071abe)) (q (w 0x2ce0b1809b0f8a 0x24646af80d70001 0x2ce0598aa30ebe 0x246401684c513dd) (w 0x2cc04d8a0b0ebe 0x58426380b2840f 0x81c1f289ea8167 0x2ce04d87c50166)))) (q (q (q (w 0x372103c09b1339 0x157a06ec55b04f2 0x163406e828b0a5a 0x26c47689ef040e) (w 0x81e113801c81bb 0x1c9c3e081b90dd9 0x108c3de422393ea 0xc5c44742358f96)) (q (w 0x2bdc3f9423b833a 0x93e2c284230fd6 0x98e57b86a514c5 0x8e211dc23b10fd) (w 0x8e6585843f149e 0xa2a132ca4f13c5 0x38c1e9426b8462 0x139c27184a884db))) (q (q (w 0x1ec44ca883684e7 0xb8c09b42778f92 0x1fc00e4279827a 0xacc4fc804a852f) (w 0xab625082e48097 0x3492124c2490039 0xabe3a78753171e 0x3552158c2b5039d)) (q (w 0xce400042b3884e 0x165457f855e856b 0x6740ca42b78b26 0x5c16380008573) (w 0xe642198d4e8583 0x1c2c0de8704859f 0x6d439342d18df6 0x1ea4621874485a7))))) (q (q (q (q (w 0x1dc678863485ab 0x159216bcd4d084a 0x5746af42d98a0e 0xb8e3de890f08ca) (w 0x11543df8a970911 0x88c0a784cd13a6 0x235c34984f3033a 0x2ac4204867b123e)) (q (w 0x1f04372842500e2 0x240c012805885cb 0x6740e082230e0a 0xb941eb8053127e) (w 0x1663e080710dca 0x7064488a1500e9 0x164111c0890039 0xb9604a801c80b3))) (q (q (w 0x158a174c4d300b1 0x97c2d989bd04ea 0x16417484d50b12 0xb8c0288053099a) (w 0x1d7c23281c080b3 0x2a8a02cc9df00b2 0x1efa02cc05905ca 0x177c3d041c18bba)) (q (w 0x1b92171c39d04bf 0x120416b801d16fa 0x10940f98bb885d3 0xba400e80850dca) (w 0x277c39e807105c6 0x2a9c3de87c70f7e 0x20c01385db0bba 0x189c2ef8c2283e7)))) (q (q (q (w 0x13341eb840b0d02 0xba62ee87bf00e2 0xba40a088db04bd 0x1cf403882e308aa) (w 0x19c212fc5dd0f7e 0xf5433485330c7e 0x106c1f783c113c6 0x237c35388bd1772)) (q (w 0x62c0a086330c6a 0x1154240846b05d2 0x1f142a6859b00e2 0x1cf400f87bb0f86) (w 0x124c3e087c70f7e 0x177455381f304be 0x176c4ef80830f7a 0x20c55382e30052))) (q (q (w 0x1efc4ef873d00e2 0x327a0f9c5db0bba 0x13544f18cf3097a 0x97e0ce87c5099e) (w 0x7cc12f8091111d 0x1c012801f13be 0x13c0a9875e83e7 0xb8e44886e084bf)) (q (w 0x1ef40f984030142 0x133402980a19abe 0xba60f9825f00b2 0x1c41ce8297111d) (w 0xa5c52087a0852f 0x146423f873d154e 0x11943af84d519fa 0x7cc12f82e908aa)))))) (q (q (q (q (q (w 0x994679425f80b2 0xe7414bc04304aa 0x33f455389f70f42 0x14402984cd08aa) (w 0x16439e87c500e2 0x14612f851908fe 0x1443af84650141 0x1d7a028c05903e6)) (q (w 0x7cc028804f02ca 0x322a028c1c11282 0xd2c49640598696 0x2dbc42388908143) (w 0xa2400080170582 0x70649d899d18d2 0x97e0a78bb11465 0xd7a059c0b30039))) (q (q (w 0x742ef80170132 0x76e0ed801c85d3 0xfca17dc02512f1 0x17944c642fd961e) (w 0x8140b28bca861b 0xf8c1868a450aca 0xc3617485df002e 0xc3e00280931935)) (q (w 0x8b4128829f0505 0x1d240d187288623 0x68c35043158f8a 0x8444ed431b8ebe) (w 0xc8e187801c863f 0x2d3a194cd030abd 0x1dea081c25b0206 0xcae594816b04b2)))) (q (q (q (w 0x33942808b410c71 0x2844c5432d8dc2 0x26741548b570082 0x25241bf404184b6) (w 0x2a641268a6e8663 0x93659c838113e2 0x9ca1a2c0930d61 0x2bac3cd41e383c6)) (q (w 0x12441e1801284e7 0x35c2cb84fb021a 0x3141a08c0b08c6 0x96c02082a9171a) (w 0x100c0c68821003a 0x5c28386d30bc2 0x10606184a88027 0x16345af8b4306f5))) (q (q (w 0x58c0ac833710ce 0x116c4fe855d06e6 0x33c00987f107c6 0x4e00b85071042) (w 0x130454882df0c35 0x157400b856d06a2 0x141c2eb80130ada 0x20841394013802e)) (q (w 0x2612009c013002e 0x1a1c0ef863507ae 0xbc40d087f116e2 0x5641b987510e5e) (w 0x96c19f81410962 0x2d6c14682a714be 0x20ec1b48b9319f6 0x1a42061c1031316))))) (q (q (q (q (w 0x23c34841df82b6 0xc2c4704273812a 0x22a21a3c0f107e2 0xf5c53d434d918a) (w 0x230c0c44355899a 0x204a1afc3550282 0x1a64571436d89a6 0x56c37043a384b6)) (q (w 0xe963cd869113aa 0x1e6c1d2809515c9 0x1419543a5802e 0xe94410879b02be) (w 0x2ac0a48d088657 0x3141a188a7031a 0x3bc41088630dc2 0xdcc3cd82590016))) (q (q (w 0x141958751008a 0xdbc3e64149802e 0xe96155883a8657 0xe9e01580250c71) (w 0x1a444ea80d50dc1 0x1e6c0a48017074e 0xa34154832a81ab 0xcae25085568293)) (q (w 0x196c1b7828d1719 0x63c3a881890c62 0x1e6c12d80ab00e2 0x1f341a18141033a) (w 0x262c2648ae2875f 0x98409d43b58f36 0x7d40f782e105ce 0x18e45be8a61003e)))) (q (q (q (w 0x2e341d3823104de 0xebc0b6882106e6 0x58c1da879b04b6 0x5260a4879a82db) (w 0x62a0f7c25b002d 0x1c414182bf18b2 0x5c0e0825b0dc2 0x218c00b426181fe)) (q (w 0xade2b882b685c3 0x1e6c14e82a314c1 0x114543879a875f 0x77418b43b58612) (w 0x8b4117814a862f 0xa2429584168297 0x280c23d8596845f 0xfe412d8b8c877b))) (q (q (w 0x4c4cd83bd0872 0x5c1f1879b1042 0x30c1a88b5a8027 0x1c427043bd8f36) (w 0x4c1de43bf8f36 0x106c1aa4013802e 0xd0412188b50b2e 0x24445c6834b00e2)) (q (w 0x2d6c4ce825b16c6 0x1e6c00b80451042 0xef400987f1031a 0x22d46af4013802e) (w 0x194a121c017061a 0xafc3da88950612 0xa0c370821d0296 0x2d6c12d8b8d0686)))))))) (q (q (q (q (q (q (q (w 0x21043cd8017008a 0x4c3e6847f12de 0x22413087508027 0x37c1aa87b519b2) (w 0x90c34887f119ca 0xa0c1a0802705b6 0x96c6778b8d00e2 0x4c4018b5b133a)) (q (w 0x1e6c00b80451042 0x336421183a48027 0x297a130c4030f36 0x1143cd80a3118e) (w 0xe961a18013051a 0x9bc108834b0579 0x247c5ec8916877b 0x1c43b882bb0ace))) (q (q (w 0x298415080ab0f9a 0x1143cd857f077a 0x9bc1a1828d002e 0xaee0098261074a) (w 0xaec41d88bb0291 0x4c1a1804504c2 0x1b8416d82428293 0x2b8c4c582f106e6)) (q (w 0x96c0a487f107c6 0x1fc20a4c79b002e 0x1bd41748acb1a32 0x20841d781c90cd6) (w 0x50419d8013008a 0x12c43a8886306e6 0x1e6c00b825b0292 0x1bd409187f084c3)))) (q (q (q (w 0xbdc10e8b7d03f6 0x3fc52d86330c42 0x11413082c30f6a 0xafc1b9814112c2) (w 0x96c25887510676 0x1e6c00b814910c6 0x1d440a0812284c3 0x524431825b0962)) (q (w 0x4ea091c79b002e 0x149c3888841096a 0x2df410e802311a6 0x1143cd86f514be) (w 0xaee06a828d002e 0xf8c1d980990831 0xb7415d87b4874b 0x1bd41d782c3156e))) (q (q (w 0x200c1d287f10246 0xdcc15f875104c2 0x524431833b0962 0x4c00b879b04b6) (w 0x48e11785968027 0x1a4c243831909e9 0x526319863111ae 0xdb2117c23116f9)) (q (w 0x180c4f242618026 0x280437a87110566 0xa3c3f882731126 0x18c44308945077e) (w 0x196c32f866100e2 0x14b41da83090c72 0x4c40985d51082 0x210c06a883b092a))))) (q (q (q (q (w 0x98406187cd0206 0x30e2f187b50f36 0x2b3c17980f50e21 0x196c3a888cd04e6) (w 0x1f3418483711886 0xa341548141057e 0x2d6c431833b12c2 0x3540098813008a)) (q (w 0x77a139c79b04b6 0x1d4448a8199012a 0x1e6c0a0816d14b6 0xada022c0d5008a) (w 0x1b843bf8a610392 0xed432d8631008a 0x1ed41398cfb0f9a 0x17542f184011082))) (q (q (w 0x12543cd882104b6 0xa7c15b40458186 0x139422f8d3e8187 0x30e12980c281ab) (w 0x5b62c985250abd 0x40a022c045002d 0x1144c581df89a6 0x4c40984490f36)) (q (w 0x262c081879a84a7 0x94c00b4273808a 0x5c130827284a7 0xaa41588c1684e7) (w 0x313a147c38f071a 0x5bc43142b18992 0x179a158c2b102ee 0xa3c15842b38976)))) (q (q (q (w 0x134c12d8ae3019e 0x4c409882104e6 0x5c17680451316 0x12a415940cf8f36) (w 0x4c40988211182 0x94c1c682ed008a 0x204c3cd81df019e 0x5c022898b0026)) (q (w 0x204c41089e2819f 0x302a009c0cf0026 0x132437040cf8b16 0x40c2b88c3f16da) (w 0x5c5b48ae304b6 0x1144c5879b1042 0x4e13080130f6a 0x1c3a022c1a71a99))) (q (q (w 0x177400942538bf6 0x94e129871484c3 0x9ce26985dd0c5d 0x72147c6211931) (w 0x176c00942b1874e 0xade47f87008567 0xada15dc5d30025 0x27ec65f82d1029e)) (q (w 0x53e385819d06d2 0x15438082a714a5 0x2a2437f807d032e 0x664044870080fb) (w 0x674660807d022a 0x1f6385814f0e0a 0x63c04a8891120d 0x2d6c15a8a7c822b)))))) (q (q (q (q (q (w 0x16a40b942b786a2 0xe7c6a142c386a2 0x2c34161853f1156 0x351447d8d49063a) (w 0x6742ee805d057e 0xd441bd830106fe 0x39c24342c3831a 0x128417986550d1a)) (q (w 0x351416187530e76 0x224461b80291a82 0xadc4838d2b057e 0x674180807104fe) (w 0x29f412c8b5b06fe 0x23ec1e58d4900ba 0x634175835106f6 0x171c11040e78bba))) (q (q (w 0x1a1411f83390032 0x39a110c35111f6 0x9641108289022a 0xdfc1bd83cb14fa) (w 0x1dc3d240e786a2 0x1dc3f941158dc6 0x225c07342218dee 0xd441bd86010796)) (q (w 0x2842e38ade81cf 0xaa4150829b0032 0x80a073c35101ce 0x262c12d82f1131a) (w 0xd440b38862847f 0xa262498a2684b3 0x1ea4408897f14b5 0x188c3a242898512)))) (q (q (q (w 0x124c14486dd0e9e 0x134c0f8865d0276 0x18e4038818f003e 0x96410183a70462) (w 0xb741d1898b047e 0x5040b7833b12c2 0x5cc2b3886304b6 0xd440c6805d0982)) (q (w 0x674153828d01ce 0xa8400c8ae106ee 0x2cac000416f8552 0xa8400c816f05be) (w 0x6340f78bee82df 0xd44073816f06f6 0x5bc12880a882df 0x74073c18d01ce))) (q (q (w 0x1bdc0d7881482df 0x109450e41ef8ea6 0x156434c41f1873e 0x183c16f83a0847f) (w 0x9ca11fc351047e 0x10f41a6425981e2 0x96612c853884e7 0x325a144c07719fd)) (q (w 0x190a126c37f049a 0x264400a416182c2 0x1bda15bc3b30132 0x68438988150472) (w 0x208c0ce819f034a 0xbc463b419f8e62 0x17f457188368473 0xc3c2ef80131316))))) (q (q (q (q (w 0xa3c000405780ae 0x67c07f8a5b0c66 0x5040b181590ea6 0xba4147c7b71322) (w 0x26415b8805043a 0x15c3588c57005e 0x58c3a940578472 0x1d4a161c141030e)) (q (w 0xb46038809b0316 0x196c31882c30681 0xa345ac836f05b6 0x1f3c1a182871362) (w 0xa345f842c399f2 0x18cc0b288a30c42 0x26416886b10ea6 0xb0c03880930136))) (q (q (w 0x33e43e783430f6e 0xa3a161c33f061a 0x294c13e821d061a 0xadc402802f02ca) (w 0x9f411c887d0586 0xb0c0b28a53061a 0x315c1a2828a8473 0x8e616181650472)) (q (w 0x190410882430681 0x311404c86b102ca 0x3fc402428f9366 0x305c0cf85e10472) (w 0x246413783570ea6 0xb244ea8b590f6e 0x5944b083410efe 0x67e14780070016)))) (q (q (q (w 0x26c45eb80990415 0x1dfc19f8b5904de 0x67c02b819f051e 0x3fc4e9880480af) (w 0x1f3c41e850d033f 0x14c53681c90dee 0x1fcc145828300fe 0xd0c1a0864100ae)) (q (w 0x1dfc0b58753067e 0x8e64fb87b71046 0x67c145c6251a99 0xd0415f87f3035a) (w 0x208c3bf816b0ea6 0xa1c029821d0f6e 0x8cc11e893b0dee 0x15c11c89f7000a))) (q (q (w 0xa2c07f8972833f 0x1f3c1a787310342 0x8f449d86f7033e 0x1d4c11c821d0466) (w 0x15c3f9882302d6 0x1edc19f877f0b36 0x141a082bf13ee 0x29a45d08cf8833f)) (q (w 0x26741ac8c1a8467 0xa0c113802716b2 0x25c2113c33f0efe 0x2bc431882210d76) (w 0x9bc1b78b590cb6 0xd0c02b8227051a 0x1dfc19f87b70ea6 0x9a437b422193ee))))))) (q (q (q (q (q (q (w 0x88412581ad06ae 0x1d4c19f877f0f9e 0xcfc3bf88230466 0x258c4d98b588443) (w 0x67c4488221012a 0x67e1a0877f067e 0x109c3b8898f002d 0x2b3404286f7035a)) (q (w 0x267c41e806d0ea6 0x63411687cf0c52 0x1fcc4118343013e 0x1c0cf898b00ae) (w 0x2584358406d867e 0x18342af406d80da 0x67c4c580171866 0x28d400b406d80da))) (q (q (w 0xd040cf898b00da 0xcfc1ac8b5880db 0x1544037419f8efe 0x140c61942218cfa) (w 0x2d62113c25b00da 0x96c3bf80ab158e 0x2d64113817c8467 0x5f612d877f033e)) (q (w 0x27e06585e3013d 0x30cc26983551029 0xcb44ea88b50572 0x1dfc1a0809f012a) (w 0x176c1198071067e 0x100441e84270452 0x1b44a382a30dee 0x96c02b87f302fa)))) (q (q (q (w 0x27c2f183f4813f 0x27e12d806d0bb6 0x1c4c31380f10089 0xf44517813b0d7a) (w 0x30ca022c533107a 0x5bc619417d960a 0xc7c02285310a0e 0xa3402b87f302fa)) (q (w 0x2fbc37b83a716b6 0x19ac16e82110f6e 0x178c4c1825b0bb6 0x5f2022c7530bb6) (w 0x208c0e48b2b058e 0x5f604f833516b6 0x2b8c081823f063d 0xcd412d898b0cd6))) (q (q (w 0x19f449b806e833f 0xb1c53687cf035a 0x208c0be883d033e 0x2d6c06d87f30282) (w 0x1bdc3a9809f066a 0x2b8a037c25b00ae 0x262c41e81ad196a 0x6345bf86290f9e)) (q (w 0x1d4c37b804500de 0x2540428029003e 0x36c5ad86b104fa 0x13c0a08823066a) (w 0x96c02b87f3013e 0x1f3c0d680868053 0xa341de8a69008b 0x1d4c04e80cb14a6))))) (q (q (q (q (w 0x50402b882300e2 0xcec1a1809f009e 0x1be37b825b0052 0x1ac2043c09515ad) (w 0x13c037808502ca 0x2e32037c09f010e 0x1bc04f825b0556 0xa34154804481b7)) (q (w 0x36c37b80cb14a6 0x50402b807100de 0x96c014833b0686 0xa604f80870ea6) (w 0x2022c3bb1425 0x26c04380450666 0x23c04a86b10052 0x254c06f8a70808b))) (q (q (w 0x26c043804500af 0x23c04a86b10052 0x1be0b78c1a808b 0x1c0008891002d) (w 0x27e01480878016 0x1fe042807f0d61 0x7bc0d084d50e61 0x1ba06dc6f70ea6)) (q (w 0x52037c029002a 0xa400b417d8052 0x72419c8b8c833f 0x88441e80010582) (w 0x1fcc41b88230282 0x2c6c2d889528343 0x99c33c41ef8392 0x109c14c850d0512)))) (q (q (q (w 0x251445e81ef107a 0x18d41828303043a 0x3fc35d8a0f0516 0xb0415f82cb0f6e) (w 0x1fcc411877d0002 0x5f4402819f0342 0x1bdc06d806f0f9e 0xa4038809f00fe)) (q (w 0x4a022c0450ea6 0x21c358406f8c82 0xa402280930132 0x1fe18a8296808b) (w 0x7204fc85d0a41 0x17ec3f640db989e 0x17ec414417d8fea 0x67e0be839f1676))) (q (q (w 0x16820a7c14f0e09 0x8c400e41a1854e 0x1b740d486d883df 0x6fc0d686fc8423) (w 0x2d4c41941bf8422 0x88614f8b5c8423 0x4a113c4610025 0xb1c00942338bbe)) (q (w 0x8f644880128473 0x4a10dc59b0435 0x16bc009423f8b5a 0x99e2cd84668497) (w 0x4a134c4650025 0x16ac00942898b62 0xa3e2cd85e68517 0x11ca14bc2cd0025)))))) (q (q (q (q (q (w 0x166c4c542998b36 0xa9e52080128547 0xfd215bc3a90025 0x166c4da42b98b36) (w 0xb1e2cd85b88587 0x4a165c59b0cd5 0x166c06942cd99ae 0xb462cd8a1681a7)) (q (w 0x4a16dcd2b0025 0x166c5f742df93ee 0xc06495801285d3 0x5a062c59b0189) (w 0x1d400940178b36 0x2a62cd80a880eb 0x4a0eac1d50025 0x284009405980b2))) (q (q (w 0x14602880128143 0x22d2171c2e30025 0x7cc00943038b36 0x7ce2cd82e08027) (w 0x1b92121c59b0485 0x58c56d42e198e6 0xaa429b8102860b 0x57c5298203040a)) (q (w 0xb8a18ac25b02b6 0x2dac0b58b930546 0xc543bf83cb0a22 0xe4c275431984b6) (w 0x17840ec879f0b2e 0x2bac5da879311ee 0xfdc08185150552 0xc5450d831916d2)))) (q (q (q (w 0x634182825b0396 0x936154824c862b 0x254a18ac3150029 0x3141714227844e) (w 0x179431b431d84b6 0x21c672808a865b 0x22e0b18305065a 0x2da43068275189d)) (q (w 0x218c2f081770546 0xc1448e808705c6 0x89a13ac163062a 0x9d4573831d002e) (w 0x58c182808b05da 0x2454047838a8117 0x22e0b1808b0236 0x46e002808f1101))) (q (q (w 0x28e2113c42d1701 0x6943a642758846 0x2f0c00e43058e56 0x133c225804a862b) (w 0x2e94554404b93c6 0xc7610b89a50aee 0x9461078251182d 0xc8619083270019)) (q (w 0x42056c0ad0039 0x72008c76d035e 0xfa196c3651a4e 0xbe201fc18309a6) (w 0x60c01f84e9065a 0x60e0e182d2807f 0x53c0c18b3d0f81 0x1d120a7c4df09a6))))) (q (q (q (q (w 0x247435041839982 0x6744f6816f1512 0xfc26f84d30306 0x53a169c1b7029e) (w 0x24743b6432d82de 0xb4c1968a8913da 0x137c2698183033a 0x1f40b7403f807e)) (q (w 0x53c26f84d3007e 0x1c2c0d98726807f 0x134c01f89cd0dda 0x6ec648403f89be) (w 0x6ec378407d9992 0x2e444f414f8e56 0x60e15985048173 0x23c04a8a9d0ed9))) (q (q (w 0xb4e5ab801c8377 0x9aa196c15f0571 0x9fc053426b812a 0x2dba053c15b12c2) (w 0x7fc28a815b0efe 0x14b400b825b16d2 0x178c19682290462 0x7b60f68998868b)) (q (w 0x18345b442bd857a 0x13c420387e6869b 0x196c331891f116e 0x1ef405c87ca86ab) (w 0x4ec249835506de 0xf5c26981f70cba 0x91415282470eea 0x37c0ca819d057a)))) (q (q (q (w 0x1b841a189d501a2 0xcb4300815b12c2 0x1c412d81d7051a 0x29c205cc0890136) (w 0x18e413580b90406 0x178c196891104b6 0x5bc00e8017068a 0x14b406e81028173)) (q (w 0x96c31c826b0322 0x34600b85e30136 0x57c50c81d10c85 0x17ec40d40dd922a) (w 0x23d45b58b570206 0x64615482a10696 0x18e4053826b1455 0xaa40c8801704b6))) (q (q (w 0x29e0c680dd0172 0x29e053899d002d 0x218c547896714dd 0x2ce448d837f031e) (w 0x2e4c66f41918552 0xaa459c819116c6 0x75e5c980168323 0x56c574827f00ad)) (q (w 0x144c3b78103076e 0x75c5378b6b0722 0x2540c680dd01a2 0x25a02bc34b0322) (w 0xa8447a8b6b0206 0x29c0c8834b00ae 0x63c1be40578172 0x25e0c6833f05d2))))))))) (q (q (q (q (q (q (q (q (w 0xb0a0ebc3190435 0xdfc0c7833d0776 0x40c04b827b06f6 0x2540c8805703ae) (w 0x3440c680dd014e 0x96c00b40578172 0x12c2053c283012f 0x652053c0a704f6)) (q (w 0x3141b380d702ee 0x178c0b1877f0682 0x25c05380570172 0x2ce40358c4e812f) (w 0x12c400b81030216 0x8a404480950a5a 0x1f42053c27d04fe 0x29c04b40dd8bf2))) (q (q (w 0x25e02b80b901a2 0x29e00b8163189d 0x57c19b826b13b9 0xd4c05340d182b6) (w 0x2cfc17e870c8217 0x57e54982c716b2 0x71c0af80ab002d 0x6740858367039a)) (q (w 0x3461a180d1032e 0x29c068814d03e5 0x15e05c8057012e 0x206a04bc01d0baa) (w 0x14442fd80a78d5a 0x84c068c7830a2a 0x72085c219042e 0x134c085415f8116)))) (q (q (q (w 0x63e456801c8217 0x1eb4090c1211839 0x98411988230ed2 0x1ca40de83430576) (w 0x145428b860f06b6 0x64549810b1016 0x17f410b82190426 0x34428a8511014e)) (q (w 0x6610b82130432 0x2c82053c0ef1125 0x2dcc3b640d18032 0x64627e82f88217) (w 0x161a0e6c4c50825 0x272c0e641d78d66 0x3640928025005a 0x19ca0e6c019061a))) (q (q (w 0x7ce00c85f718fe 0x740f9858f186d 0x494012802b023e 0x114c14c811f0972) (w 0x73417d8267071e 0x4940168025130e 0x84e00c830d01b2 0x110400e854703e5)) (q (w 0x99c14c838f0426 0x47c25c82fb0056 0x4940168025130e 0xaec00c830d01b2) (w 0x84e1ba884483e7 0xb44c882890001 0xc3406c8125004a 0x7ce0f9830d051e))))) (q (q (q (q (w 0x85e22082490a95 0x85c22985290039 0x7cc57483cd0baa 0x264401582fb130e) (w 0x3640928025005a 0xb624781cd061a 0x1592008c0110cd9 0x27aa0e6c201040a)) (q (w 0x3643648019098a 0xb60168163005a 0xb4a06cc1c71689 0x774027838112be) (w 0x66c00641f38032 0x7740c0835d06c2 0x7cc00c84ab00ca 0x474092812f0266))) (q (q (w 0xe02032c18d000a 0x47409881dd048e 0x2aca092c18d000a 0x49450f812f8032) (w 0x634002811d0262 0x4fc0318320824b 0x1408e81dd024a 0x18e00c8065031a)) (q (w 0x4960ee802106f1 0xde40928d070019 0x18c074812d03ba 0x640c68005023a) (w 0x4740ee819a80c7 0x18c097818d000a 0x904123828480c7 0x4bc0b88321027e)))) (q (q (q (w 0x15402781dd06c2 0xc8450f41258032 0x7400c82870536 0x18c0278055024a) (w 0x634002811d00ca 0x18e00c81e2809f 0x19600c804914dd 0x12aa08ec0190731)) (q (w 0x644d241258032 0x4be00c8436825b 0x2882098c0191105 0x6400741338032) (w 0x3600c800c801f 0x1812004c0190011 0x640f2413f8032 0x77600c84b882e3))) (q (q (w 0x1b520f1c01913d5 0x6453641e58032 0x85e00c8a6883e7 0x2d5a10cc0190865) (w 0x645b6421b8032 0x92600c8b628453 0x132133c019173d 0x6416d404d8032)) (q (w 0x9f600c89e284d7 0x111a13fc0190eb9 0x640bc42858032 0xa1e00c8b3e82f3) (w 0x2dea0b5c01902d5 0x6403542998032 0x2d600c80b480d7 0x4e215ec01915d5)))))) (q (q (q (q (q (w 0x640a141398032 0x73e00c81ce8287 0x95a161c0190c51 0x6416742578032) (w 0x72600c81c8858f 0xcc2167c0191665 0x642b442d38032 0x10600c804085b7)) (q (w 0x9920e0c0190381 0x6406a42658032 0xba600c8c0881ab 0x4a2025c0190095) (w 0x6419041298032 0xdfc1a8824c8033 0x23bc541424d8552 0x222c2fc80a085fb))) (q (q (w 0xc663aa85fb0e9a 0x5bc16085070745 0xa8414d8a8d0632 0x27cc55b85f68633) (w 0x1f5407f8d008643 0xcc62f0816e865b 0x2d6a0a3c54d028d 0x17843ea406b80d6)) (q (w 0xa34174433d873a 0x1aa174c30906e2 0x51c3ed825b0802 0x2674038833c80d7) (w 0x51c3ed83870706 0x1eec03587210346 0x2e4c1248b5a80d7 0x1ae0a387db00d6)))) (q (q (q (w 0xc246808bf90d1d 0x17543ea87e101fe 0x51c3ed825b0bc2 0x1eec15586e7035a) (w 0x1ae3c4806b0552 0xba439081bd0fad 0x1a3c33284df09a6 0x1f841c383830906)) (q (w 0x5bc3dd87d50baa 0x68e0a387db0bc2 0x1c1c3eb81d301a9 0x1f840d184a10936) (w 0x1cfc2f087d50baa 0x1ae0a387db00d6 0x1ac06ac5f90fc5 0xaa459a406b8566))) (q (q (w 0xbec5798441087a 0x1a240cc8659111a 0x1f5a0a3c09b033a 0x106c21e84a1143a) (w 0x3bc44682fb0e0e 0xe0c34481990cb2 0x1eea04dc1470136 0x165c14682a906e2)) (q (w 0x13d42f9841b0a66 0x237433286930d8a 0xe0c24d84830d1e 0x237415641a3870e) (w 0x76438387bb0656 0x68c3eb81d3087a 0xaec3f081470136 0x1ac17683830236))))) (q (q (q (q (w 0x1c40a082ce8137 0xe1c1c1839d030e 0xaa4139414781fe 0x6b40d787bb0fae) (w 0x67431c808d0dce 0x195c5d5821d028e 0x3fc680868f0c4e 0x26e3ea809b0e7e)) (q (w 0x106c29983250dcd 0x102c202851d00ee 0x340434588bd0d52 0xe241c2838301fe) (w 0x51e03587d90faa 0x102c0d1c21d0c31 0x1a2c32b88bd05ea 0xe141c18d010d1e))) (q (q (w 0x102c0d1852083a7 0xe0c34588bd0d52 0x1f820d1c389070a 0x2b3c3eb849b0576) (w 0x3c59581d483b3 0x14cc1108597054a 0x1a9c290851d043a 0x25420586590cf6)) (q (w 0xe241c281d900e2 0xe0c1c381a30906 0x76656a83fc83ab 0x71439080b50fad) (w 0x1eec37383710372 0x76414682a90556 0x147410e85330442 0x19ec33286a70a42)))) (q (q (q (w 0x75420d84050d02 0x74c07780f50e0e 0x1f4c0a3873f0236 0xe141c187d50136) (w 0x1ac3ec82ed0712 0xa0406a409b84c2 0x1ac04d80d58546 0x9843ea409b8f12)) (q (w 0x1cfc11d839d01aa 0x23dc038808d1712 0xe0c4ce8c0b182e 0x96c03582ed070e) (w 0x2400780d28373 0x7742eb83210576 0x1f8c12d83df01a7 0x96c0678290838b))) (q (q (w 0x74c0a181c483a7 0xc2418387e10e0e 0xa7c15482a50f76 0x1e2412d83df0372) (w 0x26c03582ed0806 0x1f8406987068287 0x15bc3dd8309060e 0x1f8c14f82a9054a)) (q (w 0x26c45085970b22 0x1d643f040d384b6 0xaa45b487bb0612 0x1ac1768c0b019e) (w 0x35413041b984b6 0x1a9c29082ef1a02 0x34c20d84050cf6 0xe141c181a30372))))))) (q (q (q (q (q (q (w 0x1ac3ec809b0712 0x26e0a187d30f12 0x58c069c28912a5 0x9840a3873f164e) (w 0x400b82c10392 0x2206ac09b0806 0x72418e8099177a 0x5c16087e3047a)) (q (w 0x26c3ed85fb0002 0x3543e982ed061e 0x1f82035c78900d6 0xaec3ec809994c6) (w 0x26e1c483830566 0x1b9c3eb80d10e0d 0x6b40d881a901ab 0x1aa415d80988287))) (q (q (w 0x24640778c390d16 0x1f743ec83890706 0x1e2413087d500d6 0x1aa404d409982c6) (w 0x26439f832d0d16 0x26603587dd04c2 0x26e00b83e315c5 0x26604c82a30f12)) (q (w 0xcb468080a70e7d 0x77c00b40a78f12 0x1e2403582610546 0x298c2eb87e0828f) (w 0x1f5c424867b0d4e 0xe241c28383028e 0x1f4c03587dd0fb2 0x6f453c41478132)))) (q (q (q (w 0x1f5c39088490846 0xe141c184d309be 0x68e3f180e70f76 0x1f5c21380a70dcd) (w 0x19fc3468849080a 0x1ac3ee83850706 0x29e0a380990fa6 0x25432c815b05c5)) (q (w 0x235c196873f0236 0x18e4038840b0cf6 0x1f4c3c482ed070a 0x148410e81470132) (w 0xe0c1c480a70d56 0x17ec2fc87db0fb2 0x2643e981470346 0x2563c4806b0fba))) (q (q (w 0xc1c03b884901a9 0x1a2c5fc839d117a 0xcb407f81430d1e 0x39c05c87bb0e7e) (w 0xe1c1c283830faa 0x2a404a806b0fba 0x2542f0878905da 0x5c12d85f90fc6)) (q (w 0x12b432c406b8f12 0xf8c2f0891705a2 0x96c03587d305e2 0x1e242fc80170fc6) (w 0x1ae04a82b3012a 0x25603582330f45 0xa344888b8d043d 0xa042b387dd04c6))))) (q (q (q (q (w 0x1f8443d87d916d2 0x1f8c12d85d90bc6 0x2543c485f9002e 0xe0c1c4806b0f46) (w 0x32040b281fe80d7 0xa8c04ac22d146a 0x1d9464040998a32 0x15fc0ef40a7946a)) (q (w 0xa205cc5190546 0x1ba42ec86230936 0x1f9c3f280a716fa 0x18e42f2818d192a) (w 0x159c2bf810315f6 0x96c141828d16d2 0x9546a88744814f 0x214044839f1902))) (q (q (w 0x2ec211865d0fee 0x1c414680b9014e 0x2bec141856707ae 0x2da457185e50c72) (w 0x28d404c825b0206 0x63428c82a30afe 0x2261cb833a810b 0x7204cc2b90039)) (q (w 0x1b3c5ee40a78206 0x294c26582a50922 0x2aea05cc25b15c6 0x72020c19d0082) (w 0x96c06240d58172 0x50e00e80e7802e 0x4342cb83b90921 0x157c08180cf0392)))) (q (q (q (w 0x1c23185e10546 0x1b84073877f01ae 0x7400b83e30bca 0x1dc3688192819f) (w 0x2e437c87d1024a 0xe9c155828d0552 0xca4020801d171a 0x23243aa85070bae)) (q (w 0x5040ac816502c6 0xfa41f085e5019e 0x17e400b83e30fea 0x49408780d48083) (w 0xafc2be83470e2a 0xcec2af88bf042a 0x1ee428385d70596 0x12c43aa83e10bca))) (q (q (w 0x56439981410082 0x5c1f481651192 0x5c16c80cf0bf2 0x26e2020c017148a) (w 0x1c0a1407780e2 0x33e497801c8173 0x13242f280710172 0xa8a06ac0170bc2)) (q (w 0x18e44ee8ae30462 0x5c06a89a9003a 0x97416c40d580e2 0x5c06a83e9003a) (w 0x2b1c3bf828681ab 0x392055c25b0156 0x83c04040e588ba 0x1b940d3873c8103)))))) (q (q (q (q (q (w 0x205a073c1bf0e0a 0x70c399810389aa 0x6ac081410d836a 0x4343e881cb0eaa) (w 0x134402587828207 0x1be45428cc30696 0x33dc0db81b3102e 0x4343e881030e66)) (q (w 0x127427a404b833a 0x4360f381a08207 0x296c03881410155 0x8f462a41438d76) (w 0x2c0b28007028f 0x56c0c1807482b7 0x5941348007047a 0xb14121415b8016))) (q (q (w 0x218a0c1c15b02ca 0x254c41f801d069a 0x56c00585e10546 0x68606f818302ca) (w 0x4842af87591079 0x218c12d83430c1a 0x20443e581bd003a 0x137c269816f0e5a)) (q (w 0x254c0d08801107e 0x37c16487b30306 0x4860ad81650016 0x4840b28c55010d) (w 0x307442986ba8243 0x2ae055801c82b7 0x3ea001c06b0005 0x1ac1fd40fb80d6)))) (q (q (q (w 0x1ae03582268307 0x2a820d0ca750039 0x2c02741a3831a 0x13e18b80648017) (w 0x21f202bc08b00ad 0xf941d8800500aa 0xf940f1830d0126 0x26dc0f140558126)) (q (w 0x15430988690a5e 0x741f280050126 0x201c66681f080ab 0x201c38a80f500cb) (w 0x29cc0b088c88117 0x24e045801d1202 0xffc4648a7500b5 0x21b40b180730b4e))) (q (q (w 0xe7c276840507ae 0x22c049801d038e 0x109453c8807084a 0x1c453c8bb880b7) (w 0x16e403842500b6 0x16c3aa80ff05ad 0x1764109405b900e 0x247c34988710117)) (q (w 0x13b43aa80331772 0x1f4440384250146 0xce02d87b9031a 0x247c349808b09e9) (w 0x1c4485408b89da 0x201c212808b1772 0x22e019805b0f72 0x424045409381de))))) (q (q (q (q (w 0x1ee4019809300ca 0x224004403380b6 0x8b41888c3f0586 0x178c15181de80b7) (w 0x9412d823300b6 0x9600e822d0c72 0x2a2c1a782db067d 0x6744f8405b829a)) (q (w 0x1d540d887d080cb 0x22e211835e8113 0x24e18580f11479 0x28e14e829b111d) (w 0x3be087803504f1 0xfe130803f0081 0x3c613084d30081 0x4260ce895d007d))) (q (q (w 0x72027c04f0039 0x32bc01f410d821a 0x5341ae804e829b 0x1b7a027c145007e) (w 0x5366488a8d034a 0x5320d2c19d0159 0x13e078804f0212 0x102084c305101d)) (q (w 0x9840d2804f06c6 0xfa027c14500ca 0x3c402788b112be 0x414005801080cb) (w 0x3c402788b1007e 0xc9c5d38b1e8017 0x420a6c8b106c2 0x54e458815702a6)))) (q (q (q (w 0x55e259810f1589 0xdfc00882710031 0x5341e4849108c6 0x2c0a98139026e) (w 0x5c426e84b302ae 0x13c458803f033a 0x72005c06501e2 0x85c00e40198146)) (q (w 0x2400680108147 0xd8400c8378801b 0x38c032819d001a 0x13c01f88b10016) (w 0x6740cd401181e2 0x72008c011007e 0x44193800d0092 0x22c401f800b01c6))) (q (q (w 0x57c078804f00ca 0xb940ce81988017 0x24405b400d8232 0xeb44ad401180d2) (w 0x1a4033811d0012 0x9142f2832e8033 0x3bc09e80bf0bae 0x43c005819d006a)) (q (w 0xfc27e888e807f 0x644006800b033a 0xfe006800b033a 0x34005819d0321) (w 0x9fc0bd81568093 0x4dc0758018809f 0x223c01a80ef027a 0xfc024810f009e)))))))) (q (q (q (q (q (q (w 0x66006800b033a 0x67400c84fd04a9 0x4200cc00d0016 0x49412a888f006a) (w 0x34005819d095e 0x18c07340118032 0x4417c801999e6 0x10a008c00d0016)) (q (w 0x34005888f04fe 0x33ca01fc011079e 0xfc01a82f900c6 0x6201ac00d0016) (w 0x3b200cc00d0016 0x12bc13c813709aa 0x1c0ce8019021e 0x211c00e4019806a))) (q (q (w 0x17942eb832f048a 0x674087813d01de 0x6444782f9006a 0x4409f800b001a) (w 0x460448816801b 0x1d5200cc1bb0039 0xd4c0c040359a26 0x55463e403f81d2)) (q (w 0x19c1ab826d0216 0x95417c800d033a 0x102024c00b111e 0x554130833f06b6) (w 0x13e379800b04aa 0xf4080824502f1 0x414071803f001e 0x674027810b02a2)))) (q (q (q (w 0x223c12a82f9001a 0x39201fc0490016 0xf408e800f058a 0x54408280e30932) (w 0x1a408581250252 0x223c024803f00c2 0x2c0ce82f904aa 0x1fc031800d801a)) (q (w 0x1354021403d8016 0x57c005800d007a 0x16c4f6814e8017 0x41c387400d833a) (w 0x58c0db86c3032a 0xa5c02d872b001a 0x3600b8001033a 0x7844af8a491735))) (q (q (w 0x6bc0d586f10e1e 0x13b4006874d0212 0xa5c12f80c0801b 0x338c66881bd0e56) (w 0x400b800d0f92 0x2e6a006c19d09da 0x1e1c1e582d30542 0x20da01ec1d1003a)) (q (w 0x20ca01fc49b0576 0x105c41b821910e6 0xe6c1cf87ed0576 0x12415988288093) (w 0x11a4038869510c2 0xc341845908da 0x1aec00d8773008e 0x296c0648017090e))))) (q (q (q (q (w 0x2374242869d0c4e 0x3fc00684f10d26 0xf43a6818d0f62 0x5c01f80150ffe) (w 0x2c5a001c0150ffe 0x129c41b84ed0bae 0xc0200ac0030e1e 0x1a742db86571476)) (q (w 0x84200dc4f1044a 0x17cc20d853312ee 0x233445b86c50206 0x1ffc07a82f30caa) (w 0xc2c00a800d04c2 0xc387803b106e 0xafc00b818d0f62 0x7400b82b30002))) (q (q (w 0x56135801c8007 0x7201ec2810039 0x11e313803f8286 0x7454388530285) (w 0x13e042801c8093 0x72001c003101d 0xa7c128405b95c6 0x18e14e808080c3)) (q (w 0x19607f862514b5 0x19e57a80f30fe5 0x1be2034cbf70039 0x4cc09d40338066) (w 0x4ac0c28a1c8103 0x9d2042c49b0846 0x72044c2370aa2 0x95c1bc40b7909e)))) (q (q (q (w 0x36006880e8183 0x32620c888910f9 0x236220808d0245 0x72071c11b0039) (w 0x150408840e582c2 0x72074c43d04fa 0x9ec00e408f811e 0x3b60f9801c81d7)) (q (w 0x72077c9470039 0x86c00e40f194e6 0x3d65a4801c81e7 0x72080ca9f0039) (w 0x30fc00e410398d2 0x41e51a801c820b 0x72026c04d0039 0xa1c00e410991fe))) (q (q (w 0x4460b5801c821f 0x7208cc2bd0039 0xbc400e411b8802 0x1ee03d801c8247) (w 0x72092c5230039 0x1cc00e41298586 0x296052801c80e7 0x72095c1fb0039)) (q (w 0x30c00e41338392 0x4de0e0801c8187 0x7209cc22f0039 0x11400e406d80da) (w 0xa6014801c808b 0x7209dc2210039 0x36400e413d8296 0x186030801c81b3)))))) (q (q (q (q (w 0x7202bc0570039 0xc6400e413f849a 0x26e04d801c8287 0x7204ac0950039) (w 0x23400e414b9716 0x326064801c811b 0x5b200ec0630039 0x22dc27740638ae2)) (q (w 0x53629a85f30d96 0x2320a7c26100b9 0x181c464408d9a42 0x3660e380d901e2) (w 0x1cca078c15d1851 0x354a06cc01101b2 0x10a0a9c44f1a42 0x3c44dc40b5816a))) (q (q (w 0x3c6521805501ea 0x20c2008c5fb0021 0x27fc3de40338066 0x1f3c3e082551996) (w 0x2bec1f186990f96 0x1ab405385650ace 0x5ba07aca450546 0xfa4166415584c2)) (q (w 0x311c103814718aa 0x2845b58d07187a 0x55e0538a4501fa 0x2644428823503ad) (w 0x874017828d0a3e 0x338469d80cf03fa 0x1f1c02886450a6a 0x17fc3e587cf0f82)))) (q (q (q (w 0x29142a6860102aa 0x9544c880c682bb 0x33c0ac802f051a 0x14d40558ce11a76) (w 0x1f3c3e087c700a2 0x3d40ae81570f96 0x68c24b40c7948a 0x30f444786e5051a)) (q (w 0x14d403c813d18a2 0x44c3e787c10f8e 0x31e52280c7031a 0x16042de85bb00d5) (w 0x21844a28b79049e 0x356c29a865f0cc2 0x1fcc3b187e90fce 0x1ab42b38c8f0fde))) (q (w 0x354528406b8546 0x1acc1cf891f00ba 0x33e29a8a3f14b2 0x17414680d50325) (w 0x3140248141188e 0x1ecc090874f01f2 0x7ac369148a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,128657894416490),(4,98967590600839),(5,1761313),(6,128657893703713),(7,98967590600851),(8,9298167925029865349153),(9,8670834484396086411328),(10,103365368561778),(11,1917043),(12,8265006123571307733025),(13,22655884857133824088731195042960008015871473877014),(14,1058472368484491409),(16,12953460909),(18,129207717257351),(20,136355213598840),(22,14161666199),(25,623991300930314549796964786208),(26,9298023791149957742625),(27,139104932995265),(28,1917111),(29,2040042),(30,139104396075234),(31,10552596003906742648863),(32,16913195123),(33,864778000343892001),(34,16644169848),(35,15975938761577350823967),(36,71027601928593055271878687),(37,138546786869273),(38,1085453832127914123),(39,8670897556779759968359),(40,1058451475145834560),(42,1695883),(43,1117019712724918387),(44,106115020046450),(45,15772434634),(46,14362787926),(47,1116998272919207993),(48,132506587676845),(49,72846451641924333822361767),(50,26296165943667166837727258),(51,106394622638951579467309088),(52,96768432914471),(53,2765619114740779255525501550871701562568744992),(54,1117019162834845816),(55,93468824330354),(57,87421510426759),(58,1017928976453288050),(59,80273610948623),(60,9150666050926625734753),(61,12282224775),(62,54408008319310177917214753),(63,105563720744993),(64,68009604453651418717520008),(65,13892706439),(66,2454451365810391832186183173267483),(67,1917075),(68,279806791481530298336880934944),(69,63472774930821286742712334),(70,132505044172945),(71,10671480971),(72,9731956871),(73,36572035410388216220696601),(74,129207784366247),(75,1040449173210783859),(76,100065894031475),(77,15168299123),(79,1292589724481404966),(80,106115020177522),(81,106114953126023),(82,9298212961577371836588),(83,138554573152482),(84,1139510772894089331),(85,15771844750),(86,106115489857681),(88,15771967630),(89,113812339679296),(90,72846082531392577216839713),(91,132502560841870),(92,100065893998707),(93,34156139261164601313984526),(94,1135035758756839558),(96,58337607564905675626848391),(97,132506923622573),(98,819748601005752435),(99,74962256311734760719499328),(100,8486434630092149047438),(101,927828394523099279),(102,534854176828936409132123234440),(103,3691698164114897843711563568635978),(104,139103321661585),(105,8634004066435935060082),(106,14429347855),(108,76170591641841909302042652),(109,9298217464626706350234),(110,138551350943808),(112,76473745654660274002067614),(113,1058472368484376715),(114,10738720907),(115,864778000075456545),(116,9298280541963685732559),(117,11879669903),(118,869293696142942354),(119,127005405561001),(120,113811735699590),(121,106114953126030),(122,5030631863955578476505134749196320),(123,9150449851754554531870),(124,9150666030035837517881),(125,1012721392360838498943123038222),(126,1581229),(128,99516473819279),(129,11611021454),(130,132503433461929),(131,15772434571),(132,87971601793169),(133,67706930159792552986853409),(134,136902150922385),(135,98967590600846),(136,12080898187),(137,16107626608),(138,7600878292668978028559),(139,15772434637),(140,132506923311264),(141,132506654687401),(142,14228750536),(143,963870386419859607),(145,127007485935751),(146,12685017243),(147,517519691585273118271856623762),(148,1085468127524110502),(149,932343540566245522),(150,2072776),(151,123709286916303),(152,977397681265098894),(153,132503232209073),(155,11812348046),(156,129208119599239),(157,132506923147430),(159,132506856202400),(161,106114751643678),(162,12953460881),(163,1058430584089526386),(164,710640149700285549333606301718),(165,127006546411689),(166,36574175471427284732870712),(167,12214747222),(169,132506251952273),(170,16980123762),(171,1135039063264862322),(173,299607786041985620508739362830),(175,1761439),(183,16980295873),(185,9335151511563211866284),(186,139104060088490),(190,138554170261582),(193,15053052125886106181711),(198,1581239),(199,113810192195738),(201,19647110820264355939172366),(207,9298212981920081043527),(208,11476811910),(230,1058456972905496710),(231,8892344070006086434985),(237,113811266019463),(242,98968060395688),(245,138554170409056),(246,9335137998012530639016),(247,15503515783),(252,36572404390318332344270870),(254,194621209395299),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,11342766215),(260,92918531571846),(261,95117554827398),(262,99515601338502),(268,132505379938511),(273,10671497359),(276,100617327837352),(277,7084369466306188484638),(281,1499250),(282,8855365002463449587776),(284,12148170866),(286,98415552807026),(287,15235440754),(289,932344090925940851),(293,15235178610),(297,138554169819160),(298,1008911880251736097),(300,1013393482733314071),(304,1761394),(306,15100747921),(307,98967590625448),(308,14161174642),(315,792356587177400500631468638240),(322,132505379938449),(324,14161436786),(325,134704335839346),(327,1117019165787865203),(328,136905037275306),(329,12987052816778589241376),(330,19647258430245742634549270),(331,12013690994),(332,100616723824797),(337,15436898419),(339,1058446528081911922),(343,7261716728910819167369514036420638),(344,15771820167),(345,1892466),(346,15704875163),(347,13557194866),(349,2039922),(352,1917109),(355,9187564032779678744752),(357,846776797584769139),(362,4543710409148386094868209466605594),(367,100616723710066),(368,9150449851753615007760),(370,10671480967),(373,963870386419859479),(380,1008911880251703329),(382,51512615428902368443526764086327394335),(385,950359589014364275),(393,711654513233231905),(394,16980467869),(397,58034195383254618657267743),(399,1080969475833340048),(401,126457730220171),(405,12618117929805699014681),(408,16980435137),(437,888878731603387024313852297264),(457,1008923428546789520),(458,96768433021074),(482,1035947225669755014),(494,1035945575999725773),(507,129207784546474),(536,1035951623716331725),(545,5718927555996428787734),(598,139104127107219),(642,15705358563),(682,936862535436583047),(702,1135039063399170220),(740,8892398124748231852202),(767,217711624732778),(778,129207784284314),(782,15772303499),(784,3449143),(787,3547423),(790,1417387),(792,3383583),(795,819735405792378934),(802,3252579),(811,3547447),(814,1080987069696835665),(818,3547457),(822,711649014735487006),(830,34155069322960886986653713),(854,15839617250),(856,1116972981198831736),(860,34155069304946488477171729),(861,10551929453568162258958),(885,12282290311),(887,12617883795),(889,1400971),(940,2040035),(943,864771402066083904),(950,1008886590141939808),(959,12148097178),(965,129207784259739),(968,12953403549),(1055,138554572169328),(1060,12322934001327489499206),(1072,3449209),(1095,1008911880251637793),(1106,103914385932352),(1115,3514721),(1116,176478126538784),(1130,16926990787607296603275286),(1133,26599578080272879938953242),(1141,9150593984536427307062),(1143,9150593972441799458873),(1167,3383631),(1190,10335445067),(1193,1053957775351300234),(1219,113813212414094),(1225,129207784038539),(1228,1139543212648317098),(1237,1053955573241077907),(1244,80273879416966),(1246,9298023808193931870364),(1248,1085481323139809415),(1250,9298023808193931911324),(1252,1013416029702013078),(1258,98416425255046),(1268,138554573168812),(1283,132506722107561),(1301,9298240006262598221958),(1302,11879653521),(1304,136905372598441),(1308,29319698112943136233275424),(1313,13892837519),(1314,1925291),(1318,299615645646426784365235789894),(1323,1013416031648391321),(1325,10551929453568162258970),(1330,61056435924611024069853206),(1343,14094516363),(1344,3579060207452397232153),(1363,8486466157489234174016),(1366,1085495067505336465),(1371,12416622762),(1390,58034047809302028981575737),(1405,16979935389),(1418,1117015867252736089),(1425,127004197232670),(1447,9298240006267967209642),(1452,1116991675178483832),(1461,124806650757288),(1468,13872496542763753201720),(1479,8486430102296889712670),(1480,1049465169229775018),(1483,124806986301610),(1490,16174686381),(1492,16174817457),(1501,11409891470),(1522,132506923409578),(1523,13624639658),(1545,129206173704365),(1549,138555110015096),(1551,138554170064950),(1552,128655746375744),(1556,113810125045910),(1557,106394622638968621897539616),(1558,11611095182),(1566,11812552870),(1569,26296202859679909463449626),(1571,11812552859),(1573,11812397191),(1574,15772123290),(1576,129203757523079),(1578,15772041370),(1589,9150512907648506642489),(1604,138554573144176),(1624,9298167906338033598497),(1625,138554169868318),(1628,1058457524204880006),(1646,129207784521867),(1648,11409866894),(1653,1445717609303105568),(1657,864778000343957537),(1658,138553498427488),(1667,12953460905),(1670,100617327558790),(1674,15771943054),(1679,8855364983771751915550),(1680,16174686353),(1681,16174686377),(1684,96723215973969593341706272),(1693,11812552846),(1699,15839617226),(1709,1441281077737357344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x101c5bc85bb0305 0x18c448f886101f6 0x17432d865f01aa 0x1c9c47780491ab6) (w 0x1ea43a288090ed6 0x33e1b48255019e 0x35435e80471009 0x108c146808b0b0a)) (q (w 0x1d4c40a8c470996 0x1ac06787b700da 0x15941eb83e301ea 0x2bec12a86ad0ace) (w 0xda452282a3014e 0x33ac6ad4047818e 0x1fac406806b8612 0x3d402387af105e))) (q (q (w 0x159457d83e304aa 0xda452282a3014e 0x20c1024047818e 0xf8c06482b700b6) (w 0x1f92045ca450646 0x1e943a0804904c2 0x33e045836918d6 0x356526839f029d)) (q (w 0x1d3c07c80491001 0x3d61b487b304c2 0x17424d839f1471 0x159c6a383d704c2) (w 0x17206ac0d50846 0x1d1447782610092 0xfa07dc3690f52 0x87402e839f013e)))) (q (q (q (w 0x1d4c0148ce104c2 0x3d452280d50f6e 0x1ebc035882e8053 0x33c07a80fb0052) (w 0x17fc12a864503fa 0x29142a6860115f6 0xa602380c706d2 0x3ec33188b700cd)) (q (w 0xa3412a836f01ea 0xd041a1812502b2 0x984125805d0676 0x11c0458029014e) (w 0xa60638369148a 0x2ea01fc04f0225 0xfc40687eb0846 0xf5c1f18071051a))) (q (q (w 0x15942b38d15187a 0x291415186ad012a 0xa411980290226 0xa8c119808a8053) (w 0x31201fc3e300b6 0x1594023c4ad0992 0xa8c02dc6ad014e 0x176401482bb148a)) (q (w 0xc0c4a940298052 0x1ae3bf83410132 0x30b4045cbbb021d 0x1c405dc77f013f) (w 0x31e52d86bb0282 0x47a067c029002d 0xeac0188131019a 0x91c09681f5071e))))) (q (q (q (q (w 0x81c1308a2d048a 0x804133808303b6 0x55426f80870582 0x1bcc31680cf0052) (w 0x8f413480748063 0x341c0ed80cd8342 0x1bcc316805904ce 0x17ec18487d080b3)) (q (w 0x126c45c82770036 0x98402e828901fe 0xce40ed8059051a 0x460d820104ce) (w 0xb0460f81eb1966 0xa42828031010e 0xaec379862d019e 0xa2c0b9401b819e))) (q (q (w 0x419c833312a6 0x33c379801b0c5a 0x21446d40318052 0x32cc60d819f0936) (w 0x307c64481eb02fa 0x98402e8031010b 0xaec01480cf0036 0xd645f3401b819e)) (q (w 0x8f404180c90116 0x33c01482c10002 0x522018c0550036 0x31c07f8253093a) (w 0x9840fa805d024e 0x40c07e845302b2 0x22c4c38417185a 0x4ac041802f0056)))) (q (q (q (w 0x7ac6598001017a 0xc404382c1183e 0x6c067802900aa 0xbe06782608057) (w 0x18c407c869300cd 0x222018ca5b1886 0x1ec44758535073e 0x1ecc3db87af0f4a)) (q (w 0x126c0a6406780ba 0x1d2c3a98d1f01ee 0x2a9c51c40898e9e 0x7e41eb87bd046a) (w 0xcfc24d834314ca 0xc407f814100da 0x415f80670112 0x50419f403180ba))) (q (q (w 0x3fc0fc82d50686 0x1d1440a87c111de 0x415f80310f52 0x1c4034403180ba) (w 0x5bc15d803080cf 0x6c0678029005e 0x21402e40318056 0x1aec03382f680d3)) (q (w 0x19e32b862701fe 0x27141b78c211149 0xca036c343051a 0x7ac001810d0bf6) (w 0x199403680668007 0x25342444067857e 0x19c340868f1092 0xc22180ff067e)))))) (q (q (q (q (q (w 0x108c07f8a8104a6 0x5f46598001033e 0x1a460f8c8903d6 0xac018802f00ba) (w 0x1fa001c0290036 0x6e005816f09be 0x29419980c10e29 0x42fd80bd0096)) (q (w 0x340ce80870582 0x6c379862d0052 0x3400d80110006 0x32c2008c0030052) (w 0x2c0b787910bf6 0x17ec06c401b801a 0x1fc17c816915f6 0xa400680110036))) (q (q (w 0xe01480390006 0x472006cd2303b5 0x20c10c89c107ba 0x6e52280008023) (w 0x34a014ca45002d 0xa411e8015001a 0x1bcc00d83390666 0xa3a006c003148a)) (q (w 0x56151803d0082 0xd9c0bf8177017d 0x46406d401b955a 0x6c14280af09b2) (w 0x4cc0078c3d0482 0x3134062877f0196 0x54001401b8156 0x1e8452d873c802b)))) (q (q (q (w 0xae332862706de 0x1d1447780490f81 0xac34e8c2b0f52 0x2ea4690826100ba) (w 0xd0c0a08125051a 0x3372017c33b0682 0x51c65c861d047e 0x79461e8395040e)) (q (w 0xbc11c82970266 0xc030803f002a 0x10345034015801a 0x3c04584cd1722) (w 0x1dfc1a080df0266 0xbe03080c500d6 0x29fa018c015002d 0x81c10480530512))) (q (q (w 0x4cc0f28c3d1a76 0xc40008239052e 0xc030800d002a 0x2e4400d8146801b) (w 0x348405b809118aa 0x223c0ac8315009a 0xfc08c82f904aa 0x6740018061148a)) (q (w 0x42c0488136802b 0x5c046895304d2 0x223c0ac804d1a42 0x5409f82f904aa) (w 0x36001800d033a 0xc6522801b18a9 0x17e440b80330fe9 0x17240188c471a42))))) (q (q (q (q (w 0xfc1488015007a 0x1d642eb8061148a 0x5600680030576 0x86407583c5082d) (w 0x38423a82c70022 0x462eb803709b6 0x3415d8015002d 0x4a41518094801b)) (q (w 0x565228c5505be 0x83415886eb05fd 0xcec0f68367156e 0x5946238ba50452) (w 0x41414c801502ce 0xe400ac18d148a 0xe00680030063 0x27a006c0f50f95))) (q (q (w 0x1dfc1a082030106 0xcd4000403380de 0xac455b8134806f 0x1c4055403d948a) (w 0x1060c3818b0282 0x12600783590ddd 0xc025c15f051d 0x51c17280aa809b)) (q (w 0x22e40f5406781c6 0x2c540fb8d2909be 0x312c0398a2d051a 0x1d411c823d021e) (w 0x30b402c802d0166 0x154019818f1852 0x19c282815f1486 0xb6001804d02c6)))) (q (q (q (w 0xb04144811112a5 0x19c02cc1630002 0xb4001804d02c6 0x82c3c8807c805b) (w 0x404100876d0412 0x65c4d582e50032 0x674072818f0212 0xc0b18067005a)) (q (w 0xa9c0a34019809a 0x1e44068039009e 0x58c07880310226 0x6600c800300f6) (w 0x3154172808f1a19 0x26c15d402d8156 0xc600c803f0a0a 0x13ac5a783931461))) (q (q (w 0x7940ca860d02ee 0x88c30a86ad01ae 0x1dfc1518117018a 0x19c0558c55189a) (w 0xc0b18019148a 0xc01d80188007 0xe00c85d90062 0x254a00cc2a30135)) (q (w 0xc652281a108c6 0x133c4f48a2d039d 0x1854007809d09a6 0x1dfc05583f70d5a) (w 0x264018806b018a 0xc1518019051e 0x155408e40198172 0x3342188083025e))))))) (q (q (q (q (q (q (w 0xfc019850504c2 0xc600184cf00aa 0xce30e823f020d 0x28c13784d501b5) (w 0xcc0a38027187a 0x2ac626877f09a6 0x332013c003148a 0xa241a0404d8de6)) (q (w 0x640138505009a 0x133402980ba809f 0x1bc1a08203009e 0x640138505009a) (w 0x640138000809b 0x13400289530512 0x1600c8031004e 0x295a00cc26505c1))) (q (q (w 0xdba026c0a30696 0x135438e87b90692 0xa8c3c5404f8f42 0x14e0148005002e) (w 0x1202ac31f06cd 0x292033c03f056a 0x19460f406981fa 0xafc095821d1966)) (q (w 0x17426980370676 0x504001816504c2 0xfc0338053000a 0x19e269800280cb) (w 0x17c14a88d50f41 0x7a401e406b85d6 0x314410e802300d6 0x9bc1b3831f05ce)))) (q (q (q (w 0x28b40f2403d8686 0x19f4170401d803a 0xf5c0c9806b98d6 0x2c46a3807100a2) (w 0x14611c81e50afa 0x1b60c48a5b0229 0x196c027806b1885 0x304c1eb806d0c62)) (q (w 0x8e4268801d00a2 0x291401e833b057e 0x98402e800d051a 0x1d5429a836a803b) (w 0x1d4c157822b0e7a 0x3402e801d0e96 0x28ac0ab84ff04c2 0x311c1468067014e))) (q (q (w 0xc0ac816702ca 0x291402980050282 0x34a4009400d80ca 0x18c410e865b1a2a) (w 0x17c12c804111aa 0x76522878a8027 0x7e00f80231a29 0x17c00982950f41)) (q (w 0x2e3c19586fc8027 0xbac009873b0ea6 0x7c01580810d1e 0xcec15882e70686) (w 0x2e5c125820516d6 0xa345d48d23003a 0x59c0b28c4717ca 0x291403280050282))))) (q (q (q (q (w 0x34130805d00c2 0xad4006c0530006 0x146238013800a 0x284130816f00d2) (w 0x8e009800d00a6 0x310c35c801904a5 0x322460f819f0126 0xafc02e8c1b02fa)) (q (w 0x134c0a080370676 0x3413080130046 0xc002805300ca 0xc00684d31966) (w 0x311c11c81328033 0x1400c80130002 0x272006c00d00a6 0x8405080f30012))) (q (q (w 0x311c03f81451a0e 0xa3c013803302b2 0x2914006800b007e 0x54c05a80e68017) (w 0x1341894013833a 0xcdc0d0837f015a 0x660b28159033a 0x419a80ed06fd)) (q (w 0x6740b280190142 0x14029800b001a 0x56403f400b8006 0x1600680050016) (w 0x2e151801d002d 0xa8c00b8a4500b5 0x3a4008802e801b 0x460018005007e)))) (q (q (q (w 0x1ab44cc85c90035 0x1841518a4518aa 0x2c00680170022 0x12c002c0050576) (w 0x9c01880588017 0x2e00281630016 0x26f2000cc550001 0xb9402389d51392)) (q (w 0x2ac62a8c4d09aa 0xa4415d80e30c2a 0x1400187590aca 0x140b18a450016) (w 0x1401d800a800b 0x34341518992800b 0x940558c5505be 0x2e52280050006))) (q (q (w 0x2d640688add0325 0x274146831b0bb2 0x8243af89b91456 0x19b403b820b041a) (w 0x5640b28167188e 0x140018025031a 0x2c0a0803f148a 0x1401c8005002a)) (q (w 0x1401680388007 0xe00181630006 0x1600180290565 0x32a005c2fd0f51) (w 0x1240778a2d0486 0x3143bf80ab0006 0x90a006c001000a 0x14b461e40118efe)))))) (q (q (q (q (q (w 0x3134007801584de 0x3405380c50efe 0x3ba006c003000a 0x4404e800d145a) (w 0x2ac04c80c5000e 0x5c00280010006 0x4ea000c0030566 0x1dfc0f2813300c6)) (q (w 0xc000811b18aa 0xc15980170052 0x1652282b50003 0xf8c0b281670399) (w 0x1400181230002 0x1740ad875e800f 0xcec2f083310686 0x18dc33682031456))) (q (q (w 0x1400186b100ee 0x36000816702ca 0x1ea43a2815b0f81 0x1a74269865d0526) (w 0x17841a1805d0056 0x504198831f0596 0x4e40008c47051a 0x7bc670804500e2)) (q (w 0x1c0068003000a 0x1541a580a2801f 0x30ac67a401184de 0x50c03686310d26) (w 0x1fd433e86f88033 0x1d5200dc5f9107e 0xf5c00d801d9646 0x64268857d0ac2)))) (q (q (q (w 0x441658215063e 0x4e400785e100ba 0xc0ac8c47001a 0x1c00280010282) (w 0x3f41a58b6a801b 0x360068016801f 0x26642b6817516d5 0x6604e89b88023)) (q (w 0x196c1a1836f01b9 0x17c621401b8c62 0xb74005804f0102 0x30ac00d833b057e) (w 0x18c4310865b0d26 0x7455b806d0c66 0x7c00485e100ba 0x2e9400880190562))) (q (q (w 0x311c1468ba91a42 0x5040b2816717ca 0x14006811b0002 0x1e00b80070006) (w 0x29c5cb800f06f9 0xc198814b01fa 0x17e401a4009833a 0x954679804301a2)) (q (w 0x14000800902b2 0x223a004c017000e 0x46409f400b8026 0x34840a88394801b) (w 0x34009800b04aa 0x4003819d0012 0x178c00182b3000a 0x600185d50006))))) (q (q (w 0x18b4002c0570565 0xb2a003c0010006 0x25c05480a7002a 0xc000800702be) (w 0x1e00182b3002e 0xc00382150009 0x1600185d50002 0x5c0af80c3012d)) (w 0xacc00280010006 0x185e30006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h59 h61 h93 h95 h97 h109 h110 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),Z3177⟩,⟨Z330,(R Z1176 u95 95),Z2174,Z3688⟩,⟨Z539,Z1394,Z2513,(R Z3922 u23 23)⟩,⟨Z718,(R (R Z1657 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4015⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z938 u23 23),Z2017,Z3333⟩,⟨Z352,Z1213,Z2233,Z3769⟩,⟨Z562,Z1432,(R (R Z2620 u55 55) u59 59),Z3947⟩,⟨Z779,Z1764,(R u61 Z2919 61),Z4035⟩⟩,⟨⟨⟨Z186,Z4165,Z186,Z186⟩,(R u82 Z999 82),Z2047,Z3495⟩,⟨Z406,(R Z1260 u29 29),Z2271,Z3849⟩,⟨Z618,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2690,Z3969⟩,⟨Z795,(R u34 Z1810 34),Z2990,Z4070⟩⟩,⟨⟨Z275,Z1072,(R u109 Z2102 109),Z3617⟩,⟨Z455,(R u82 Z1325 82),(R u110 Z2367 110),(R Z3900 u23 23)⟩,⟨(R u109 Z659 109),Z1540,(R (R Z2750 u119 119) u125 125),Z3991⟩,⟨Z817,(R u109 Z1886 109),(R u127 (R u123 Z3061 123) 127),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),(R (R Z1983 u47 47) u55 55),(R u110 Z3220 110)⟩,⟨Z334,(R (R Z1180 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3719⟩,⟨Z544,Z1401,(R Z2539 u97 97),Z3929⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2897,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4153,(R u65 Z127 65),(R u65 Z127 65)⟩,Z950,Z2025,Z3399⟩,⟨Z382,Z1217,Z2250,Z3789⟩,⟨Z590,Z1438,(R u123 Z2629 123),Z3954⟩,⟨Z783,Z1778,(R u123 Z2942 123),Z4041⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1009 82),Z2054,Z3505⟩,⟨(R u1 Z424 1),(R u93 Z1273 93),(R u110 (R u109 Z2311 109) 110),Z3861⟩,⟨Z645,Z1516,Z2697,Z3974⟩,⟨Z805,(R u98 Z1829 98),Z3003,Z4074⟩⟩,⟨⟨Z288,(R u82 Z1103 82),Z2117,Z3632⟩,⟨Z497,(R u82 Z1332 82),(R u110 Z2371 110),Z3906⟩,⟨Z671,Z1606,Z2755,Z3996⟩,⟨Z821,(R u109 Z1898 109),Z3071,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4137,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3317⟩,⟨Z341,Z1197,(R Z2218 u111 111),Z3756⟩,⟨Z548,Z1413,(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z755,(R u98 Z1737 98),(R (R Z2906 u119 119) u128 128),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z139,Z4157,Z139,Z139⟩,Z962,Z2039,Z3460⟩,⟨Z391,Z1224,Z2257,Z3823⟩,⟨Z599,Z1444,(R Z2643 u119 119),Z3959⟩,⟨Z787,Z1789,(R u123 Z2954 123),Z4045⟩⟩,⟨⟨(R u65 Z232 65),(R u93 Z1051 93),Z2059,Z3572⟩,⟨(R u65 Z440 65),Z1288,(R u110 (R u109 Z2357 109) 110),Z3868⟩,⟨(R u93 Z650 93),(R u93 Z1530 93),(R u61 Z2708 61),Z3978⟩,⟨Z809,(R u98 Z1839 98),Z3017,Z4078⟩⟩,⟨⟨Z300,(R u82 Z1114 82),(R u110 (R u98 Z2148 98) 110),Z3644⟩,⟨Z518,(R (R Z1363 u31 31) u59 59),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3913⟩,⟨Z703,(R (R Z1631 u31 31) u64 64),Z2783,Z4006⟩,⟨Z825,(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4143,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z914 82),(R (R Z2010 u111 111) u119 119),Z3324⟩,⟨Z345,Z1202,Z2228,Z3762⟩,⟨Z556,Z1426,Z2594,Z3942⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2911 u128 128),(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z175,Z4161,Z175,Z175⟩,(R u18 Z981 18),Z2043,Z3467⟩,⟨Z402,Z1228,Z2265,Z3830⟩,⟨Z614,(R u93 Z1490 93),Z2665,(R Z3963 u23 23)⟩,⟨Z791,(R Z1795 u97 97),Z2966,Z4049⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1063 93),(R Z2089 u45 45),Z3613⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),(R u110 (R u109 Z2362 109) 110),Z3895⟩,⟨(R u109 (R u93 Z654 93) 109),(R u93 Z1535 93),Z2736,(R Z3982 u23 23)⟩,⟨Z813,Z1855,(R u127 (R u123 Z3051 123) 127),Z4091⟩⟩,⟨⟨Z315,Z1156,(R u110 (R u98 Z2160 98) 110),Z3680⟩,⟨Z528,(R u123 Z1371 123),(R u110 Z2472 110),Z3917⟩,⟨Z714,(R Z1653 u95 95),Z2802,Z4011⟩,⟨(R u18 (R u1 Z833 1) 18),(R u110 (R u98 Z1942 98) 110),(R u63 (R u61 Z3125 61) 63),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z864 65) 82),Z1958,(R u61 Z3182 61)⟩,⟨Z331,(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3703⟩,⟨Z541,Z1395,Z2525,Z3923⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R (R Z2881 u55 55) u64 64),Z4016⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z940 u23 23),Z2019,Z3335⟩,⟨Z353,Z1214,Z2235,Z3773⟩,⟨Z563,Z1433,(R u123 Z2622 123),Z3949⟩,⟨Z780,Z1765,Z2922,Z4036⟩⟩,⟨⟨⟨Z187,Z4166,Z187,Z187⟩,(R u82 Z1000 82),Z2051,Z3496⟩,⟨(R u1 Z420 1),(R u93 Z1262 93),Z2273,Z3854⟩,⟨Z619,Z1500,Z2691,Z3970⟩,⟨Z796,(R u98 Z1826 98),Z2992,Z4071⟩⟩,⟨⟨Z281,(R u18 Z1087 18),(R u109 Z2103 109),Z3618⟩,⟨Z486,(R u82 Z1328 82),(R u110 Z2368 110),Z3901⟩,⟨(R u109 (R u93 Z660 93) 109),Z1541,(R Z2751 u125 125),Z3993⟩,⟨Z818,(R u109 Z1892 109),(R u127 (R u123 Z3062 123) 127),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),(R (R Z1984 u47 47) u55 55),(R u110 Z3222 110)⟩,⟨Z335,(R (R Z1181 u95 95) u119 119),(R u123 Z2199 123),Z3721⟩,⟨Z545,Z1404,(R u34 (R u18 Z2551 18) 34),Z3931⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2898,(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,Z2026,Z3439⟩,⟨Z385,Z1218,Z2253,Z3791⟩,⟨Z593,Z1439,Z2630,Z3956⟩,⟨Z784,Z1779,Z2948,Z4042⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1010 82),Z2055,Z3553⟩,⟨(R u1 Z426 1),(R u93 Z1274 93),(R u109 Z2320 109),Z3863⟩,⟨Z646,(R u93 Z1527 93),Z2699,Z3975⟩,⟨Z806,(R u98 Z1836 98),Z3004,Z4075⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1107 82),(R u34 Z2119 34),Z3637⟩,⟨Z498,(R u82 Z1334 82),(R u110 Z2381 110),Z3907⟩,⟨(R Z695 u46 46),(R (R Z1628 u31 31) u64 64),Z2767,Z3999⟩,⟨Z822,(R Z1901 u97 97),Z3086,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R u82 Z909 82),(R Z2007 u119 119),Z3318⟩,⟨Z342,Z1198,Z2223,Z3758⟩,⟨Z550,Z1421,(R u98 (R u82 Z2583 82) 98),Z3938⟩,⟨(R Z771 u95 95),(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,Z967,Z2040,Z3463⟩,⟨Z399,Z1225,Z2258,Z3826⟩,⟨Z601,(R u93 Z1478 93),Z2647,Z3960⟩,⟨Z788,Z1790,Z2958,Z4046⟩⟩,⟨⟨(R u65 Z233 65),Z1053,Z2063,Z3575⟩,⟨(R u65 Z441 65),(R u18 Z1293 18),(R u110 (R u109 Z2358 109) 110),Z3869⟩,⟨(R u109 Z651 109),(R u93 Z1532 93),(R u61 Z2717 61),Z3979⟩,⟨Z810,(R u98 Z1840 98),(R u127 (R u123 Z3045 123) 127),Z4079⟩⟩,⟨⟨Z302,(R u82 Z1115 82),(R u98 Z2151 98),Z3649⟩,⟨Z519,(R (R Z1364 u31 31) u59 59),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3914⟩,⟨Z705,(R Z1632 u64 64),Z2787,Z4007⟩,⟨Z826,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R Z916 u66 66) 82),Z2011,Z3325⟩,⟨Z346,Z1210,Z2229,Z3763⟩,⟨Z557,Z1428,Z2604,(R Z3943 u23 23)⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,Z2912,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z176,Z4162,Z176,Z176⟩,(R u18 Z983 18),Z2044,Z3488⟩,⟨Z403,Z1231,Z2266,Z3831⟩,⟨Z615,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2671,Z3964⟩,⟨Z792,(R Z1796 u97 97),Z2968,Z4065⟩⟩,⟨⟨Z244,(R u93 Z1064 93),(R u109 Z2091 109),Z3614⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),(R u110 (R u109 Z2363 109) 110),Z3896⟩,⟨(R u93 Z656 93),(R u93 Z1536 93),Z2745,Z3983⟩,⟨Z814,(R Z1877 u45 45),(R u127 (R u123 Z3055 123) 127),Z4093⟩⟩,⟨⟨Z318,Z1158,(R u110 (R u98 Z2161 98) 110),Z3683⟩,⟨Z529,Z1381,(R u110 Z2476 110),Z3918⟩,⟨(R u110 Z715 110),(R (R Z1654 u95 95) u128 128),Z2804,Z4012⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R u63 (R u61 Z3126 61) 63),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),(R u61 Z3184 61)⟩,⟨Z332,(R Z1178 u119 119),(R (R Z2193 u47 47) u59 59),Z3706⟩,⟨Z542,Z1399,(R Z2537 u97 97),Z3925⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u55 55) u64 64),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4151,(R u65 Z125 65),(R u65 Z125 65)⟩,Z948,Z2020,Z3337⟩,⟨Z363,Z1215,Z2240,Z3784⟩,⟨Z564,Z1436,Z2624,Z3950⟩,⟨Z781,Z1769,(R u61 Z2931 61),Z4038⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1007 82),Z2052,Z3498⟩,⟨(R u1 Z421 1),(R u93 Z1267 93),(R u110 (R u109 Z2307 109) 110),Z3858⟩,⟨Z620,Z1512,Z2692,Z3972⟩,⟨Z797,(R u98 Z1827 98),Z2997,Z4072⟩⟩,⟨⟨Z282,(R u18 Z1089 18),(R u109 Z2109 109),Z3619⟩,⟨Z489,(R u82 Z1329 82),(R u110 Z2369 110),Z3903⟩,⟨(R u109 (R u93 Z663 93) 109),Z1542,(R (R Z2752 u119 119) u125 125),Z3994⟩,⟨Z819,(R u109 Z1893 109),(R u127 (R u123 Z3063 123) 127),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4135,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),Z1988,(R u110 Z3223 110)⟩,⟨Z336,Z1182,(R u123 Z2210 123),Z3722⟩,⟨Z546,Z1407,(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z751,(R u98 Z1735 98),Z2901,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,Z960,Z2028,Z3445⟩,⟨Z386,Z1222,Z2254,Z3792⟩,⟨Z594,Z1440,(R u123 Z2635 123),Z3957⟩,⟨Z785,Z1781,(R u123 Z2952 123),Z4043⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1011 82),Z2056,Z3559⟩,⟨(R u65 Z434 65),(R u93 Z1280 93),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3864⟩,⟨(R u93 Z647 93),(R u93 Z1528 93),Z2700,Z3976⟩,⟨Z807,(R u98 Z1837 98),Z3015,Z4076⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1109 82),(R u34 Z2125 34),Z3639⟩,⟨(R Z510 u66 66),Z1341,Z2435,Z3909⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),Z2781,Z4000⟩,⟨Z823,Z1905,(R (R Z3092 u59 59) u64 64),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4139,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),Z3321⟩,⟨Z343,Z1199,Z2224,Z3760⟩,⟨Z551,Z1423,(R u98 (R u82 Z2586 82) 98),Z3939⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),(R (R Z2909 u119 119) u128 128),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,(R u18 Z971 18),Z2041,Z3464⟩,⟨Z400,Z1226,Z2259,Z3828⟩,⟨Z612,(R u93 Z1479 93),Z2652,Z3961⟩,⟨Z789,Z1791,(R Z2963 u125 125),Z4047⟩⟩,⟨⟨(R u65 Z237 65),(R u93 Z1057 93),Z2064,Z3578⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),(R u110 (R u109 Z2359 109) 110),Z3875⟩,⟨(R u93 Z652 93),(R u93 Z1533 93),Z2732,Z3980⟩,⟨Z811,Z1850,(R u127 (R u123 Z3049 123) 127),Z4081⟩⟩,⟨⟨Z305,(R u82 Z1120 82),(R u110 (R u98 Z2154 98) 110),Z3651⟩,⟨Z522,(R (R Z1366 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3915⟩,⟨(R u110 Z707 110),Z1646,Z2788,Z4008⟩,⟨Z827,(R u110 (R u98 Z1936 98) 110),Z3112,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,Z2013,Z3327⟩,⟨Z348,Z1211,Z2230,Z3764⟩,⟨Z559,Z1429,(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨Z777,Z1751,(R u61 Z2917 61),(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z184,Z4163,Z184,Z184⟩,(R u82 Z997 82),Z2045,Z3489⟩,⟨Z404,Z1234,Z2267,Z3832⟩,⟨Z616,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2679,Z3966⟩,⟨Z793,Z1799,Z2969,Z4067⟩⟩,⟨⟨Z261,Z1065,Z2094,Z3615⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),(R u110 (R u109 Z2364 109) 110),Z3897⟩,⟨(R u109 Z657 109),Z1538,(R (R Z2747 u119 119) u125 125),Z3984⟩,⟨Z815,(R u109 Z1880 109),(R u127 (R u123 Z3056 123) 127),Z4095⟩⟩,⟨⟨Z328,Z1161,(R u98 Z2163 98),Z3684⟩,⟨Z530,(R u123 Z1382 123),(R (R Z2486 u111 111) u128 128),Z3919⟩,⟨(R u110 Z716 110),(R (R Z1655 u95 95) u128 128),Z2805,Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),(R u110 (R u98 Z1948 98) 110),(R u63 (R u61 Z3135 61) 63),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1982 u47 47) u55 55),Z3195⟩,⟨Z333,(R (R Z1179 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3716⟩,⟨Z543,Z1400,(R Z2538 u97 97),Z3926⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u55 55) u64 64),(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,Z949,Z2021,Z3339⟩,⟨Z378,Z1216,Z2242,Z3787⟩,⟨Z565,Z1437,(R u123 Z2628 123),Z3952⟩,⟨Z782,Z1777,(R u123 Z2940 123),Z4039⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1008 82),Z2053,Z3500⟩,⟨(R u1 Z423 1),(R u93 Z1268 93),(R u110 (R u109 Z2309 109) 110),Z3860⟩,⟨(R (R Z643 u29 29) u45 45),Z1514,Z2696,Z3973⟩,⟨Z804,(R u98 Z1828 98),Z2998,Z4073⟩⟩,⟨⟨Z287,(R u18 Z1094 18),(R Z2114 u97 97),Z3620⟩,⟨Z491,(R u82 Z1331 82),(R u110 Z2370 110),Z3904⟩,⟨(R u109 (R u93 Z664 93) 109),Z1552,Z2753,Z3995⟩,⟨Z820,Z1894,(R u123 Z3068 123),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),Z1997,(R (R Z3225 u125 125) u128 128)⟩,⟨Z340,Z1196,(R u123 Z2212 123),Z3724⟩,⟨Z547,Z1412,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨Z752,(R u98 Z1736 98),Z2904,(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,Z961,Z2031,Z3452⟩,⟨Z388,Z1223,Z2256,Z3800⟩,⟨Z595,Z1442,(R u123 Z2640 123),Z3958⟩,⟨Z786,Z1782,(R u123 Z2953 123),Z4044⟩⟩,⟨⟨(R u65 Z231 65),Z1021,Z2057,Z3560⟩,⟨(R u65 Z437 65),Z1285,(R u110 (R u109 Z2356 109) 110),Z3866⟩,⟨(R u109 Z648 109),(R u93 Z1529 93),(R u61 Z2705 61),Z3977⟩,⟨Z808,(R u98 Z1838 98),Z3016,Z4077⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1113 82),(R u34 Z2131 34),Z3641⟩,⟨Z512,Z1349,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3911⟩,⟨(R u110 Z701 110),(R (R Z1630 u31 31) u64 64),Z2782,Z4004⟩,⟨Z824,(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4140,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z912 82),(R (R Z2009 u111 111) u119 119),Z3323⟩,⟨Z344,Z1200,Z2226,Z3761⟩,⟨Z555,Z1425,(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1742 98),(R (R Z2910 u119 119) u128 128),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z174,Z4160,Z174,Z174⟩,(R u18 Z974 18),Z2042,Z3465⟩,⟨Z401,Z1227,Z2262,Z3829⟩,⟨Z613,(R u93 Z1481 93),Z2656,Z3962⟩,⟨Z790,(R Z1794 u97 97),Z2965,Z4048⟩⟩,⟨⟨(R u65 Z238 65),(R u93 Z1058 93),Z2080,Z3579⟩,⟨(R u65 Z446 65),(R u18 Z1306 18),(R u110 (R u109 Z2361 109) 110),Z3881⟩,⟨(R u109 Z653 109),(R u93 Z1534 93),Z2733,(R Z3981 u23 23)⟩,⟨Z812,Z1852,(R u127 (R u123 Z3050 123) 127),Z4085⟩⟩,⟨⟨Z309,(R u82 Z1121 82),(R u98 Z2158 98),Z3670⟩,⟨Z525,(R (R Z1367 u31 31) u59 59),(R (R Z2461 u46 46) u64 64),Z3916⟩,⟨(R u110 Z713 110),Z1649,Z2794,Z4010⟩,⟨Z829,(R u98 Z1937 98),(R Z3123 u128 128),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4147,(R u65 Z115 65),(R u65 Z115 65)⟩,Z926,Z2014,Z3328⟩,⟨Z349,Z1212,Z2231,Z3765⟩,⟨Z561,Z1430,(R (R Z2616 u55 55) u59 59),Z3946⟩,⟨Z778,Z1763,(R u61 Z2918 61),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z185,Z4164,Z185,Z185⟩,(R u82 Z998 82),Z2046,Z3493⟩,⟨Z405,Z1235,Z2269,Z3847⟩,⟨Z617,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2680,Z3967⟩,⟨Z794,(R u34 Z1802 34),Z2977,Z4068⟩⟩,⟨⟨Z262,(R u93 Z1069 93),(R u109 Z2096 109),Z3616⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R u110 (R u109 Z2365 109) 110),Z3899⟩,⟨(R u93 Z658 93),Z1539,(R (R Z2748 u119 119) u125 125),Z3988⟩,⟨Z816,Z1881,(R u127 (R u123 Z3057 123) 127),Z4097⟩⟩,⟨⟨Z329,Z1167,Z2170,Z3686⟩,⟨Z531,(R Z1388 u95 95),Z2488,Z3921⟩,⟨(R u110 Z717 110),(R (R Z1656 u95 95) u128 128),Z2859,Z4014⟩,⟨(R u82 (R u65 Z859 65) 82),(R u110 (R u98 Z1949 98) 110),(R u61 (R (R Z3149 u29 29) u45 45) 61),Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
