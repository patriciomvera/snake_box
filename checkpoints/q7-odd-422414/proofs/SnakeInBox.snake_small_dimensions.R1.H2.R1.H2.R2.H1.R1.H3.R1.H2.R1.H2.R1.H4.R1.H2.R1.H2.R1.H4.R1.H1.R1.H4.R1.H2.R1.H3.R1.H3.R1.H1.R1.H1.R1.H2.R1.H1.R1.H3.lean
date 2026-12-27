import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849709) (lf 8120901717) (lf 3187075)) (node (lf 14161191059) (lf 136901614280857) (lf 139103053652125) (lf 3359055)) (node (lf 51131384569883) (lf 5973286983) (lf 129758144512202) (lf 3195253)) (node (lf 1384489) (lf 53331750412305) (lf 68727329415253) (lf 133053390143546))) (node (node (lf 84122371432583) (lf 100617462112403) (lf 136903762026649) (lf 3408159)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 123709823844560) (lf 3440987)) (node (lf 157232310468630) (lf 50033081294923) (lf 132507057873101) (lf 3383707)) (node (lf 58827026571307) (lf 123709085556881) (lf 2040051) (lf 136353267253326))) (node (node (lf 86321394720907) (lf 12416622771) (lf 120960977617050) (lf 3440943)) (node (lf 84628054252200188107210772) (lf 139100906021021) (lf 1612345848116297766) (lf 3309923)) (node (lf 10625756950164750401552) (lf 1053962173263995018) (lf 13577380161132188794928) (lf 138548129792016)) (node (lf 1053944579064430763) (lf 133605361361107) (lf 16712114409) (lf 136354877866086))) (node (node (lf 11879456909) (lf 12416639143) (lf 105181121531399715324264476) (lf 3440955)) (node (lf 6107389979) (lf 1745101) (lf 132506789404873) (lf 3539307)) (node (lf 30239724199943) (lf 1504246261309063238) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 15906349229) (lf 14295916693) (lf 139104664395965) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 132503030833297) (lf 6510288921) (lf 3285391)) (node (lf 12013756563) (lf 1531963) (lf 1843297) (lf 3490127)) (node (lf 121506572230797) (lf 14027399367) (lf 1941613) (lf 3252619)) (node (lf 7046832169) (lf 62128917192777) (lf 13724918087124272185396) (lf 1884262))) (node (node (lf 756688309946753158) (lf 102816619585683) (lf 136903761928345) (lf 3522847)) (node (lf 3691192343) (lf 846779546229620890) (lf 123709555343520) (lf 3244381)) (node (lf 157234323734550) (lf 58829174300683) (lf 139104396091597) (lf 3506559)) (node (lf 58827831861259) (lf 132505178546321) (lf 1990839) (lf 128657491050586))) (node (node (lf 11745239179) (lf 12685090997) (lf 53332555817045) (lf 3244337)) (node (lf 7969822190145161576596) (lf 1135011022027194524) (lf 15638257831) (lf 3424615)) (node (lf 123705863905425) (lf 6241787981) (lf 132507057660081) (lf 1245208)) (node (lf 3288703019) (lf 119860996235410) (lf 136905641238745) (lf 138554169589866))) (node (node (lf 114908697043081) (lf 828762948696850582) (lf 123709890977949) (lf 3350935)) (node (lf 102814874558603) (lf 6912811079) (lf 132506789159081) (lf 3375473)) (node (lf 10847144907794660253702) (lf 14027448523) (lf 16443662547) (lf 113261912113206)) (node (lf 1360121175547961386) (lf 16443482325) (lf 139104597278908) (lf 1360121175547961386)))) (node (node (node (lf 1122439) (lf 1466419) (lf 66526963769429) (lf 3449251)) (node (lf 1220629) (lf 11584834534455804051498) (lf 12987084341976316444752) (lf 3408215)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 68726792478765) (lf 3449251)) (node (lf 11342766217) (lf 132505178595533) (lf 139104664576213) (lf 2031736))) (node (node (lf 5033385995) (lf 1089971177462849682) (lf 51133398278219) (lf 3227941)) (node (lf 188423) (lf 68723570860077) (lf 194621209395299) (lf 3375457)) (node (lf 6509830173) (lf 129206509478091) (lf 1080994218401956012) (lf 100065222246416)) (node (lf 129204361732267) (lf 1728595) (lf 66528306077753) (lf 126458870415456))) (node (node (lf 13892968593) (lf 16443220149) (lf 68725718605909) (lf 3359031)) (node (lf 1269787) (lf 4228309039) (lf 66528037642343) (lf 3211625)) (node (lf 1417385) (lf 14832738507) (lf 1085497268139327664) (lf 100066027552796)) (node (lf 7315267629) (lf 6241820755) (lf 68727329366109) (lf 7315267629))) (node (node (lf 1812127763) (lf 66524279136281) (lf 121510733389981) (lf 3227973)) (node (lf 120409073868939) (lf 6912794631) (lf 1925227) (lf 3539313)) (node (lf 100616656707719) (lf 1712209) (lf 16309313715) (lf 128655075131446)) (node (lf 11879702699) (lf 5973270551) (lf 25636634686) (lf 11879702699)))) (node (node (node (lf 11208417415) (lf 63225610002451) (lf 66526426767385) (lf 3383707)) (node (lf 99516071190675) (lf 103916399648939) (lf 12987084341976047943712) (lf 3539287)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 13429734148749316948012) (lf 3375485)) (node (lf 15637815465) (lf 132506252353743) (lf 1135043461982863540) (lf 126457662455886))) (node (node (lf 1663115) (lf 7852171315) (lf 1558295504352788506) (lf 3211559)) (node (lf 100615582834823) (lf 103916399665309) (lf 16242262243) (lf 3514795)) (node (lf 18143888220177) (lf 129206509461643) (lf 70926084186217) (lf 123154966773776)) (node (lf 129205167055019) (lf 63227623530515) (lf 13872528070710125199448) (lf 136354475212896))) (node (node (lf 113259362467974) (lf 11437260579666835947542) (lf 68725987057741) (lf 3522871)) (node (lf 3959644179) (lf 696397) (lf 66528037642281) (lf 3391851)) (node (lf 1368103) (lf 15906513101) (lf 1990771) (lf 123155772080156)) (node (lf 15906218155) (lf 7852499029) (lf 14020102025498824769596) (lf 15906218155))) (node (node (lf 5570453523) (lf 11511308765289616048152) (lf 139103322218701) (lf 3162439)) (node (lf 981886983818403978) (lf 126457260597382) (lf 1630362445917470762) (lf 3473779)) (node (lf 127005338427527) (lf 53331750412361) (lf 2007157) (lf 1523770)) (node (lf 1450033) (lf 188022394503190) (lf 8658034801) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 5973385241) (lf 3195139)) (node (lf 10403111059) (lf 136901614182553) (lf 8265136760400524181660) (lf 3408207)) (node (lf 103914654638235) (lf 7047028807) (lf 129758144512170) (lf 3277173)) (node (lf 3825541159) (lf 62127843434513) (lf 68727329415221) (lf 1687630))) (node (node (lf 92919001325703) (lf 102816485367955) (lf 136904298930377) (lf 3440927)) (node (lf 1237015) (lf 103366643826858) (lf 1013430876934635680) (lf 3473755)) (node (lf 1288063580436119574) (lf 58829979623499) (lf 132507057873069) (lf 3408255)) (node (lf 58827831877675) (lf 132505178579089) (lf 2040039) (lf 138552290541646))) (node (node (lf 95118293082253) (lf 12685058227) (lf 120960977551514) (lf 3457327)) (node (lf 84628054252200188107210760) (lf 139100905971869) (lf 1612345848116068390) (lf 3342691)) (node (lf 88521223381137) (lf 5436448843) (lf 13577380161131920359472) (lf 85772107743256)) (node (lf 1053937981860438154) (lf 120410819158163) (lf 16712114393) (lf 138553901154406))) (node (node (lf 10805715081) (lf 12416639127) (lf 123709890978005) (lf 3473723)) (node (lf 85232590957988797898440714) (lf 14228750536) (lf 132506789404841) (lf 3244397)) (node (lf 56628540203047) (lf 183623811194954) (lf 1666395641519685682) (lf 1425454)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 139104127525053) (lf 8707709976289488486540)))) (node (node (node (lf 1105927) (lf 132503030800529) (lf 8120901705) (lf 3293443)) (node (lf 14161240211) (lf 33539064487963) (lf 53332555800609) (lf 3539279)) (node (lf 121508719763613) (lf 14564270279) (lf 68727060930667) (lf 3375481)) (node (lf 7046897705) (lf 62128917192721) (lf 13724936101522781667380) (lf 1917034))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 1117015867454554312) (lf 3178785)) (node (lf 3691175955) (lf 102816283967642) (lf 1859683) (lf 3293533)) (node (lf 1318945) (lf 58829979607051) (lf 139104396091565) (lf 3539327)) (node (lf 10994520702001000833034) (lf 132506252353681) (lf 1892535) (lf 131956025983066))) (node (node (lf 13892722827) (lf 12416622741) (lf 53332555817037) (lf 3162419)) (node (lf 7969822186296669536392) (lf 4228341815) (lf 15504007335) (lf 3457383)) (node (lf 88521156264080) (lf 7315529805) (lf 132506789224625) (lf 123155503644696)) (node (lf 4094009387) (lf 133055135768722) (lf 136905641238713) (lf 138554706460786))) (node (node (lf 7674638256168252833928) (lf 1515577) (lf 139103053766869) (lf 3547567)) (node (lf 120407060603019) (lf 6912860231) (lf 1080992019110232232) (lf 3457393)) (node (lf 100617059377319) (lf 14027448519) (lf 16443662515) (lf 119858981978166)) (node (lf 1360121175547961382) (lf 9003002018649834406036) (lf 139104060407996) (lf 1360121175547961382)))) (node (node (node (lf 1237127) (lf 32439284441139) (lf 66526426865689) (lf 3482023)) (node (lf 15944596496403) (lf 11584834534455804051482) (lf 12986944727638820388896) (lf 3424599)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 68727060930637) (lf 3539321)) (node (lf 15637749927) (lf 123709085573321) (lf 139104664576181) (lf 2064508))) (node (node (lf 13624254603) (lf 1089973376486105234) (lf 1558296054712647754) (lf 3260709)) (node (lf 450583) (lf 68723570860061) (lf 133606435250403) (lf 3408225)) (node (lf 2214797329) (lf 129207314784459) (lf 1135037413930401964) (lf 1179664)) (node (lf 102815948431499) (lf 6107603027) (lf 66528305946681) (lf 128657893703776))) (node (node (lf 13892968587) (lf 1499191) (lf 68725718605901) (lf 3408183)) (node (lf 3959660571) (lf 516151) (lf 66527500755017) (lf 3309929)) (node (lf 1482921) (lf 15906480331) (lf 132506990543024) (lf 1277980)) (node (lf 7315365933) (lf 7852433491) (lf 68727329235005) (lf 7315365933))) (node (node (lf 5570224147) (lf 66524279119897) (lf 139103053766813) (lf 3260741)) (node (lf 837755303000948874) (lf 12027736546106405347334) (lf 59930565173323) (lf 3359091)) (node (lf 127005875314855) (lf 53331750412365) (lf 16309182643) (lf 131953610063926)) (node (lf 11879702695) (lf 5570617367) (lf 8658067577) (lf 11879702695)))) (node (node (node (lf 13355901063) (lf 11289668611578937106450) (lf 103972048137830297449857048) (lf 3522841)) (node (lf 99516339658901) (lf 103916399648923) (lf 123709890961617) (lf 3211609)) (node (lf 2214813719) (lf 15638012041) (lf 13429788191944845393964) (lf 3391869)) (node (lf 15637881001) (lf 123709085573265) (lf 1117027414004367540) (lf 128656685744206))) (node (node (lf 11476885643) (lf 4094107701) (lf 121510733373595) (lf 3326247)) (node (lf 83573018345606) (lf 139100906021045) (lf 1892455) (lf 3539297)) (node (lf 53328528777241) (lf 129207314768011) (lf 13577380161132188991568) (lf 128652524994576)) (node (lf 129204361715851) (lf 7718264915) (lf 13872528070710125199416) (lf 138553498501216))) (node (node (lf 113261375733894) (lf 11437260579666835849238) (lf 68725987057693) (lf 3211577)) (node (lf 6107127827) (lf 178126521466952) (lf 13282160193960348811304) (lf 3441003)) (node (lf 30239724216359) (lf 15906611405) (lf 64329148424243) (lf 126454307012636)) (node (lf 12685025453) (lf 14564368595) (lf 14020102025498287898684) (lf 12685025453))) (node (node (lf 10134659219) (lf 101717107974297) (lf 123709890863261) (lf 3342663)) (node (lf 1286173) (lf 126457663250566) (lf 1630362445917274154) (lf 3506547)) (node (lf 819750800968704134) (lf 62127843434569) (lf 68727597867123) (lf 123157785346106)) (node (lf 62125695688749) (lf 188021991850006) (lf 8658034785) (lf 62125695688749))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 6510288969) (lf 3227907)) (node (lf 12013723795) (lf 1116994424628740264) (lf 9298154428528259072156) (lf 3440975)) (node (lf 103914386186389) (lf 5973352521) (lf 129758144315562) (lf 3309941)) (node (lf 7046766631) (lf 62128917192781) (lf 68727597867093) (lf 1785946))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 123709622395033) (lf 3473695)) (node (lf 3691192343) (lf 103366643826842) (lf 123709823844512) (lf 3490139)) (node (lf 157234323783706) (lf 58829979639883) (lf 139104127639757) (lf 3441023)) (node (lf 58827831894059) (lf 132506252353737) (lf 2039991) (lf 123159932829786))) (node (node (lf 774704907479523466) (lf 12148170901) (lf 120410617757850) (lf 3506479)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 1612345298024710182) (lf 3359079)) (node (lf 123705863938201) (lf 6241755211) (lf 132507057856721) (lf 100065759117336)) (node (lf 1053944578930204810) (lf 133605361344659) (lf 16712114361) (lf 131957099724906))) (node (node (lf 11879587985) (lf 12282388647) (lf 123709890977997) (lf 3506491)) (node (lf 102814874558611) (lf 1630279) (lf 136905372803273) (lf 3309933)) (node (lf 56628003266567) (lf 183623811194950) (lf 1666395090623021106) (lf 102266795671606)) (node (lf 1433647) (lf 16443449557) (lf 139104597410012) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 797232803100295312) (lf 5973286937) (lf 3326211)) (node (lf 14161436819) (lf 33539064422427) (lf 53332555735073) (lf 3244369)) (node (lf 121506572181645) (lf 15638012103) (lf 62129722712141) (lf 3408249)) (node (lf 11879653543) (lf 101553310987325458780586000) (lf 13724936103172250435636) (lf 1966192))) (node (node (lf 1138699) (lf 133602945163411) (lf 1117012018828214424) (lf 3178789)) (node (lf 188435) (lf 1548349) (lf 63229100089443) (lf 3342685)) (node (lf 2214830105) (lf 12175328519691929477130) (lf 132507057627309) (lf 83572547584016)) (node (lf 10994736881380184383498) (lf 8265082710607389065360) (lf 136355684073654) (lf 136354072559706))) (node (node (lf 11745239175) (lf 16443187381) (lf 68725987057755) (lf 3277107)) (node (lf 7969822190145161576584) (lf 4228341807) (lf 1044962122311188646) (lf 3506535)) (node (lf 123156108116112) (lf 7315628109) (lf 132506990739664) (lf 128653061865496)) (node (lf 7315234859) (lf 1744981) (lf 1121530463204868280) (lf 138555109113976))) (node (node (lf 1204243) (lf 66524279136309) (lf 121510733455517) (lf 3178821)) (node (lf 120409073885339) (lf 5302181895) (lf 1117020816129196200) (lf 3482023)) (node (lf 96218610196615) (lf 13893198023) (lf 134706483585203) (lf 123157516910646)) (node (lf 1360121175480811558) (lf 5973368903) (lf 1139544861982818492) (lf 1360121175480811558)))) (node (node (node (lf 1368199) (lf 63225878454323) (lf 66526963769417) (lf 3514795)) (node (lf 46731190542357) (lf 11584834534455803985946) (lf 12987084341976316444704) (lf 3473751)) (node (lf 8117414157133615939732) (lf 14027399305) (lf 68727060930605) (lf 3187075)) (node (lf 12416589993) (lf 132505178595529) (lf 139104933028053) (lf 119860592590926))) (node (node (lf 1269899) (lf 1482805) (lf 1558296054712647706) (lf 3309861)) (node (lf 3691175943) (lf 68723570810909) (lf 15705358563) (lf 3440993)) (node (lf 6509830169) (lf 129207314800843) (lf 1135039063399170220) (lf 113259361976336)) (node (lf 129205167038635) (lf 7718215763) (lf 70926621024345) (lf 131956428636256))) (node (node (lf 13892968583) (lf 34638441930803) (lf 68725718605853) (lf 3424567)) (node (lf 6107144219) (lf 516143) (lf 66527500754985) (lf 3342697)) (node (lf 1482925) (lf 13758980237) (lf 132506722107568) (lf 113260167282716)) (node (lf 11879686315) (lf 6241853525) (lf 14020102025498824900700) (lf 11879686315))) (node (node (lf 3422773267) (lf 66524279021593) (lf 139103322218709) (lf 3293509)) (node (lf 981870491076804746) (lf 127007486189767) (lf 59930564976683) (lf 3391859)) (node (lf 100617059360903) (lf 62127843434573) (lf 133605898215603) (lf 136351656640566)) (node (lf 11745452199) (lf 188022394601542) (lf 8658067569) (lf 11745452199)))) (node (node (node (lf 13745036271623) (lf 11289920815357093109778) (lf 136904298930389) (lf 3244315)) (node (lf 117108525703317) (lf 103916399583387) (lf 123709890896033) (lf 3359067)) (node (lf 4228128791) (lf 8560262142083443769480) (lf 13429788193594314162220) (lf 3416479)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 1135041812513849524) (lf 131955220676686))) (node (node (lf 13624369291) (lf 7852204085) (lf 120410684874907) (lf 3309867)) (node (lf 100065692762246) (lf 103916399599773) (lf 57731273482311) (lf 3162467)) (node (lf 53328528777233) (lf 981897982156300426) (lf 13577380161132188991536) (lf 131951059927056)) (node (lf 129205167022219) (lf 6107586579) (lf 13872528070710125068344) (lf 128658296356966))) (node (node (lf 1187857) (lf 11437260579116744491030) (lf 105180088500219139439820828) (lf 3277113)) (node (lf 3959644171) (lf 1679561) (lf 13282196226605859799080) (lf 3457387)) (node (lf 56628003282983) (lf 8707854109071898132620) (lf 63228563054643) (lf 128653330300956)) (node (lf 11879686285) (lf 14832804051) (lf 139104664527069) (lf 11879686285))) (node (node (lf 10403094675) (lf 101717107875993) (lf 139103322218653) (lf 3244363)) (node (lf 33537319477275) (lf 1646665) (lf 1630361895557480490) (lf 3539315)) (node (lf 1035923583082487942) (lf 44535523123217) (lf 66528306159701) (lf 126456320278586)) (node (lf 62125695688721) (lf 1777753) (lf 8657969249) (lf 62125695688721))))) (node (node (node (node (lf 1204363) (lf 132503030849681) (lf 8120967257) (lf 3260675)) (node (lf 14161207443) (lf 1116994424494424216) (lf 9298167940976408625308) (lf 3457359)) (node (lf 121506572230805) (lf 7047094345) (lf 129207784521898) (lf 3342709)) (node (lf 3825606697) (lf 53331750395921) (lf 68727597867061) (lf 1835104))) (node (node (lf 110511187435657) (lf 133602810945683) (lf 136904298930329) (lf 3490079)) (node (lf 204823) (lf 103366643761306) (lf 123709823778976) (lf 3539291)) (node (lf 157234323783702) (lf 50033081278475) (lf 139104127639725) (lf 3473791)) (node (lf 58827026554891) (lf 123709085524113) (lf 1990887) (lf 126458467762266))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 1810525) (lf 3522863)) (node (lf 7969714099905612644488) (lf 851282596235411612) (lf 15638257863) (lf 3408231)) (node (lf 123705863938193) (lf 7315497035) (lf 132507057856689) (lf 102264782405656)) (node (lf 1417261) (lf 133055538430163) (lf 16712016089) (lf 136355146301546))) (node (node (lf 97316510998665) (lf 12282388631) (lf 139103322218715) (lf 3522875)) (node (lf 120407060603027) (lf 5302198343) (lf 136905372803241) (lf 3285391)) (node (lf 56628540137479) (lf 183623744045126) (lf 16443662563) (lf 1490998)) (node (lf 11142112670088899674150) (lf 14564368533) (lf 139104597409980) (lf 11142112670088899674150)))) (node (node (node (lf 4764917767) (lf 1080961228892078224) (lf 8120901657) (lf 3350935)) (node (lf 7748434236364146507923) (lf 32439015923739) (lf 53332287299617) (lf 3359063)) (node (lf 121508719730829) (lf 13490512009) (lf 68726792478797) (lf 3424633)) (node (lf 12416524455) (lf 123709085573325) (lf 139104933028083) (lf 1982578))) (node (node (lf 2885902347) (lf 133603213598867) (lf 1794139) (lf 3195173)) (node (lf 3691175943) (lf 68723570860085) (lf 194620672491619) (lf 3318163)) (node (lf 2214830097) (lf 120410416455883) (lf 1135039063399416012) (lf 85771570872336)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 2039929) (lf 138553095848026))) (node (node (lf 13892722823) (lf 12685058197) (lf 53332555816989) (lf 3326259)) (node (lf 7969822190145161560200) (lf 516155) (lf 1908841) (lf 3539303)) (node (lf 160532187676712) (lf 14027432139) (lf 132506990739632) (lf 133051108442136)) (node (lf 4094042157) (lf 5973385299) (lf 2072701) (lf 4094042157))) (node (node (lf 3422724115) (lf 66524279136297) (lf 139103053766861) (lf 3195205)) (node (lf 120409073868947) (lf 56630151012359) (lf 1117024664621220008) (lf 3506545)) (node (lf 127005338443943) (lf 114363102478534) (lf 16309313747) (lf 126456051843126)) (node (lf 97318524510375) (lf 5973368855) (lf 1056831) (lf 97318524510375)))) (node (node (node (lf 1630343) (lf 63225878470707) (lf 66526963769369) (lf 3547567)) (node (lf 86321931657363) (lf 11584834533905444192282) (lf 12987084341976316379168) (lf 3490135)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 68726792233005) (lf 3219847)) (node (lf 11879653513) (lf 114912858284177) (lf 139104933028021) (lf 123159127523406))) (node (node (lf 1400971) (lf 4094074931) (lf 1558296054712582170) (lf 3326245)) (node (lf 100615582834835) (lf 68723570745373) (lf 16242229475) (lf 3490145)) (node (lf 6509830161) (lf 120410416439435) (lf 1974385) (lf 119856431841296)) (node (lf 102816082649227) (lf 63228026200147) (lf 70926620893241) (lf 133055940280416))) (node (node (lf 95667176423558) (lf 11437260579666835947558) (lf 68725987057749) (lf 3473719)) (node (lf 50031738724379) (lf 630857) (lf 66528037642313) (lf 3359083)) (node (lf 12081004712) (lf 14832771277) (lf 1085497268139327664) (lf 119857237147676)) (node (lf 12684992683) (lf 7852466261) (lf 14020102025498824900668) (lf 12684992683))) (node (node (lf 5570256915) (lf 11511025036863824265240) (lf 123709890928797) (lf 3342661)) (node (lf 981886983818403986) (lf 113263121064070) (lf 1630362445917470794) (lf 3424627)) (node (lf 127005875364007) (lf 44535523155985) (lf 1099011914909499570) (lf 138550679928886)) (node (lf 96768768688294) (lf 188022394601494) (lf 8658067553) (lf 96768768688294)))) (node (node (node (lf 40133852274697) (lf 102816619602099) (lf 123709622493337) (lf 3359007)) (node (lf 954862087250813074) (lf 102816351084699) (lf 123709622460577) (lf 3391835)) (node (lf 4228079639) (lf 1663051) (lf 139104396091627) (lf 3359103)) (node (lf 1400875) (lf 132506252353741) (lf 1135043461982617780) (lf 133054732320846))) (node (node (lf 13624500363) (lf 7852236853) (lf 120960977617098) (lf 3408175)) (node (lf 1253401) (lf 139100906021037) (lf 1612345848116297798) (lf 3260771)) (node (lf 53328528744465) (lf 1053955576194228362) (lf 13577312604388730732592) (lf 136349106503696)) (node (lf 837765199746654346) (lf 7718199315) (lf 13872528070709319761976) (lf 131956831289446))) (node (node (lf 44533509529617) (lf 12416639155) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 6107127819) (lf 1745097) (lf 136905372803303) (lf 3506539)) (node (lf 56628540153895) (lf 1695823) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 15906250925) (lf 16443416787) (lf 139104664527037) (lf 15906250925))) (node (node (lf 12013707411) (lf 136901614297241) (lf 139103053717661) (lf 3342667)) (node (lf 51129505521691) (lf 5436416071) (lf 130307900137643) (lf 3178869)) (node (lf 1035927981128999046) (lf 62128917192783) (lf 66528306159669) (lf 128655343566906)) (node (lf 11216124826914660876304) (lf 6510288981) (lf 3162371) (lf 11216124826914660876304))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3e39981fd0ec5 0xb8a3e8c37f06c1 0x1c8436247d38622 0x187e390861e8d8b) (w 0x1ad23eac7110e1d 0x1c3e38787d78e22 0x13442dc47d98932 0x1f7639485f08fb7)) (q (w 0x1f8631387df8c2a 0x1c7c2f847e3824e 0x1f9638586198c32 0x1ac23f3c7210e15) (w 0x1c8438f47e98e42 0x12643f5c5f10d62 0x12fc362870a8fdb 0x18d23f7c4d10fb6))) (q (q (w 0xb6c0a786750d5e 0x1fce3f285bc8fe3 0x13143fac6130d95 0x1fe63f287da8fef) (w 0x10fa328c7e70ca1 0xd3c3e947e7866a 0x1ff639086e88ff7 0x494314c6170c51)) (q (w 0x1ffe2f8872b01c2 0x146c33887090dc5 0x185c395451b85b6 0x1bb431248018be2) (w 0xb343b148038c86 0x20161698766859b 0x1262403c1a503d1 0x8bc0044809880e)))) (q (q (q (w 0x192e38a864a9017 0x17cc2c382af0bad 0x203e01c8504901b 0x20460eb81d90bcd) (w 0x1e4a409c1450f0d 0x20563c2878708ce 0x1fea40bc51f0a99 0x110425284a707b6)) (q (w 0x1c2433848198886 0x207616d86a91037 0x147c280481f88ba 0x1e4c16087789043) (w 0x1c6c38e86b29047 0x209e1cc84a8904b 0x312414c2c10549 0x1ae435b482b84fa))) (q (q (w 0x20be3768686905b 0x1a22418c3a50951 0x20ce32286898d72 0x22308c6110ca9) (w 0x1a7232ac0e701d6 0x20d6358869d8e42 0x197a332c6150cc9 0x1a9241bc6210e3a)) (q (w 0x17dc3c946658cca 0x2241dc8131073 0x1c6241ec0e501d2 0xe4c171469d8d3a) (w 0x12a423c8475107f 0x119441f4841894a 0x1c9639285f0907f 0xb8c23c838f094d))))) (q (q (q (q (w 0x210e4208425083e 0xb8a400c8010cb1 0x110a422c47908ea 0x190a423c46f065e) (w 0x1c07b48498c26 0xe3c17140f781f2 0x1a4a425c78301f3 0x213e311884d8e22)) (q (w 0x1c84347485187f2 0x214e30886228d1f 0x1bc62a186170de1 0x17c432186ed0e4d) (w 0x191a42ac1eb0c87 0x1a640f588578c2e 0x216e426868490b3 0xb8a42ec36507f2))) (q (q (w 0x101c3ba485f88de 0x1a3c35848618eda 0x219638e871a90c7 0x18ba30ac6150c4d) (w 0x189e0a7865b0e2e 0x18cc10e86090c99 0x182633682da843b 0x183e0a7860f0c6d)) (q (w 0x141231bc1b903ed 0x1c8434048678372 0x21ae38e869e90d3 0x17cc3c8486d8d22) (w 0x21c62fc879090df 0xd94439c82f0c49 0x1e1c2fd879090eb 0xdbc1a882e290ef)))) (q (q (q (w 0x21440934879894e 0x21f6388868490f7 0x1e1443fc3bb0f1d 0x220e16a87629103) (w 0x1eca42ec85d0f05 0x200c0934885895a 0x13b2401c2d503d6 0x221e2a9854f0626)) (q (w 0x22263be80d30eb5 0x1552394c6b90e51 0x1baa445c311062e 0x138418e46eb8c26) (w 0x1c8436b488d872a 0x8c2447c70b0daf 0x224615182a70112 0x198437bc7110ded))) (q (q (w 0x1bce39086f28cc3 0x15542a783590a65 0x1552449c19b0e43 0x14cc16e835909da) (w 0x224e4498895910e 0x225e0a881550509 0x11042228351067d 0x226e0ca820c9133)) (q (w 0xa9244ec70b0b7d 0x70a44fc2410492 0x228615282ab03ae 0x18b4451c7150bfd) (w 0x16f2452c14f0002 0x1c7437a48a78afa 0x22ae0d281ec9153 0x1bd637a871d0d8d)))))) (q (q (q (q (q (w 0x17fe30085ff0001 0x712300c57b0ac5 0x1c7431f48ad83aa 0x22be12182308c7f) (w 0x199a458c39505c5 0x15ec2ec46178c2e 0x184e30986568ccf 0x22ce01d803d0a0d)) (q (w 0x22d60cf85090a05 0x22de01b80390a0d 0x150a45cc4d11139 0x140a45dc38b03fa) (w 0x1ff434048bd8a3e 0x1ff62bc85e48d03 0x1e0a45fc51f0bc9 0x178c28048c1866a))) (q (q (w 0x168c2d084b69187 0x231e2d584b6918b 0x11ac42f48c98b52 0x166a465c43f10bf) (w 0xafc0ab48cd87ca 0x1ff2468c2bb119f 0x11023fec55f0a12 0x1bb436e48d381de)) (q (w 0x1792331c66311ab 0x1b2a46bc5eb04a2 0x9442cd46138c26 0xa4a365c5eb0bca) (w 0x198c14a48d9842e 0x1b62331c1a509f6 0x237632988db8e3a 0x8c246fc3c1087d)))) (q (q (q (w 0x152429848e1848e 0x239625684fc91c7 0x1b62473c4e10a99 0xfa42f5463f8c7e) (w 0x23a626784be8db3 0x128241fc463107d 0x23b623388eb8732 0x176a477c3350889)) (q (w 0x9440ab48f18a16 0x1e42479c5e50bd6 0x142c2a048f584e2 0x1c4638886c891ef) (w 0x212e3c183931095 0x1d4a47cc46505c5 0xf8c17148fb8566 0x23fe232843e91fb))) (q (q (w 0x13b2107c155041d 0x24062a685530332 0xa1a481c42305c5 0x118c47c490582a2) (w 0x1e24256878a920f 0x1ff63fe84f69213 0x14c2485c8d509f5 0x17942f4890d83c2)) (q (w 0x3e61c980f8921f 0x191a488c39906dd 0x228c33646478de2 0x74336c2db0002) (w 0x30c04a8093003e 0x167a049c1390182 0xb8a04ac5e104a2 0xd5c2524139874a))))) (q (q (q (q (w 0xb74170842d0952 0x178611582aa8b3f 0x1262378c3e50bc9 0x1ae437748a38716) (w 0x244e19a836e8ddf 0x53a48ac4670bd1 0xd44220421d843a 0x29c0914917888a)) (q (w 0x246e38e86209233 0x125248ec57b0fe5 0x21ac391491f8fd6 0x248e2f884331243) (w 0x249619083270cd9 0xcfa493c1e10bc9 0x24a6220843f007a 0x24ae12c8853024d))) (q (q (w 0x1592496c35b0a65 0x16e2147c4fd051e 0x13da497c4cf0af2 0x137c2aa49318a16) (w 0xfe443184989267 0x3841678122926b 0x1a7e48d869e926f 0x246e0708437126e)) (q (w 0xe3416d881b0d19 0xef41d9866c871b 0x109420f82e28d1b 0x240e20e89029037) (w 0x10da09cc39f0271 0x24b249cc32501aa 0x24ee2aa854d03be 0x10cc36e86ed0d45)))) (q (q (q (w 0x94415146dd89fa 0x34c091493d848e 0x1f642df493f859e 0x17c23ecc4d1082e) (w 0x20d424a47238e46 0x1f7c3524835886a 0xcc429285008fbf 0x1ade37786b69283)) (q (w 0x17c2377c80104b1 0x1a1c37687278e4e 0x48a376c3670d0f 0x214c12c48018fc2) (w 0x1a4c3eb849490a7 0xfdc42781268d27 0x250e227891e8faf 0x2cc428c8510245))) (q (q (w 0xde424c494585a6 0x105e20b8494928f 0x1a5a4a4c4b1097d 0xfe4394c5f10e52) (w 0x253622d891e9297 0x1c8a4a7c1d9037d 0x1c6e38d871d8e3a 0x113448f49518baa)) (q (w 0x19de33b82da92a7 0x255629a81d90a0d 0x1c7e38f87e90921 0x252a34bc6b90d2d) (w 0x1caa3f4c0b305a6 0x255e2f882970c2e 0xdba32cc66b0cb1 0x5c1b7495986e2))))))) (q (q (q (q (q (q (w 0xbe24aec39912b7 0x48a4afc36f12b6 0x134425f49618166 0x19c633882da92c7) (w 0xa5432fc71d0cbd 0x25962c785e48e3b 0x3e44b3c33112bd 0xccc47f496985c6)) (q (w 0x25ae070843691ff 0x146a33ac67505b5 0x1c3c2dc41d183a2 0x13140c284dc8a37) (w 0x1c7c2f8470f897e 0xef41d989248e3f 0x1a9635c86a492db 0x96235cc0f10889))) (q (q (w 0x197c149496f8166 0x140401f833c8cbf 0x21f436449718a06 0x164423a85e48d93) (w 0x21f63f584968b23 0x24862f889210869 0x25ce25383e30951 0x1f424bac2eb06c1)) (q (w 0x137c2a6497785d6 0x25ee43a812492f3 0x1f6a04ac3e90129 0xbd444647db8bf2) (w 0x1fbe2fc87ee911b 0x2582451c5fd1145 0xb4c495496185a6 0x1f662fd87d89257)))) (q (q (q (w 0x2305c60b0001 0x180c000460d8c1a 0x181630280008c07 0x53a000c6070001) (w 0x18bc0a746078c5a 0x18be318814e8c5b 0x53a318c633029d 0x19bc16d414f8c6a)) (q (w 0xb6e33982da8c67 0x186a2f8c72b0be1 0x1c5435e461b8cd6 0x19ae38a86788c6b) (w 0x180a337c7170e01 0x1c5c31646038e2e 0x18ce38b86328c5b 0x18ba302c7090c09))) (q (q (w 0x1c24338462f8e12 0x19ce37386be8ce3 0x18c2000c6e70001 0x1b9c16d46318dce) (w 0x19e635786aa85b7 0x19d2305c6af0c15 0x19a431d46758d5e 0x193e334864e8c77)) (q (w 0x238a306c6690c19 0x17dc4a9466986b2 0x102c20086748d57 0x1af619289748d5f) (w 0x1fc235fc86b0d05 0x70a26ac4d309aa 0x75c164403b8076 0x1c04588a08dcf))))) (q (q (q (q (w 0x1c26197895e8e03 0x258238ac85b06cd 0x14a4480471781aa 0x238e43981248e57) (w 0xe41a0495386ce 0x14ca4bec36f12eb 0x25fe2a6855503be 0x49c05880ad0c19)) (q (w 0xbb4173866c9303 0x261622a89389307 0xe844c3c147094d 0xdc0e1498988f6) (w 0x263606a89189317 0x17ac27181db0419 0x263e294854d0aa6 0x25ea4c8c3b10881))) (q (q (w 0x21943634993825e 0x1a7634e84348d8f 0x12fc21986a50d99 0x1752366c32505d6) (w 0x2194219855f09e6 0x26564ba895e89e7 0x17a2090c84f0241 0x76429a499787be)) (q (w 0x25564aa85009333 0x224cdc0a907ed 0xb9c492499d802a 0x19d4369499f85da) (w 0x29c09987d68da7 0x183436a49a1881e 0x268e28f89708dab 0x14644d2c6750dc9)))) (q (q (q (w 0x235434a49a783a6 0xbac25683f509ee 0x24c24d4c3bb064a 0x15ec25687db111e) (w 0xae01580ca911f 0x26ae28a85130fe1 0x110a4d6c595121d 0x17924d7c31f01a2)) (q (w 0xc7c21f49b18b2a 0xcd44aa49b38762 0x26de17584be936b 0x1a82128c2510bd5) (w 0x133c2a649b98dee 0x248e19289229377 0x1c7a4dec3510a01 0x120417149bf86fe))) (q (q (w 0xf8c37849c188fe 0x270e10481568de3 0x16ea4e2c6f10d95 0x271e26c8543030e) (w 0x14624e4c50b0ba9 0xc242a645198dc6 0xc4c2a746e3861a 0xbb41b349cb8aa6)) (q (w 0x273e2598500939b 0x16e42df823d0b15 0x147c29489288b17 0xd241a2836093a3) (w 0x27561a9833e93a7 0x275e29083330a01 0x14ec2a1834d03a1 0xd1427b41d189a2)))))) (q (q (q (q (q (w 0x209424a49d9869a 0x15ec4e449db8bb2 0x16ce2d985629393 0x70a4eec0250339) (w 0xa924efc2ab057e 0x12fa4f0c5e90ada 0x3b415249bb9376 0x273c1a8897093c7)) (q (w 0x22bc15344b38966 0xc5c40b49cf8556 0x84412c49e58622 0x3a415349e78cb2) (w 0xf2a4f5c1bd13d3 0x23fc4f6c4430116 0x27be17084650666 0x155a4f8c139094d))) (q (q (w 0x2c449249f38a12 0x27de17583f493eb 0x14ea380c08d0e01 0x133c4f949f98a26) (w 0xb74270897e93e7 0x27f618f844293f7 0x22c4ffc33f0885 0x280649483cb000e)) (q (w 0x205c4b884e1096d 0x1ec0504a038a3e 0xb8a03dc0cd019e 0x2662502c47108da) (w 0x2666280850706b6 0x110c1d8831f0ff9 0x2b41fd47fd8882 0x13941714a07877e)))) (q (q (q (w 0x10a421082e29413 0xf8c1ab87d28843 0x282e290854c8fa7 0x17aa4f6c9ed087d) (w 0x17a2506c527057e 0xd92507c5970576 0x1bdc2af4a1185d6 0xb142f54a138e4a)) (q (w 0x285e01280cc942b 0x205a50cc1d50419 0xeec4fb4a1b8272 0x282e09c8a0a943b) (w 0x1b7a50fc7291439 0xd5c1714a21905a 0x289629585e69447 0x289e171852912c9))) (q (q (w 0x27b2514c3c110be 0x28ae4da899905c2 0x28b61b7830b12bd 0x27b2517c3db0fcd) (w 0x12c0044a31865e 0x163251ac04f1467 0x28de2af85650472 0x28e61f483df0fcd)) (q (w 0xb8a4cdc4091335 0xb8451849ad935a 0x217c4d882e29477 0x28ae19a8a2a9363) (w 0xbca51eca050885 0xbce1fb83f5001e 0xce451fc0370a0d 0x28be1f18a2e9483))))) (q (q (q (q (w 0x1622521c0b3024d 0x23f22c4c6750e0a 0xf5c2c44a4586a2 0x8fe2ed85d5047e) (w 0xf5e1e280ef0889 0x25fa2c4c3911161 0x22c6171839509ca 0xb8a4b3c2dd12cd)) (q (w 0x147c4f28a478de2 0xb74170842a9493 0x293605989369497 0xaaa527c3170855) (w 0x1f942df4a51845e 0x294e14d84408fcb 0x1c12326c64d0435 0x1adc24c47058cea))) (q (q (w 0x6a427e4a558a76 0x146e28d84988353 0x1b2a52bc6970df5 0x5ea52cc2e10a52) (w 0xd64486417b831a 0x14c2486c5e90bca 0x1adc2a14a5b85c2 0xfda35bc38b1146)) (q (w 0xeec1fa4a5d8776 0x150e268854294bf 0x1f5e05383bb0fad 0xfea45cc6191171) (w 0xa52436c43310da 0x119451846658cca 0x240c23289ec9463 0x298e185897c94c3)))) (q (q (q (w 0xb7418589e512f9 0x86c327867694cb 0x129c21188448c9f 0x164c2f34a678952) (w 0x29ae2a285e494d3 0x14a42a685c90bc9 0xb8c1ed892894db 0x29c604683ca94df)) (q (w 0x276a539c38f1205 0x95410d4a7588b6 0x12bc2af85610772 0x183c30386c30c96) (w 0x16144d5421b9356 0xd5402342558b0e 0x136426b821a86ab 0x1f6c15b82b50566))) (q (q (w 0x27242ea85bd0b72 0x1bcc2f7857b0bb2 0x1f5435988650d62 0x35c21a421b8d6a) (w 0xade0db82a6856b 0x176a1dcc1b90555 0x37430644af8566 0x37c30544d781b2)) (q (w 0x11dc17144d981b6 0xd2c28e458788f6 0xa9c12182aa8c97 0x1bce2bd855e8d6b) (w 0x5ea4d5c0ed054d 0x20d20bdc01503e6 0x13240fb41f3889e 0x20d60dc82a68993)))))))) (q (q (q (q (q (q (q (w 0x17a253bc3db0791 0xf8c47c4a798486 0x110c045843e91f3 0x21ee053887a94f7) (w 0x282e20e8a0b1205 0x29f61f183db0881 0x29fe25a85770b59 0x287244ec68f1139)) (q (w 0xcf2540c2eb0e2a 0x2a0e283850306a6 0x1102382c7050b15 0x11cc07682c113c2) (w 0x2a16103888a93c3 0x206a543c39b094d 0x64c0bf4a899312 0x2a2e0b781f68327))) (q (q (w 0x2a3615380890545 0x492547c1db0aa5 0xbd41714a9181aa 0x23142814a93908e) (w 0x26ee3fa89ba952b 0x11254bc85f0881 0x1bd42af404583ba 0x1bd60d0860e83bb)) (q (w 0x221a54cc0130011 0x7aa443c1510402 0xd3c1d646478c8e 0xb8c1f184409537) (w 0x2a7e12182c8953b 0x2140044aa183b6 0x110c1ee8a229547 0x14442eb4a23888a)))) (q (q (q (w 0x2a9e0e588a4954b 0x2a72554c1b7139d 0x253c2804917922e 0x18fc27d494f8a0e) (w 0x2a7618780c68c7f 0x141a555c8d509f9 0x5744524aad866a 0x1424282415d82ca)) (q (w 0x22a42b14aaf863e 0x2ace10b82569563 0x32a55ac1e10a69 0x277c1524ab7832e) (w 0xf2c1ee844293bf 0xf741e54ab98d72 0x11ac4cb8a969577 0xabc148499785be))) (q (q (w 0x3e2109c2cb0426 0x2af625284a908ee 0x69455fc4ad09f1 0x2b0e18682f89583) (w 0x1532562c30b05f1 0xd4c2834ac789ca 0x190c0f64ac98a06 0x17f41bf8a548c87)) (q (w 0x2b2e05983f694ab 0x2b363c381370e65 0x140a567c45b0929 0x1ac5664ad18a46) (w 0x2cc4954ad38256 0x2b562fa853a9257 0xd9a56bc37f06c5 0xdfc3c14ad985d6))))) (q (q (q (q (w 0x140c55a82a695b7 0x21a41b24ab59592 0x182c31e4add85d6 0xd44ce41ab8356) (w 0xa9c546860b83ee 0x179c1f4859a933b 0xa8a570c5eb15bf 0x18d42584ae384be)) (q (w 0x98613081f695cb 0x2b8c573c1af02ad 0x220c402827b04fa 0x982571c2cf0ef2) (w 0x2b9c0ab8ae303b6 0x201413d827d0ef2 0x1112130c2cf1106 0x169c3c74ae3811a))) (q (q (w 0xb36166877895d3 0x1e22575c5ab0ecd 0x23245414aed85d6 0x2bc612482a295df) (w 0x7da579c8c90a05 0x55c57ac195031e 0x149c56f8a0c95ef 0x1b142604adf857e)) (q (w 0x2be615f88908d8b 0x166a1e4c3dd0791 0x14ac44346d98db2 0x2bc61208af095f7) (w 0x1e722ccc6d90b31 0x7ca36cc3810716 0x4e42aa41f38bde 0x4fc1c587d88f3b)))) (q (q (q (w 0x1de4165876695fb 0x2bfe28f854e8597 0x1da2510ca2109f9 0x1a4c52e4b0185d6) (w 0x2c0e1ad85308d27 0x141a541c1b91505 0x169c53f4b058372 0xb7416f848494ff)) (q (w 0x2c262bb878e960f 0x2c0e2f38b030bd1 0xe9c1714b0b849a 0x8040ab43a18742) (w 0x120a587c205161b 0x27041ab884510be 0x6c4568448387d2 0xcec07584429623))) (q (q (w 0x2c5617083ac9627 0x71258bc37f092d 0x2c660a88af5006e 0x31a58dc4d10a79) (w 0xb044d54b1d804e 0xb7c09c89fa9357 0x147c12888be963f 0x179c24185ea84a3)) (q (w 0x2c8626f854e8907 0x2c8e2cb82bb0bcd 0x10da592c1390941 0xea41714b27864a) (w 0x2cae07684409653 0x12fa596c6c9097d 0xb0c2f441dd83ba 0x2cc618b84ee965f)))))) (q (q (q (q (q (w 0x7aa599c1a509f1 0x111c2f54b359066 0x20e641c8786966f 0x1fde25687f70e4d) (w 0x32259cc3bb10d9 0x16943b34b3b84c2 0xc4e18984ee967b 0x13be16f82e1075d)) (q (w 0x130259fc3250f91 0x10243a646c78d8e 0x10243db474d8f66 0xdc0fb474f8e9e) (w 0x169420387908f6f 0x203e0dd880e9683 0x2d0e16e881b1061 0xeec52e8a570ac9))) (q (q (w 0x2d1e2738720968b 0x2a8a49ac2eb1269 0x2d2615282a7036e 0x33a5a5c4691031) (w 0x10841408b4d8136 0xc5c18d80ce969f 0x77c3344b5189da 0xce01983548cd3)) (q (w 0x2b1a1aac5f511ed 0x17cc33348f7872a 0x23c62fa88f08ccf 0x29924c6c12d1319) (w 0x17f458b4a658622 0x2b7e0aa8ade962f 0x1fe25a3c151168d 0x17cc48e47f98bf2)))) (q (q (q (w 0x1c2616e8708923b 0x271a4dfc5fd137d 0x17ec28d49c78bf2 0x298620e8a608a37) (w 0x2722521c2d31485 0x1c55449c98bf2 0x280e16e8a029553 0x14c20e8c5f903a1)) (q (w 0x140794b5383b2 0x81c3ce40f38006 0x7ce1dd81f296ab 0x1d063d183810e81) (w 0x2d5e39783810ea9 0x5f25acc6c30961 0x29d25adc1530b56 0x22741fc4a758bde))) (q (q (w 0x22762f782eb09a2 0x24d61bf85ef1269 0x2d76316865b04ed 0xb841ee83af0941) (w 0xfc0df43af85be 0x1e425afc5030a02 0xe0c3cb4b618b4a 0x2b2429a4b638e72)) (q (w 0xc9421c45358a06 0x2d9e19284fc96cb 0x26725b4c5a90f1d 0x20c07a4b6b8372) (w 0x2dbe0d881f696db 0x14025b8c3b1011d 0x9d43f84b7386d2 0x20c0be826884eb))))) (q (q (q (q (w 0xeec2af417d800a 0x14ac2cc8a248fe3 0x12b436385d68b33 0x55a363c5ef0a16) (w 0x127c5164a25843e 0x2dde26885ba96eb 0x2b8e0778ae30549 0x1ae25bcc0ed0885)) (q (w 0xaf45124b7b8676 0xa825bec2ab054e 0x12525bfc2b9043e 0xd4004421b8436) (w 0x2e0e00980831703 0x105a585c1551615 0xe0c1aa44178bde 0x2e1e2078a5c970b))) (q (q (w 0x2c0c5708a5b0b35 0x158e52b856294b7 0x199a52bc0e916fd 0x1a761dd84550d3a) (w 0x1b1e2bd84d10d8d 0x2dfe29a81df0a05 0x9a21aac68106a9 0xc7c22246819706)) (q (w 0x17cc38d86669707 0x125441286669713 0x2e36077860a9717 0x2bda5c7c21704b1) (w 0xaec1524af795e2 0x249e49385e89723 0x1d5a5c9c1af1519 0x18fc403475781a6)))) (q (q (q (w 0x198a31fc2cf034a 0x3843ab4663859e 0x2ccc46e82568eaf 0x85c16884ad02c6) (w 0xd1c1e986d291bb 0x1584181818909ba 0x130426284fd0aca 0x12b40d288dd03ce)) (q (w 0x195c46a87f51092 0x85c12b86531152 0x15920c4c2d102c6 0x218c24943479372) (w 0x124e054840914ba 0x1db43a284090fad 0x1cb226ec92b0ed6 0x1fb209dc13d0276))) (q (q (w 0xb3c559413d8bf6 0x2cc05387448ca7 0x4cc09a87388caf 0x1ce630886848da7) (w 0x1df405281631005 0xe742aa47458e8e 0xb3c2fa87268e8f 0x218e059825a9007)) (q (w 0x130232fc2cf0cbd 0x165c43b46138c26 0x1f3c3c648dd9072 0x1dc40b187bc9567) (w 0x206a5cac1eb100e 0x5544824b9788f6 0x19963328436920b 0x27e25ccc1b91355))))))) (q (q (q (q (q (q (w 0x7844ce49f9870a 0x116422b86769737 0x2e7e19d8506973b 0xa924a3c415128d) (w 0x340b44ba18446 0x9bc136860e9747 0x2e9602081108c1f 0x13e25d3c0e50549)) (q (w 0xcd453d4ba991aa 0x2eb619a895a9757 0xa1a26bc4d70249 0x17fa143caf515e2) (w 0xb3c30c4baf81ba 0x146631785189763 0x2ece29083330a09 0x2a245dac39b0951))) (q (q (w 0x129423b83a09513 0x262440d8bb78952 0x176c27a84369773 0x2eee1c7870889eb) (w 0x17fa518c2e11461 0xe3c40d4bbd815e 0x2bfe2718afe977f 0x2f25e0c81b0949)) (q (w 0x1a7c49c4bc3812e 0x2f164e5885e9273 0x206a0c9c0150325 0xf4c2c64bc786b2) (w 0x2f26272879c8b1b 0x2f2e4f8841d0949 0xe8246cc2cf11b1 0x2f3625284a7083e)))) (q (q (q (w 0x2dda32fc2170cbd 0x5242544b778bf2 0x222c1ad82e2979f 0x3645d74bd18aa6) (w 0xac40b0815b0c0e 0x255c148821303da 0xb3c2f8861710ae 0x5860558bbc82b7)) (q (w 0x12a2109c9031061 0x11ec07c86079206 0x11ec4814baf88ee 0x16225dec4a70952) (w 0x16342b24bd38b2a 0x147c2a9458d8ac2 0x2f5e1d584a697ab 0x2f425ecc3ab130d))) (q (q (w 0x2f1c4e24bd187c6 0x2f1e23384a7094a 0x12925edc3990aa9 0x14b45044bdd908a) (w 0x2ca2296c5530aaa 0x14b62968a098746 0x93612682490bcd 0x239a594c4ad0ac9)) (q (w 0xea42aa4bdf8752 0x236c27e4be189c2 0x2f962568be38e46 0xb8a4c3c469130d) (w 0x240c2524be789d2 0x2f360a48bcc97d3 0x2fae23b81391779 0x31a5f6c27b1699))))) (q (q (q (q (w 0xaf40ab4315862a 0x6bc3904bef8572 0x27a60db89e897e3 0x125c20383810f41) (w 0x138c3a34bf3892a 0xa9437382aa97eb 0x181430e80e28dcf 0x2cc429896081c7)) (q (w 0x214e22685d88c3b 0x1cfa5fbc0250195 0x1cfe5f98495080e 0x1d863b08b571011) (w 0x116c3e687411011 0x1cf239fc73f0ec2 0x1b6636c873506fe 0xe74273820b0aa9))) (q (q (w 0x1cf647a87488e6b 0x2a423a0c16310a9 0x1ac23b0c5f10c52 0x101c4a146c58d8a) (w 0x21561bf87ec9013 0x275247ac4e90aa9 0x2bfa27fc03f09fe 0xd407a49438416)) (q (w 0x24e649c8a9093ab 0x2bfe0b18b351421 0x269a59ac0db0cd9 0x269e2ea85d90696) (w 0x2e425abc043022d 0x55a5f9c157144a 0xb145ab4bf9848e 0x11b404e811296af)))) (q (q (q (w 0x2fee04d80c4813b 0x2fd250bc27d142d 0x8a45d34bf58416 0x82c2748746974f) (w 0x6d429181e28e8f 0xb0c0ab41e38086 0x112c224867697fb 0x153c0f0872097ff)) (q (w 0x1f2422687a89803 0x301641187529807 0x9e2603c57b1425 0xed433646278c4e) (w 0x302e09887529813 0x17bc2b28661052d 0x19862278752852f 0x10d2606c52912f1))) (q (q (w 0x303e1dd8a5d0236 0x304606f832b0871 0x664609c1d502ad 0x1e6c50e87bc982b) (w 0x306619d8008982f 0x1cba60dc1350e91 0x4ee09d8743027e 0x4d609b81350e59)) (q (w 0x1c1209bc335129d 0x147c5af413f87b2 0xa944cb8a7087b3 0x1cb607684731656) (w 0x141a1f4c3e90b39 0x138c39041bd837a 0xe141c4813e8b3b 0x4f448f87f90e16)))))) (q (q (q (q (q (w 0x1ac209fc4d10c32 0x1cbe1bf849915ba 0x1ada3a1c4d11175 0x12b43fe48bb83fa) (w 0x34c3af875d132f 0x23923afc0d11112 0x239618f8889834a 0x2722538c50b12a1)) (q (w 0x26644f64add88b6 0x1fe2199c2e10666 0x7945594b5f8af6 0xa4e16782929567) (w 0xa4214ac2cf0529 0xb3c4034291859e 0x2c2e1248b0a900f 0x2c6a4fcc5f513f1))) (q (q (w 0x8240f14b1b8bf2 0x17e62fc874283c7 0xeba2ccc1550b31 0x2240be43af87b6) (w 0x1996167866482fb 0x2f223a1c1431511 0x50c5dc4a8985be 0x1876169861c9773)) (q (w 0x255a3a0c2d10e81 0xb3c5ca4957859e 0x1ade2fe86b6972b 0x1cb238ec2cf0e39) (w 0xb4c431472d8582 0x2e3e1678b8e90c7 0x25ba4a3c5fb128d 0x17dc429496f85a6)))) (q (q (q (w 0x78e15e81e290a7 0x1f8a296c2090a59 0xb4457f4bc985aa 0xcce4eb833295ff) (w 0x2ae260ec1310ec1 0xb7c58a4c1f8072 0xf7417089fe962b 0x1eca1eec8990796)) (q (w 0x22a427949ff8a16 0x28e427744f390d6 0x2454466859b0942 0x20bc508459b88ce) (w 0x12a44b9842c919b 0x90c5ad82689473 0x30860978a9096b7 0x2caa611c4471799))) (q (q (w 0x1fec4f64c258762 0x206c2544c27894e 0x2f3423184650742 0x129420f89f09853) (w 0x12a45318a389857 0x30b61c18a1094c7 0x129a2cfc59f14c5 0x3540904a6388ce)) (q (w 0x18de0b586368243 0x1932617c2290011 0x101c3dd40018002 0x30c62238b888c9b) (w 0xa4e15980d30525 0x1d5a619c8450bd5 0x2e1a61ac0d1152e 0x116c10d41218242))))) (q (q (q (q (w 0x2ec0418b488437 0x1eda61bc0131693 0x86c3a94c3982d6 0x86e3c687930f1e) (w 0x1e343c98b5f0f1d 0xaf41504b5f8f12 0x30ee02987828543 0x30f60538935926a)) (q (w 0x2261fc0510e65 0xb3c3bc4c4181e2 0x1de41678b5e9887 0x146c4ac8782988b) (w 0x1fbc18f82e514aa 0x15ec44784ad0a16 0x1e4c3c7878b09a2 0x394305451b8f12))) (q (q (w 0x146c0dc8ab516fe 0x1e3444184b70436 0x111c4e4878a8437 0xec43c18b2b1456) (w 0x29741fb8aed0f0a 0x1e3c3c984b707f2 0x1c2c386868f10ca 0x1d4c268857b0b72)) (q (w 0x4743c487930f1e 0x2d043c6821b0262 0x31142d48b4116be 0x2208ec5a9080e) (w 0xafc5f9421b926a 0x113c349451b854e 0xc7c51084168d27 0x1e142208445088e)))) (q (q (q (w 0x6e43c584ad0d26 0xb041558753033e 0x2ec5a48083010e 0x306c3a480a304ce) (w 0x1a4e61e8788882f 0x1ccc1bf80510f05 0x9a41358afd0fb2 0x2e44573470d82d6)) (q (w 0x7cc3a947d98556 0x34407780e50f0a 0x8a438687ef8fb2 0x306c20b86930012) (w 0x86a20bc7890e92 0x86e3c480a3016e 0x1e2c24a84ad0d89 0x1d4c3c28507089e))) (q (q (w 0x146c07480f1007a 0x1a4e0db815902d6 0x7e402486b70e65 0x1fba349c6930f6e) (w 0x24114826902d6 0x9843c4821b0d26 0x27a45d380088437 0x86c20b46938582)) (q (w 0x2d04098878909a2 0x12dc3c786930ea6 0x1de408e88830b52 0x1e0a10dc78d059e) (w 0x30743c2441790aa 0x3a407886b78ea6 0xcd44618a7a8d8b 0x1cbc02587828e1b))))))))) (q (q (q (q (q (q (q (q (w 0x1e2426888bb0e66 0x1c343c247ef8012 0x1cbc3a98783183a 0x8a44ef82a50582) (w 0x16a425b87ef000e 0x1ada386c7890ec6 0x1b1400480ef01ca 0x9f45fb46b78e1a)) (q (w 0x146c0d98bf28d8b 0x1ade5a086b68a37 0x244f581b314b5 0xa94114821f0456) (w 0x4c43a982c1054e 0x4c441e87528367 0x47435b81b30e1b 0x30bc15241b38436))) (q (q (w 0x6ce0d9878c8d6f 0xdfc397caed06c9 0x17e4399804b0f06 0x18643ee86e90d12) (w 0x1fbe10d87630f12 0xc7c19a88890f15 0x125409f84470886 0x1c8c46d86190d62)) (q (w 0x1ffc3c28b41082e 0x105e3bc87630b9e 0x27045ab8bfd0229 0x442444c025004e) (w 0x9f40ab8043058a 0x25c44480c504f6 0x2b3405b81310ea6 0x2420b812b1836)))) (q (q (q (w 0x86c08e84890f12 0x312098c7ef0366 0x1e2a162c0970286 0x1e143f38a7b11ca) (w 0x215422387830ffe 0x22c2e7891f027e 0x245a0872311b6 0x1e243bc8763006a)) (q (w 0xb14012817c8117 0x3de0418c1b01ee 0x1cca09fc0e71815 0x1ba413585f901ee) (w 0x2d0409f86190fca 0x134404580350012 0x6cc09887630f12 0x22e3c6811d0436))) (q (q (w 0x1e0a07bc1bb173d 0x1ac442a88a3187e 0x22c10d8b410c32 0x6e411482aa8263) (w 0x247c3308784827f 0x6ce3498c0a82fb 0x9140958ba51815 0xfda121c2330486)) (q (w 0x1e3a20bc4071102 0x22dc2fcc78b095a 0x12dc13481590982 0x1fbe23984408cc3) (w 0x28c1fb84170762 0x122456682430cc2 0x1a5c2d484071816 0x134439287110fba))))) (q (q (q (q (w 0x6cc20388b904d6 0x1ada0d9c0090f12 0x222416242438582 0x25c20388b904d6) (w 0x2dc6058489159a 0x6cc3c4812b1836 0x4c4045821b023a 0x1e145b287828117)) (q (w 0x149c5fe41b38f16 0x130437885e90bf2 0x16a40ac842b1382 0x9a40648025004e) (w 0x1fe41358579058a 0x134439287111172 0x12245668c1b0256 0x1f420387891816))) (q (q (w 0xd400480890106 0x4c410d811d0116 0x7ca044c7910f1a 0x1e3c3a9840701aa) (w 0x47640487528117 0x2ffa098c5a90116 0x297c24a860d05d2 0x101c52e80b1015a)) (q (w 0x20b434b87890f1e 0x2b4174866c83e7 0x86e52e8a5f0162 0xb444181f30fb9) (w 0x1e4c37d86f28857 0x1a4c0f983bb095a 0x10ac3c4878f0f16 0x4c445b85a9005a)))) (q (q (q (w 0x4c63c285a9096e 0x15ec24a84f30d65 0x1e2c3c984070776 0x227c5ad41f38f1e) (w 0x1e4c5a086aa8857 0xbfc2bf864e89e7 0xfd40368a130aca 0x1f0c00484ad0776)) (q (w 0x11242258c030f96 0x1a5c48f813d0d56 0x15fe39286f70fba 0x13ca2fcc3bb1651) (w 0x4c4441811d0486 0x1e4c22681f289e7 0x7cc349808a83e7 0x4fc00441f389e6))) (q (q (w 0x15fe203857e8c9f 0x94c2bf86930239 0x13cc32781f30512 0x4763c285a90262) (w 0xb8a098c6ab0f25 0x24bc40b41f38e56 0x1f542238371117e 0x4f6392891f027a)) (q (w 0x86a279c2051871 0x86e1dd8c171822 0xf6445e81d70b31 0x101c62181308aff) (w 0xb741a989008263 0x1e222ccc97d06de 0x297c17285990436 0x1124225878f06e2)))))) (q (q (q (q (q (w 0x247c3f686970d4a 0x101c62180890fba 0x474098421b823a 0x101c10d8c43027a) (w 0x7ca08ec089023a 0x472098c2e10722 0x5ac0fb411d8b52 0x148c443421b840a)) (q (w 0x47608e87848a47 0xf6645e81d707b1 0x198601f80071571 0x2aaa15bc2b70d6d) (w 0x157c10d86f9033e 0x110c1d88157063e 0x111c59582bd0572 0xab453a89db0ea6))) (q (q (w 0x1e2c2568883056e 0x111c61246938f1e 0x253448f8a130ea6 0x1e2c25686930d67) (w 0x1a4e3c787890112 0x4fc327833b1571 0x12f625e83f48677 0x1a5c59585b90762)) (q (w 0x1acc3a984470e16 0x253448f86190fba 0x1e3c2bd833b1106 0x15ec3c4811d0d26) (w 0x1a4e3c98b410f1e 0x1ace2dc89f30bad 0x198635b8661054d 0x236c379c9970f15)))) (q (q (q (w 0x1c8c09e84470dee 0x1e243c7891f0e4a 0x47434988830e57 0x2f123e5cb410112) (w 0x162447a48098bc6 0x29641e1833f05c6 0x2440484410886 0xcec0ab820509e6)) (q (w 0x1f2c57d82b70576 0xcee08e80890d26 0x11041d884bd1425 0x15ec48f85b9088e) (w 0x1a5c3bc8bb10e16 0x1de416787890fba 0xcec3c78b410f26 0x91c53c44bd823a))) (q (q (w 0x12f4395811c848f 0x101c19d82cd0112 0x13ce19d8c42859b 0x1a4e3c486f30f1d) (w 0x55c3af82c30231 0x86c04081250066 0xcdc0e2800900a2 0x265c3bf879b0de7)) (q (w 0x1cae221844105d6 0xf2c2ff83cd0c11 0x19ea3bfc007005a 0xcfc1af82f309ae) (w 0x3c3be80ad0efe 0x135e1d883f707ea 0x1cac3c086f30f3d 0xfd417f84d705d6))))) (q (q (q (q (w 0x11042218a590762 0x1bdc46d84470692 0x247c3f686150d2e 0x1f743928723027a) (w 0x12f42038afb09e6 0xcec08e8089059a 0x4f65768782823b 0xdba08ec5a90239)) (q (w 0x22c3c242cd8b12 0xcee0778c408117 0x12f63c9845b0ea5 0x5f226bc0ef0011) (w 0x24074808b8116 0x394045417d823a 0xcec203811d02fa 0x287c3c1408b823a))) (q (q (w 0x4920bec7890f1e 0x34462187dd0c2a 0x1e3a045c08b023a 0x1e2c3c487791582) (w 0xcee1b4833c823b 0x1e12045c5a90115 0x2b34025817d82fa 0x101c00488830912)) (q (w 0x1c0404744f38116 0x1134607467b8452 0x1bce3c787850f26 0x166417c830b1539) (w 0x25c203817d073a 0x2b346058883016e 0x22424484f31836 0x55a279c08b0256)))) (q (q (q (w 0xae41e383db142e 0x78c11486b7011e 0x1bca395c097016e 0x1c94391884d10d6) (w 0x24395857f0de7 0x13cc203817d0096 0x306c25b812b0112 0x220c6058489159a)) (q (w 0x1f406344f38116 0x2417c830b061e 0xe742bf80350b32 0x101c0be80a30de6) (w 0x306c25b812b082e 0x1c944268489159a 0x22427988830e1a 0x208a187c5a90116))) (q (q (w 0x198459582ad1862 0x2743c782890796 0x2b3400488830082 0x302c0958c1b0912) (w 0xe7419b836e882f 0x2e22279c2e5027a 0x134c13b8b9d055e 0x15ec48e85b90316)) (q (w 0x1e4a13bcbb10e16 0x196c13b82af8fde 0x281c05886030c1a 0xf2c20384f307f2) (w 0x1e3c392884d005a 0x2fc04482530ef2 0x10404e88830f12 0x105c605812b1836))))))) (q (q (q (q (q (q (w 0x12241878acd0012 0x222c50b409d8116 0x2dc0ab82e30416 0x78c19982b90786) (w 0x19ec12186b7011e 0x1224566812b0452 0x25c05b8007096e 0x1a4a13bcc0b1836)) (q (w 0xcce25b84730afe 0xab403480670d65 0x9c50281150226 0x15ec48e826b058a) (w 0x1bdc46d83330f26 0x1c94391870b0e32 0x1de43c78b411762 0x220c2448acd0256))) (q (q (w 0x302c60d8097016e 0x22c187809d04ee 0x302c32a85a90112 0x2d9a033c08b061e) (w 0x2b32034c783095a 0xb8a04ec4890092 0x2cec5428a4b07b6 0x12b46034113816e)) (q (w 0x44c3c7878b0f26 0x8a4121808f0762 0x1224566812b0c9e 0x2404b80b70f12) (w 0x5f2089cc0b1836 0x2b34203817d80a2 0x2740898c430912 0x16a4044808b00ce)))) (q (q (q (w 0x12240be8acc813b 0x1c3420385a91886 0x276033808b013a 0x2b3402485a90225) (w 0x22404580670912 0x9458881568227 0x9ac25682c50f16 0x8442bd891d0ac2)) (q (w 0x2dc0478221055e 0x14409e417d812e 0x1bdc0be83b107ea 0x2d043c78725109a) (w 0x1e240248009096e 0x306c2448acd1816 0x44c621808900ce 0x23a089c08b013a))) (q (q (w 0x25c08983c5045a 0x19c0248009016e 0x302c2448acd1836 0x302c32a808b013a) (w 0x3022033c08b013a 0x19c3c8408b877e 0x44e1248268813b 0x141c4da829d1229)) (q (w 0x3b408c417d866a 0x1c0788ab88443 0x90e014831c845b 0x9de170835313d9) (w 0xabe19b80350885 0x140c187c1b90ec5 0xc740cb80288667 0x241c25340298aaa))))) (q (q (q (q (w 0x13ce45782aa882f 0x180232dc34f067d 0x92c050467b9322 0x1402050c0c7019a) (w 0x1cf43b346b386b2 0x1a7c07084348de7 0x1b4c3a5469f926e 0x1f7c5934135826a)) (q (w 0x1d4c09687488da7 0x190e0b18642825b 0x1c361ab835b1201 0x57e137815f04b5) (w 0x1ed2395c5f50f19 0xc94498473d93fe 0x1e061d38bce8eff 0x1d9a3e5c8710f19))) (q (q (w 0x1e1a438c6f30dde 0x147c4e548879816 0x223e2fe878c9113 0x1672437c86f0f25) (w 0x10c0e1459d82a2 0x1cf43dd48a38082 0x1cae39587928e7b 0x253a457c1b70011)) (q (w 0xc8c33648b98956 0x1d4c49c878a9177 0x2396273854c9187 0x154c4af835312e9) (w 0x29c42849018732 0x1d143b248518bde 0x58c42c83f88e8b 0xd9a42cc5ef0152)))) (q (q (q (w 0x1e3a497c2eb165a 0x35c33249358b42 0x24de42783fa8ccb 0x90a49cc2eb07f5) (w 0x4418e424385f6 0x24ac3b742fb802e 0x1a2c31481269257 0x5fa4acc5ef1422)) (q (w 0x1edc02c4991802a 0x85c495417f82fe 0x10d23dbc76f0efa 0x1732495c62110d6) (w 0x64c0fb49979416 0x276e1cf8c0c8327 0x125a4f4cbd10951 0x23c24f9c3730896))) (q (q (w 0x20408c48f1888e 0x27fe06981248233 0x2ea503c0ed16f9 0x19b205dc003000e) (w 0x2a9a03bc3d100ee 0x1c4017800d0306 0x49c09281eb03d2 0x19b611d862910ae)) (q (w 0x2772510c52b151d 0x5ce0b984e304fa 0x1c7e2fd84070e3d 0x255a3f0c7e10251) (w 0xd3c19d49dd834a 0xc4418589128677 0xb540fe81e89497 0x6cc35f836685ab)))))) (q (q (q (q (q (w 0xfea35fc35f023e 0x13c419286bf0e2a 0x1e1235fc2eb085e 0x1bc45d471594ba) (w 0x3044453801f003a 0x1c2c06180c109fa 0x1a3c30d88d510d6 0x2d1434c86950d22)) (q (w 0x29c2f783bb14ba 0x20c155401d8266 0x16ac576401f8452 0x30e099874880df) (w 0x1cca27ec86b0871 0x80c3c688a78706 0x1e2c0dc86370436 0x1de41b38365064a))) (q (q (w 0x22ee4028883059e 0x232452ac8b71505 0x21341fd811f0366 0x22ec341868510d6) (w 0x16a43c783bb085e 0xb3c3bc88051106 0x47e402806f06be 0x208c27c82550abd)) (q (w 0x1a443a988d51152 0x2e1c09981210d2a 0x2dc61b87910e92 0x2411482690b4a) (w 0x6040cf81b700aa 0x1e3c1dd811f0f06 0x2014441816b0b52 0x4863c582cf0ef2)))) (q (q (q (w 0x24114801f04d1 0x220c0b5805500a6 0x22ee1678779100a 0x1e3448084e917b5) (w 0x1e4403381210f0e 0x12b417485a50146 0x16ac114878904d2 0x1540f887330012)) (q (w 0x1e3c2f7878b00a2 0x10bc402816b0b52 0x47c3c188bb036e 0x48644182cf0ef2) (w 0x22a425f85b10abd 0x1a44207801d0fea 0x1e441fd87490d2a 0x12b42d280a3016e))) (q (q (w 0x16ac114878904d2 0x14402a87330012 0x20142d4878f0776 0x6e43c581b7033e) (w 0x48416787791106 0x47c3c188bb0372 0x1de4402888302d6 0x154004411f859e)) (q (w 0x9a42d8c2290243 0x29d625687889203 0x1b9a53cc0551105 0x1e1c220846708d2) (w 0x2403380ef010e 0x54c2f7826714f2 0x220c1678779036e 0x240440285a50f22))))) (q (q (q (q (w 0x5ac08f87850b56 0xb3c3bc81b7100a 0xa7c1ee42679106 0x21c44c46e78452) (w 0x9a454c890181de 0x16a40db82670dce 0x1de4402888302d6 0x47e08f8785059e)) (q (w 0x258c39986c91859 0x7dc3c884ad0406 0x1bc2d585a50f12 0x86c45d878d0f06) (w 0x16a43c7878b023e 0x47e402888302d6 0x1ba42a0850915e5 0x1ccc1c1836510d2))) (q (q (w 0x80c3c6878300de 0x18dc10d88bb03f2 0x1de42f7811f0372 0x1be4028883059e) (w 0x295c07482a102ad 0xa8a08fc2cf0ef2 0x99e167877911a2 0x1e12150c5ab0f11)) (q (w 0xab406880f10d3a 0x1e4c15182ab0f22 0x47c13385a50ea6 0x10e208fc2cf0ef2) (w 0xc941dd85651372 0x1e14283878b095a 0x1e2406880f1007a 0x47c10885ab096e)))) (q (q (q (w 0xb3c3bc81b70f1e 0xf6402806f1106 0x12b41dd83471309 0xd1e40285ab0f12) (w 0x1e2c1a38c1f0f09 0x1e4c3a981e1101e 0xf428d8b7d056e 0x289410880070006)) (q (w 0x220c0db878f023e 0xb3c3bc806f100a 0x1afa01ec8050b52 0x2a0c3c5811f8776) (w 0x5dc3c48347896e 0x201444182cf0ef2 0x1e3c217803d06be 0x47c327878a8a37))) (q (q (w 0x2404185ab0f12 0x1de42d4878f0026 0xf44028883059e 0x9a42d4851a823f) (w 0x1e3a08fc11f100a 0x1e2408f822b068e 0xb3c3bc842f0b56 0xf41af88051106)) (q (w 0x1e2c1aa8792823f 0x140c5708383185a 0x8040ef87330f1a 0x7dc02681f903b6) (w 0x8a4512800915ce 0x1bc13485a5043e 0x1e241678779007a 0x201444185ab096e)))))))) (q (q (q (q (q (q (q (w 0x2254363878c868f 0x7bc156878b0f22 0x4fc2d28793035e 0x3bc3ec82ab056e) (w 0x5640ba80090452 0xf4037878f068e 0xb3c3bc811f0f0a 0x201444185ab0f12)) (q (w 0x24021a3c8050b52 0xd1c54c80ef027e 0xd7c01e811f0f0a 0x201444182cf0ef2) (w 0xf402a8782807b 0x7c4441411f9106 0x2d842d78894827f 0xb3c3bc81af00de))) (q (q (w 0xd1e40288830b56 0x234c1aac2ad11e1 0xbc4000451b8cc2 0xeec60883fb0aca) (w 0x1a9438c851b0f0a 0x1b7c36b884d0dee 0x1e3428584f90db6 0x16ac3c484ad068e)) (q (w 0x67c5738235027e 0x1e2c3c782d3100a 0x1f643c9800900da 0x220c03782cf0ef2) (w 0x2a8c0418087003e 0x16a4051811f0012 0x47e40282cf0ef2 0x47c0dc801f1531)))) (q (q (q (w 0x201444182cf0ef2 0xf43c1888300a6 0xf461d8882803f 0x1e1434e8752823f) (w 0x34407780e5055a 0xa8c0ba80090f26 0x16c413482670556 0x1e4401e878300de)) (q (w 0x47c2d4878f0b4a 0xb3c3bc8883003e 0x7d4134403d900a 0x7c01e81af144a) (w 0x220c167877900de 0x2445b8401f900a 0x186c34780c107ee 0x13442df87130e16))) (q (q (w 0x55c0cd8bdb0f1a 0x4cc3c280ef113e 0x17bc0288733003a 0x103c053890504d6) (w 0x9843a485a50f22 0x12b400f81f1033e 0x1de444181b90f16 0x1e3c2d58789059e)) (q (w 0x155200ec8050b52 0x1a541b887f511d2 0x22741fc885d0f1a 0x7401ec783027a) (w 0x6e40f8878b095a 0x9ac44182cf0ef2 0x29c2d4878f0f12 0x1d242d28791081e))))) (q (q (q (q (w 0x7c40285ab04c2 0x740338786803b 0x1e442d585ef000a 0x98440285a5050e) (w 0xb3c3bc8883003e 0x2402a803c803b 0x7c43c584ad003a 0x29c20782870372)) (q (w 0x16a43c487910f1e 0xb3c3bc85ab0b4a 0x1d2413588051106 0x201412f801f04c2) (w 0x97c155401d803e 0x6dc00f8805006a 0x220c1678779003a 0x7600f880504c6))) (q (q (w 0x287200fc2070f19 0x1e2201eca1110b6 0xc943c5406f8b4e 0x3061dd89208123) (w 0x30ca08fc9370251 0x26c209fc51f1112 0x18720cdc3a90746 0x35460241f5842e)) (q (w 0xeec21c425f81c2 0x17bc1c1899284c3 0x99e13f876684c7 0x1b3213fc2050ec5) (w 0x168c4af4287895a 0x1534267892e868f 0x25a454087828a37 0x1e241fe8423083a)))) (q (q (q (w 0x27bc3c28a0b09be 0x240c39589350ab2 0x14022a0c83910de 0x137c25b8541063e) (w 0x24d42ac8a0b0a42 0x20e4395886f1206 0x2ef409587d689bf 0x1a64314898d0ea6)) (q (w 0x24d42f780a714ba 0xe7c213874907fa 0x20e4395886f1206 0xc7c1a9851a8a83) (w 0x15643c484ad14c2 0x1e1426f878b126a 0x21bc481839f0a82 0x168c3c188390e56))) (q (q (w 0x15043c28a3110de 0x21bc49a85591206 0xfa44cb44df9072 0x28621f4c153032a) (w 0x146e283806503e2 0x4ac5214541866a 0x18a42d8c5a50ece 0x146c18f84330d4e)) (q (w 0x15043c283bb088e 0x12dc5ed893b07d2 0x24d42ac88eb0b46 0x137c413839910de) (w 0x2cf228dc8390e56 0x16c441345419486 0xc7c21986a70c52 0x111c2d1839912be)))))) (q (q (q (q (q (w 0x241c3c289350776 0x23ac437851b09ca 0x146e26f872b1072 0x2cf219ec3510679) (w 0xacc353861711b2 0x1e4c3a980d7056a 0x1e1443789350776 0x1a6442b81ec8b63)) (q (w 0x17bc0b180b307f6 0x1e0c2d1878905d6 0x21bc49a83bb0a36 0x1d8c0cf85a50ece) (w 0x16c43bc8a830a0e 0x168c25b8447067a 0x137c250851b0ab2 0x20e443789350f0a))) (q (q (w 0x6f42d8877883db 0x1e140598b39063e 0x7b459e886f126a 0x1e2417584b7088e) (w 0x24d42ac84a10b46 0x1e0c43784df1072 0xa1c3c541bd8a36 0x139448387850776)) (q (w 0x146c3c1893b099e 0x12842d18789088e 0x1cac26f8839126a 0xfa412141ed90de) (w 0x20ec2728a8905f6 0xa1e2d18587028e 0x2a2417d806500b1 0x6f448388b709ca)))) (q (q (q (w 0x168c25b81ed050e 0x24d42ac84a90942 0x137c41c886f0e56 0x2cc1fd41bd8a36) (w 0xeec3b38685109a 0x1e142d282eb1422 0x24d42d189070f12 0xdc428d878310de)) (q (w 0x7b63958839074a 0xfec143c0b31679 0xbac5088685109a 0x146c3c1886f0f12) (w 0x6f443785a306e2 0x3444718362867b 0x10fc22083e9863e 0xcf41d883bb0f0a))) (q (q (w 0x17bc0f684a50256 0x137c41c886f126a 0x6f41b8851b0f06 0xd844398960837b) (w 0x10fc220831f01a2 0xcf62d1878883db 0x137e2f78875024d 0x146e03282810295)) (q (w 0x1e1a2d8c1db02ad 0x6243b3461d911e 0x6263c4878b0f1e 0x233c2f346378ec6) (w 0x179a330c1bd1646 0x22f451084b70ace 0x1a3e0de8a19041a 0xaec051891b0ef1))))) (q (q (q (q (w 0x93404c85e70196 0x12dc0ab80090ace 0x1540f8814b117a 0x11f4223868f15f6) (w 0x272c3c288270256 0xc7c2a684e90636 0x1b8c2cc89110072 0x23ac42288e708ce)) (q (w 0x6f43e588770732 0xec41dd8b088133 0x13a62d487668637 0x12fc256878f149a) (w 0x1fd442683f50b6a 0x1a9c35186a10c52 0x1e443c48753056a 0x4ac23e84470f16))) (q (q (w 0xbd41728785104e 0x211423c846712fa 0x21dc1cc81bd11d6 0x18a438b42b58f96) (w 0x16d426145678f0a 0x1a3405a816707f2 0x1b3c21b832b0646 0x1d9c2b386990d4e)) (q (w 0x1d4c3c780d70b52 0xbf43c587910f12 0x111c15a87850776 0xb94413812b08fa) (w 0x11e4233897d05ea 0xe640de88eb108a 0x275205ac7cb10ee 0x1de415ac2a7151a)))) (q (q (q (w 0x147c2f1847d016a 0x6f447584670132 0x70a05ac7cb10ee 0x2d4261c03703e2) (w 0x147c4be830d17b6 0x11e442280990a56 0x1f2c1cc88eb08ce 0x130a04cc1bd10ee)) (q (w 0x9340ab40b583aa 0x130e425861c83ab 0xe3c26184751359 0xd7c0de861d0726) (w 0x6f42ca88108acf 0x70402981c48b6b 0x1a362738660838b 0x34421a468f8a9e))) (q (q (w 0x84431082a510d6 0x2b3432b84dd024e 0x13763c283bb0bde 0x1a76140828302ad) (w 0x1e3c2e6826b09ba 0x178c2a285a50b42 0x111c2da81c50d1e 0x2d41cc85890b2a)) (q (w 0x137604c8567037a 0x75e29581d70bd9 0x24d452e8abf0e99 0x188431188db109a) (w 0xa0c5668657024e 0x14242a285a50b9a 0x714507868f02ae 0x168c26e878903ae))))))) (q (q (q (q (q (q (w 0xe643c285890b2a 0x2640de85ef0ace 0x257a0ebc0b5033e 0xdc29484e50682) (w 0x137649985530aaa 0x20440ab82830295 0x12a404c85cd1616 0x6f430e84a108fa)) (q (w 0x16d61dd88148acf 0x1a8e44781bd0b9e 0x1c3c1fd800d0da9 0xcac3fa8697098a) (w 0x157c36e86f90df6 0x1eac3e287bf095a 0x1be429c8ba8801b 0x1e24256855f03ba))) (q (q (w 0x15e4351800d0f16 0x1b42d0878f0ace 0x257c561800905fa 0x25f41a082e512b6) (w 0x111c0cf85af006e 0x137430e84a108f2 0x6f404c80b503ae 0x1a7a006c0990b46)) (q (w 0x20543bc87670166 0x6e422381bd0b9e 0x1c5a0ebc12b111e 0x58c0f386450c2a) (w 0x1e243a988150ece 0x11f444785cf0bde 0x2acc09581bd0c3a 0x1e3c35181d70ec6)))) (q (q (q (w 0x12a42d185a50b42 0x340cf80990942 0x20dc14841d78c3a 0x208c10b80e112c2) (w 0xab409581bd0b9e 0xb1c0dc87ce83bb 0x13ac37581530a7e 0x1c5c2e68625099e)) (q (w 0x168c095814b0d3a 0x1d9c0ee87530f1a 0x20442d0878f0b4a 0x14243c2819f037a) (w 0x11d442085e90bca 0xdc41c984c30b2a 0x2641af861d03ae 0x1de20ebc1bd001a))) (q (q (w 0x173427386610cca 0x21344cd87490d3a 0xc7c1dd84330d42 0x16843b385010f1e) (w 0x1d4c3c385a5118a 0x111c4e08845055a 0x67c40888bf0bce 0x259a0eec1bd0a3e)) (q (w 0xb1e2c482e312f2 0x23dc3c281dd0b2a 0xb1a0eec1bd0a3e 0x77404c42c791ee) (w 0x120a006c00d03ae 0x17340ca824d0b62 0x75e0de86690a96 0x1d4c10b80d7052d))))) (q (q (q (q (w 0x64c3b181a50ece 0x16843c783bb095a 0x1e2c3c487850b4a 0x1d9a06bc1bd1382) (w 0x17920eec78f03ea 0x1a3c3bc854f01ae 0x168c00681bd0b2a 0xe44171859503ae)) (q (w 0x35e04c8395037a 0x1d2409d844f0925 0xb043c387530ece 0xa0c3b181890ef2) (w 0x9ac124815715ea 0x16842e685a50f1e 0x16bc06b852b0a8a 0x1e141b88537001a))) (q (q (w 0xe4417185a30b2a 0xe640de8099072a 0x4ee578889081af 0x16942d081890ef2) (w 0x120a0c4c26b0b5e 0x7da0fac5cd0a8a 0x1d8c57a82979322 0x7d429b85a50312)) (q (w 0x165400681d701ae 0xe541c882e30b46 0x22f206bc1bd0132 0x2640de80d7118a) (w 0x6542aa40d7801a 0x13944ca419589ce 0x154c49985550a52 0x9240ab41d797aa)))) (q (q (q (w 0x179a0fac1bd1442 0xcae0eb85470b96 0x1de456680e103b9 0x55c2d282410546) (w 0xcac2a685a10a56 0x6f4006878503ea 0x26406b819504d6 0x83428d8b0e8483)) (q (w 0x11f442288f70a56 0x65412088eb104e 0x6f404c80d703ae 0x79c0b187668483) (w 0x69408e86e110ae 0x1e2c3c482050ec6 0x177c448877902ae 0x17342d285a30b2e))) (q (q (w 0x1424295851f0a8e 0x6f42d081f90bde 0xcae510815683cf 0x113e0de85eb11ae) (w 0xe445e834106a2 0x15344af84b709ce 0x16840f388f712f2 0x6f406b81d70482)) (q (w 0x26206bc00d0132 0x16d449a42418b4a 0x354310886b086a 0x1d4c12087670e2e) (w 0x223c04c85cf0f0a 0x6f4250847d088e 0x35c30e84a90256 0x243c1b485068483)))))) (q (q (q (q (q (w 0x2642ca800d118a 0xe3c26181bd08ea 0x35c30e835f0482 0x2402a81be801b) (w 0x110c53d850702fa 0x165445b83350a4e 0xe4c26189ad1362 0x187423384a11776)) (q (w 0x23142d181bd06be 0x1c1a06bc099001a 0x159427c82390dea 0x1d3c256855f146e) (w 0x236c454884d07ee 0x1d8c09186210c46 0xa745c68acd0cae 0x3440de85cf0bde))) (q (q (w 0x1de458c863682fb 0xec40be424184d6 0xda40de88cb1446 0x55c0c082830482) (w 0x15142a485cd0492 0x14dc2d085a50b5e 0x17a41e685a30f12 0xb7c4d88509124e)) (q (w 0x165445f878b05c2 0x3406b88ed0132 0x6542e6417d837a 0x195c093418189ce) (w 0x1694120c5ef159a 0x3406b88ed0132 0x534064438f837a 0x1b84314838f0026)))) (q (q (q (w 0xf0c3b18009023a 0x151c0e283eb0326 0x1734507824f0586 0xabc0c081f502ae) (w 0x249c45f850902fa 0xb842ca89b10bd2 0x16842d185a505be 0x3406b88ed0132)) (q (w 0xa042e6417d837a 0x65455b41c591ba 0xe3e2aa81c502ae 0x21c1c7836d0051) (w 0x11041e58081000a 0x23dc29584e50b12 0x16844f6832f05c6 0x26400688ed02fa))) (q (q (w 0x7721c7c0d7037a 0x22b456681e704d6 0x79e06888d30ef2 0x10f40f382fb0011) (w 0x23dc2728555071e 0xcbc19b833505c6 0x16940be89ed0b12 0x35c47680990b42)) (q (w 0x1d420bec1bd001a 0x188c0698611171e 0x195c3bc812703ba 0x16942f78ae3159a) (w 0x9ac2f185a10f1e 0x14c00485cd0502 0x55c2398555041a 0x23dc29585dd0302))))) (q (q (q (q (w 0xe5404c84e505f6 0x34476817d10be 0xa41b680d7037a 0x6042e681570502) (w 0x139429585dd05f6 0x5f442f88f7072a 0x6f404c800d01ae 0x1f2c211861c801b)) (q (w 0xc440a584a68053 0x3421281bd08ce 0x1de416082208133 0x54c002809f0c7e) (w 0x6f43b1820d00ae 0x464220409f83f2 0xb0c00480d781ce 0x27c102805502ae))) (q (q (w 0x119c21280990f16 0x244c28482df1116 0xcc19b831f0616 0xc4418b854d0a56) (w 0xce0068029037a 0x13dc37086290481 0x1e3c2d18789095a 0x244c3c5831f0a12)) (q (w 0x21dc2d284290616 0xa4188854d0066 0x21dc2d0800d062e 0x6540fa40338066) (w 0xcc532409990ee 0xb7c1858029059a 0x902019c00d037a 0x108401982e3083a)))) (q (w 0x1d8a04fc00d065e 0x169404f41198c16 0x5f65668124813f 0x236c27b84ad1269) (w 0x1e2c3c4809f0c42 0x142419a831f0b46 0xcc19782e30de2 0x4fc1bd001a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,118761148514433),(14,63),(15,97318524297328),(20,131955959603329),(21,4381495706021261461097490666356870),(25,113812943536257),(29,1053937981860438171),(30,4243215057748501332047),(34,797222905616375946),(51,74961887142613322904313953),(52,109415387251655096578826282),(55,1990758),(59,28110587807869520008265734),(61,534854176828936409132123234440),(68,74962256289190918019350625),(69,4243124977508542398470),(72,128648968003659),(73,5679292589441038684265956960772106),(74,136355885326525),(76,8892339564206429249665),(78,9150620989088540393569),(79,9187464950838828597377),(80,534854175943384603354314457224),(90,15704924331),(93,10201784459),(96,4722884447410435112986),(97,10200817681),(107,8117553784115227156620),(113,27202970889757340920266758),(121,102265051635847),(123,1058470171944280203),(124,123709286916303),(137,6973693518111768363158),(140,792727003308638254),(142,109416715953224384858914863),(143,369333656512315414),(144,113811198722186),(150,10470228001),(152,76473708761179823164465352),(154,123155504037921),(155,71032730817082911062605962),(156,132506252378321),(157,8929070911222122463402),(158,15436726343),(159,9335137998014946705584),(167,222104838832168),(173,38690238179429178918953002),(174,31131758528153741401669642),(175,93696215596104448922165270),(176,213858702778378),(185,72846303851798961763590289),(189,12215263399),(190,1288152648394457114),(191,569514684466392652439331405958),(192,9187577559522083471529),(196,616564870210915885059058565167),(201,8597218666330316988586),(205,76473745654671269923790993),(212,13355924648406880313355),(213,17531121683048928624328710),(217,12766200861180406939674),(222,2064513),(226,75264192569185943292158081),(232,61147003124512628533347499552801423432),(234,1139540460513362088),(235,76473745654661373580927152),(241,8892389092256384262289),(246,544759813722184064266538508320),(249,76473708761179823500034248),(263,1080963428250878096),(265,9187564039926302974112),(269,1085468127255675049),(270,34456525915544702910005266),(278,1089991519904424075),(287,63140926257734053179022696360545189960),(288,10552546516544154370177),(289,38552277366824368913276026352047358086),(291,139102986346675),(294,139104060121269),(296,1139543212648267957),(298,37783396502006285545832488),(303,103912171069467),(304,1558308699096301594),(305,38992027002555304658550801),(307,136901614051382),(314,299606879753503323454850826265),(315,1090001416717295821),(319,132503030800430),(323,2039831),(327,7505387856700126030729720984199195),(328,1414163272303001642),(329,1414199006430904349),(330,1414163272302936090),(331,8486322025807343861928),(336,1499238),(343,120960977592459),(346,981888085410529436),(347,6936818045462168944774),(354,55616380669045303061651592),(355,9187564045975697391823),(357,12483739711),(358,1085484072322023622),(362,1360149213027319825),(365,220457719136328),(377,103375185313602399072010312),(381,1044953874766045319),(391,129205167022126),(393,1117024664621293736),(394,65289705903524282327285908),(397,1099002565838463059),(405,9335137983169123745960),(409,1062978719843835950),(413,119860794843274),(414,2039910),(419,1121510670317732040),(426,14020520895449146466411),(454,29017319088589939268976656),(464,123709286916241),(471,8855450582408893153424),(476,1058448728716075162),(484,121510666330258),(491,1094495119531794579),(492,76473450479738993235148974),(494,73148646149313139567640714),(500,7490076195854087602208),(523,1013430326641885344),(528,136903761952921),(533,467997858884264306003884032134),(551,8892393614000302391425),(577,1139540462124204220),(599,114852675792881974466011165),(601,73450951463264434129682638),(606,138548934877277),(609,1080980472828272718),(612,1049465718582927530),(618,36573880323514957748928556),(619,986391133134340230),(620,222657211752454),(623,4759620302422661136406),(628,1990710),(631,1080981022584717456),(633,73146985798218124566413458),(634,63145347830456800377835441619514777626),(638,1878051077896093722),(639,130305953980587),(652,33853944816841031007174696),(657,9150670557278186627245),(662,1121528812594897041),(666,9298240006267967209642),(672,19195174944),(673,111225898316026437949849648),(689,1544798451580682290),(703,626472622208528154501192302766),(707,123709890822301),(708,132505379938511),(709,7627107077052457967525339046019156),(710,921139219441970303187357696050),(712,1139544312227045589),(716,614091105900292572028834799814),(717,42041866003515193329132112970132127888),(718,9298244509318174343337),(719,614088989948012804407853056152),(728,103915929870504),(729,111830102944381927290249266),(752,1094477526070542490),(760,28992077886),(764,13651108587333000847410),(767,213856219643910),(768,13651153631026661179442),(769,216055242899462),(770,218254266155014),(771,1121520016233693344),(772,213310893555784),(774,224851335921670),(775,1842038771873669164),(776,3449143),(777,1400676665629884454),(778,3514655),(779,3547451),(780,27717009470),(781,3547417),(782,16107962497),(783,3383583),(787,4427475311459307946008),(788,3547423),(790,216057524879400),(791,218256548134952),(792,220455571390504),(793,216059672625224),(794,3187043),(797,3350823),(799,3984978645767281836079),(801,4722830387719816208426),(803,316946806048744553038219698214),(805,13429788193594314203180),(806,1135030259722166361),(807,71031291808897980798419078),(808,3088695),(809,11437499272096421175334),(810,120407060603014),(811,12215058455),(812,3547447),(813,1053957225595887754),(815,4722884429816101527578),(816,9187577556771357917313),(817,32644945066126123295170586),(819,14020088512500852293692),(821,3187015),(822,130868507644299664718946336),(823,3219829),(824,218258695880776),(825,3285347),(826,222656742391880),(827,224306009833544),(828,3318109),(829,916142128071627735384957280306),(832,828762948696850587),(835,22482518078),(836,3514703),(838,75264635367615904592912513),(841,7505387898413048040905252072546458),(843,3514711),(849,1080985415261773907),(850,3514715),(853,4612122917624927993888),(855,222659225526348),(857,1058470171273437386),(858,102816485294234),(859,6936818045460759527558),(860,986403780672577675),(862,12322906983029065515087),(866,65288746528713412862705809),(869,9335169527061367455956),(873,38689574245281106233901082),(876,1080977169931051089),(881,132506990485703),(886,576504187979350078),(887,4722645736836559159318),(888,139104060383445),(889,136351656902713),(891,3449203),(896,1053958323832209555),(898,62476312257366017395436919340032163912),(900,1035948324778795213),(902,9150670554528803823816),(903,891425031574052344718489616454),(904,3449191),(906,1540350927046377494),(907,1288079524898275357),(909,25569525822),(910,576493741612023834),(911,544988887400448062),(912,9298244509318241452204),(913,27918336062),(914,28186771518),(915,28455206974),(916,23019388990),(918,1139543761330069661),(919,183633877532751),(922,1121528812259319953),(924,2744631),(926,9298240005718076661856),(927,7140032177226189398194074076061728),(928,576517380843634735),(929,1013423726149181585),(930,569508639837186428572916899872),(931,1085481323140030609),(939,119857236893723),(943,4126130632637211089326710769436594441137119259),(944,576510784243499037),(959,109412398870107956041179215),(960,1013428676904296593),(974,1085495068646342832),(987,69520097636354958444396576),(997,16644964481),(1000,12322934001327489499206),(1001,14832836817),(1002,3449209),(1003,4243161012901960220697),(1005,13872496542763753201752),(1006,28723642430),(1007,23287824446),(1008,70372905140246),(1009,70372905189398),(1010,4722911475605067776056),(1011,1058466873409683663),(1012,70374650331191),(1013,23690477630),(1014,4722803380417380991008),(1015,1139531116342124698),(1016,1666395641519816795),(1017,4722911482202137542712),(1018,3481959),(1019,38689869460746876463071270),(1020,4464634545523806371902),(1021,119311240405195),(1022,7505387898412236316570225952514146),(1023,576510784243720224),(1024,576494839311581206),(1025,233104854622267),(1026,1491007),(1027,1360145915297792047),(1028,9335137990317962666160),(1029,1094477525801844870),(1030,14020088512500382261301),(1033,88521223381088),(1034,121504357154906),(1035,1139543212648366288),(1036,1013430877135569050),(1037,123709622419609),(1038,191870416814152),(1039,29017651170518961222123548),(1040,1139543212648317130),(1042,3121505),(1043,1085491219751624864),(1044,1139513522008596634),(1045,55314591967526261657600136),(1046,3514721),(1047,3481935),(1048,1085491219751575712),(1049,2744623),(1050,1058449279075868826),(1054,102814874558598),(1055,1013431426891784399),(1056,1139534415280070816),(1057,1139534414675706009),(1058,139103322218696),(1059,1139531116141191322),(1060,3481903),(1061,123709286916174),(1062,3449175),(1063,2810143),(1064,4759656326269327589401),(1065,14020088509750865256508),(1066,38689795628726339617931296),(1067,3547439),(1068,319419663222425426811811127321),(1069,2810191),(1070,927789907119226902),(1071,139103053766856),(1072,1117015865104736310),(1073,170428060852262),(1074,3416445),(1075,1062978718233223343),(1076,3383631),(1077,3416411),(1078,3394610782213591580694),(1080,74960116115567355374223382),(1083,16644833409),(1084,68009899709672679297040544),(1085,396355254276587545),(1086,4722803382616404246560),(1087,16241090643),(1088,16242131027),(1090,8634085096041432768608),(1091,15033663521),(1092,1139543212648112304),(1093,132505715417264),(1094,8892371093803075444872),(1095,16107184225),(1096,8929070911221921120426),(1097,623996742093032377855052742828),(1098,623996742093032377854448730280),(1099,136351858475181),(1100,8634062630277010899082),(1101,833263249520951440),(1103,102816753819802),(1104,8633918497494601515146),(1105,8633859946850014077069),(1106,1918659564040838266886),(1107,79172421165135),(1108,3416435),(1109,11142315339769518088230),(1111,842269349062525062),(1112,76171514199766512648708300),(1113,129207784136843),(1114,129207783759915),(1115,15772434571),(1116,8670879544034477555811),(1118,1139543212648317098),(1119,1139544862318485724),(1120,129207314767950),(1121,70727916245988002899673120),(1122,2040035),(1123,16242204855),(1124,1859767),(1125,1139531116342493384),(1126,233653133770831),(1128,139100906021032),(1129,990912328639144083),(1130,3481963),(1131,139104060407989),(1133,3416427),(1134,134705208270977),(1135,1094495670428672202),(1136,1103514961828012178),(1138,1121528814205796521),(1139,1085497268072218825),(1141,1085491220020134095),(1142,9335137992516986142927),(1143,1058466323049865370),(1145,1139540462862172328),(1146,1085481872895901865),(1147,1121528814205788361),(1148,1013431426891849928),(1149,85770296074299),(1150,121510599164104),(1151,1058469622188753101),(1152,70730241049204429214081162),(1153,136904298930380),(1155,123709890977992),(1156,128658296430691),(1157,1914089222441615402),(1158,9335151511563212128465),(1159,9335151511563212128460),(1160,1085491219147604166),(1161,1058466322915647686),(1162,1139544861244612796),(1163,986407629500252314),(1164,1288063580436119577),(1166,4612231017210124419128),(1167,4722803382616941117472),(1168,4722780864068645797914),(1169,38689574245281106435366974),(1170,27506161805062804009533446),(1171,139104597278893),(1172,8634067138824709456076),(1173,1292583676697788442),(1174,1135037413930541228),(1176,13356005721448725102666),(1178,2039922),(1179,157785422086166),(1180,1540287702913114134),(1182,134702725243050),(1183,1288061931168702486),(1184,1139539913509298381),(1185,9335137998015349203089),(1186,396355253806825498),(1187,12987052816778052313120),(1188,108211921663782136115421254),(1189,576509135513174038),(1190,38690238350584107506073629),(1191,8670987639222433071242),(1192,4722929496601989447742),(1193,2914918868505602555930),(1194,9298240006267967471818),(1195,576493191252230170),(1196,4759723885764450451478),(1197,114363102478471),(1198,1085491219147604103),(1199,1035942277397692616),(1200,157233854021658),(1201,13208413754460270772294),(1202,1139547611231781084),(1205,1558296054712582203),(1206,3357681263619953197062),(1207,170428060852274),(1208,8707921672962785788108),(1209,123709354016928),(1210,128657491853515),(1211,12322934004627232383050),(1213,2951834874651158511642),(1214,8634058125577939419334),(1215,9298244509318241714380),(1216,1842129481918316554),(1217,3099408830539973672970),(1219,1013430326641533073),(1220,123708816728209),(1221,128654538801323),(1222,1288079525368012825),(1223,626470506182420868841535291536),(1228,9298240006267967611082),(1230,846779546095444138),(1231,3357685767219580559378),(1232,544980639049523217),(1233,76473450479738995181469900),(1234,200666509836360),(1235,63140926257732844179407098236942032968),(1236,34760602292582301121052751),(1237,1139531114798727325),(1238,76473745650166570851860680),(1239,120960976511003),(1240,9335174027361318961352),(1241,120960976576587),(1242,76171182131347190535807180),(1243,1612345848116297807),(1245,128457260727661745998151750),(1246,1062978719844114637),(1247,4169401060405654708286),(1248,139103053611165),(1249,1085466478122434705),(1250,9335169527061367455961),(1251,113652604392412726822567977),(1252,114852565094406983399596124),(1253,132506990485680),(1254,183623744045063),(1255,8929066404872709161106),(1256,76473450488742895968469198),(1257,1504253408134668358),(1259,1085496717980950733),(1260,1630361895557636173),(1261,9335174030110903509197),(1262,4722848400468722704410),(1263,76473192009122789901680778),(1264,1139544311085883549),(1265,986391685037965469),(1266,1139543212648243401),(1267,15975686546254390026262),(1268,8892344074954157195424),(1269,1058449279075721355),(1270,1089992070801293514),(1271,1090000317541212365),(1272,1085491220020101280),(1273,106390194929469433955590176),(1274,27506161805062804009574418),(1275,1540287703315791951),(1276,13577366650333038387277),(1277,9298244509318174605513),(1278,120960977158219),(1279,1288063582248108061),(1280,73148646153823889913397452),(1281,626470808782878213465190285513),(1282,121510733349021),(1283,8080516178031825715357),(1284,132505379938449),(1286,1139539913106481325),(1287,1139547609687875765),(1288,183625354707023),(1289,4722888963654916128830),(1290,1139540462862180509),(1291,65288746528717261354746001),(1293,9335137998015416770772),(1294,12618090917005437370447),(1295,38689869442725882091921470),(1296,1139543210836074669),(1297,986403230916870298),(1298,842273747646120104),(1299,76473745663681218024734920),(1300,76473745663681217957617864),(1301,76171255940846431783051471),(1302,1035947225267167434),(1303,1058466323519676623),(1304,1089994819580321997),(1305,113809252556934),(1306,13892731025),(1307,921139219441970303187357958226),(1308,9150598484838728335512),(1309,1089992070801252557),(1310,986399382491603098),(1311,129207784521867),(1312,129207784562827),(1313,19193585696),(1314,121510599155912),(1315,1139540462661107912),(1316,1139543212648243404),(1317,1058466323519627465),(1319,1117020815726682324),(1320,1094477525197996179),(1321,8117553796212002873523),(1322,8670987648019868377263),(1324,9335169527061703000269),(1325,626472622208523650349258932396),(1326,1540294300586934294),(1327,1540294300586934342),(1328,9187568543526937108682),(1329,1139534415481405600),(1330,9335137988668561154249),(1331,1139547610023592096),(1332,1139544312226742453),(1333,9335151512112900833489),(1334,76473745654662473696542925),(1335,70730278001255868154872008),(1336,38690238436166247341850686),(1337,1121520016837714127),(1338,126451555590243),(1339,119861331779730),(1341,120960977551507),(1342,120411087610010),(1343,74962403921718345498804402),(1344,4243215057748501323850),(1345,71032730812578761746538634),(1347,1013430876330262673),(1349,1040428282691272873),(1352,1288079525368037405),(1353,76473081472792229632860314),(1354,136905037275306),(1355,1139531116342476954),(1356,10134634634),(1357,8265082710607321956496),(1358,65289410746611903719719060),(1359,1135011021960085660),(1360,1135011021960126620),(1362,114852675792886373519163437),(1364,8929066404873044705419),(1366,1058470171944542378),(1367,129204025663563),(1368,1878064824006098994),(1369,131951059410991),(1373,133055739748498),(1374,1013428677307007133),(1377,128108541304966),(1378,126458401448070),(1379,1121528814205796553),(1380,129207784546474),(1381,188022394601527),(1382,15033565217),(1383,106390195055573522660458525),(1384,1085496717980573866),(1385,8265078190510791786529),(1386,13577366650333306880080),(1387,1504264404458922058),(1388,183625354698826),(1389,113257281757265),(1390,940872213253382008009491488797),(1391,9335169527061300076717),(1392,9335169527061367193780),(1393,986399381686542483),(1394,213862662881379),(1396,1892466),(1397,1892406),(1398,15435685959),(1399,8670951612624236003466),(1400,102816753819818),(1402,101716571013289),(1403,842274846889312426),(1404,76473487157030168680571050),(1405,9335169526511208620205),(1407,3800389610588757950511),(1408,927841585709244470),(1409,9335151511563211866284),(1410,1058470170803527855),(1411,1135028616763613340),(1412,1099002567986659442),(1413,1139542662825058485),(1414,1085466478122492072),(1415,132503232192687),(1416,1085496717980590253),(1417,1058466873409249419),(1418,1008923428546789520),(1419,12987016787981905813536),(1421,13577348635934797389872),(1422,65289410570967669760229521),(1423,9298244509318174744777),(1424,1121528814205984944),(1425,1139547610761617589),(1426,1085491220020134100),(1429,990912328639144093),(1431,1139544860908757149),(1432,1117024664621359272),(1433,13355929156955920621615),(1434,27506161791550352840015878),(1435,139104060145757),(1439,9298212923638247186507),(1440,12281716825),(1441,1085491218744606873),(1443,9298280541963685331113),(1445,1013430323420307610),(1446,65288783476248604570755208),(1447,75263159357832243644145800),(1448,614088687900872197106937569428),(1449,1080994218401956011),(1450,8892375602350840471697),(1452,224308023345251),(1454,2103172047373022330904),(1456,1499256),(1457,8265069165717538734161),(1459,13355924648408021327914),(1460,1499250),(1461,1058449279075877039),(1462,981870491076845706),(1463,1058442681200779430),(1465,1062978719844016335),(1466,8486515703133456908449),(1467,13872496542763753201720),(1468,990912328102273181),(1469,1058466323049701515),(1472,10403070086),(1473,120410617364555),(1474,111225787599529898527817745),(1475,12618117945200270843926),(1476,4612231017210392854588),(1477,2596457950851484390713205973286944),(1478,8080516174183870578843),(1479,11437499272096421175318),(1480,1139513522210095258),(1481,846779546028318867),(1482,91282533493058972573630511),(1483,1013431426757140633),(1484,9335110967618539217053),(1485,8744598960837414461610),(1486,1837537373954220104),(1488,846779546430816403),(1489,10847144907794660253719),(1492,1914089222441812010),(1493,1058466873409659027),(1494,1058466322915647623),(1495,9187491980133442781341),(1496,27717009467),(1497,1085496717511073962),(1498,1013428677307007121),(1499,1013428674152865937),(1500,123705595469969),(1501,1035951624051876045),(1502,1121520016233332893),(1503,1013429227197423769),(1504,1013430876128936089),(1505,6715321992094548140166),(1507,76473708765680674817704089),(1508,70371898556438),(1509,1121528813467697312),(1510,123709823328401),(1512,1085489020795486384),(1513,9335174032310597722319),(1514,1139543212648169648),(1515,1085491220019675281),(1516,1085491220019650705),(1517,1085495068646301872),(1518,1139534415280013472),(1519,1085497268072161425),(1520,1085494517279621265),(1521,4722848421910810181674),(1522,38689869460746876731506730),(1523,1085495617529675945),(1524,1121520017038999712),(1525,9187564039927443488925),(1526,65288746582760457151651976),(1527,103916399558813),(1528,623994626214584604382704558251),(1530,1085494517682217105),(1532,134702188298408),(1533,55617266144289887205113992),(1534,1139514621117661341),(1536,9298244509318241558704),(1539,38690238458685344386269246),(1543,104584701487576381735501857),(1544,1558304301049856011),(1545,98967926169768),(1546,128105185681579),(1548,1058466322579603590),(1549,10201341985),(1552,1288079525368012817),(1553,123705326968925),(1555,73148314112430563477061792),(1556,1013430323420274833),(1557,1085491220019675289),(1558,1504264404861575185),(1559,842273747645841542),(1562,9334998367180413165595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c40d81030295 0x17a404f88770732 0xf6c54b885f07ca 0xcc006832f05c6) (w 0x21443a4409f837a 0x1f2c481861c832b 0x27e006832f013e 0x10740eec5a113d9)) (q (w 0x343e5861d08ce 0xf2a0f3c09f037a 0x232c53d83db1452 0x6f4019800d10be) (w 0x220fac1e7013e 0x119c4ae82af14f6 0x27c0f381f510ee 0x21ec3a4409f837a))) (q (q (w 0x14c4c7881b03cf 0x4ac00683fd0bde 0xcc0de8845094e 0x154a0fac8770732) (w 0x14a41ae8145008a 0x11642282e3085a 0x7d4022841f03cd 0x257c00683fd0bde)) (q (w 0x129c095891105ca 0xe6401981bd108a 0x276c171404590ee 0x79e1cc841d12be) (w 0x7d601983470089 0x195c120884f07ed 0xe4421083fd0b4a 0x1e143c783bb03ea)))) (q (q (q (w 0x34019804503ce 0x1142d0809f037a 0x28b41af84c2808b 0x1f2c006861d083a) (w 0x1143e585a3008a 0x1f2c0988974808b 0x1f2c20e861c8263 0x6f41988a4905c6)) (q (w 0x79e0228033001a 0x7d64b287d70f1d 0x129c3a483530256 0x18742138a731206) (w 0x27c3c283fd037a 0xcc0068045148a 0x29b41a042218bde 0x291404f81bd0072))) (q (q (w 0x79c019800d008a 0x4c402283690442 0x27c01981bd03ce 0x168c43b4131808a) (w 0x16ac27942218262 0x25d2120c1bd0bd2 0x11404f82e103ce 0x1f2c4c781bc813f)) (q (w 0x79c10088f283cf 0xd4c2a9854d09c6 0x10b41cc881b148a 0xcc00681bd0f96) (w 0x27c1108131008a 0x1e12006c1310b46 0x6f406880d5108e 0xd4c0fa87848067))))) (q (q (q (q (w 0x2144172836f065e 0x240c3a987490066 0x12841fe81bd0bde 0x129c0a481470256) (w 0xb842164045801a 0x239c523409f85ba 0xb8c0328be08263 0x7d6028876283cf)) (q (w 0x142421f831f0cc6 0x25f417281948443 0xaec3bc8c350442 0xf941ed85e9055a) (w 0x14ac0ab81e705be 0x27c524878b0262 0x6f402287cb17ea 0x51c09584a107fa))) (q (q (w 0x11600684a70292 0x1bc400682210ef1 0xf942f482ad0f16 0xe41a08a9701a2) (w 0x292402284a716ea 0x12841ed82df05c2 0x2204fc7cb037a 0x27c4698131809e)) (q (w 0xf6c01c8a490682 0x6f45ba800d05c2 0x11425384a10f96 0x10b4032888a813f) (w 0x52425087cb013e 0x21fa04fc00d094e 0x2eec1a9878512ca 0x21341fb81bd16ea)))) (q (q (q (w 0x17bc09589190c46 0xb8c0a387530066 0x1d240538423083a 0x27c1fe800d0292) (w 0xce25084a7008a 0x11622080d10441 0xec41fb85a50cad 0x1144ba409f87fa)) (q (w 0x13dc36d884d013e 0x14242108a2d063e 0xab450787790a52 0x1e2c2d0878f095a) (w 0x17a42d187890a3e 0x113c295815711ba 0x3430e8735037a 0x4c2022c03310ee))) (q (q (w 0x75c1f580390786 0x13942a382e312be 0x93c2d180450b9a 0x55c46e85e90132) (w 0x1cd4227852b0a52 0x3401988770c3a 0xe6c30e4033837a 0x622022c00d073a)) (q (w 0x81c2e687631316 0x155440b85e30bba 0x139447b852d0b46 0x340de885f08d6) (w 0x187429b8877008a 0x2d40c485cc8133 0x14dc28f85e30a8e 0x23742d182070ec6)))))) (q (q (q (q (q (w 0x2640eb820902ae 0x3439a81bd008a 0x22f204fc8770c3a 0xd4425b8341037e) (w 0x2c8c4af85a10072 0x55c2d1809f11ee 0x2640eb8209040e 0x1cd40228033037a)) (q (w 0x26643b800d0c3a 0x18fc3bc82230551 0x10ec027898b0012 0x2994166804b063e) (w 0x178c171878b0616 0x6f428485290a3e 0xf8c296815703f2 0x81c3b188770e6a))) (q (q (w 0x114019809917a2 0x153204fc61d001a 0x187404c809f0b8e 0x154a04cc04510ee) (w 0x1945ed409f80ca 0x27c28f897d061a 0x344228a651062 0xcc04c847908ce)) (q (w 0x24d2032c1bd008a 0x188443584350d46 0x1f2c22385ef1232 0x35404fc7490f0a) (w 0xa453387810256 0x1f2c17187530f0a 0x11d423c847d00ca 0x6f4019809908ce)))) (q (q (q (w 0x1e0c006c045001a 0x14244dd86948067 0x12b417589a9143a 0x24d4019861d07fa) (w 0x29ba022c8770f0a 0x201a032c85f14da 0x1d8c08e86e110ae 0x1e2c144861d040a)) (q (w 0x68c316409983f2 0x1c3c27c81850da2 0x1fd446a84bf098a 0x8d432b83f90d2a) (w 0x16bc2d2809902ae 0x1e3c256861d0a6e 0x1e2417584290f16 0xff417e88770066))) (q (q (w 0x222c56385090a56 0x1e2c02285a100ca 0x187443b800d037a 0x171c40b40458f12) (w 0x187443b81bd008a 0x23942e48660808b 0x21dc0de851f102e 0x172434640998c3a)) (q (w 0x47630e88770a9a 0xff43c289a91269 0xfe20cac03310ee 0x8442c641bf8cae) (w 0x1b440cf866f0546 0x2354454870f09f2 0xfe434a86910fea 0xff42e782350cae))))) (q (q (q (q (w 0xbac30e85370b5e 0x6f42d282fd0066 0x21dc2d0878f095a 0xfc11641e78f16) (w 0x2244102803f8386 0x28042f181e702ae 0x142400685a50b42 0x187429484210a56)) (q (w 0x70e16f8877037a 0x79e2c785dd1401 0x65403281c31115 0x2643c5811d0a12) (w 0x6f43c480450ef2 0x168c30e8877001a 0x170c2f2404590ee 0x6f43e9854900cb))) (q (q (w 0x26602288770c3a 0x1e3c01ec03d0f09 0x2c844b2819b0f12 0xcc30e8877037a) (w 0x65419e411d86e2 0x6f41d18a490f16 0x26443b811d0a12 0x11430e83fd0fa6)) (q (w 0xe8c1ed8a491252 0x187400681bd1412 0x5f208ec0450fa6 0x157c37e86290bde) (w 0xec40688579095a 0x10fc51185e50f16 0xeb41ac8a9b13ae 0x3458a8a270f1e)))) (q (q (q (w 0xf443b81bd0c3a 0x1e3c5908789096e 0x2c541d68a2706b2 0x340de8099023a) (w 0xcc30e887707fa 0x11418887d306e2 0xd8c42d8b86807b 0x1e443b387490152)) (q (w 0x14244d487890b56 0x1e2c019832506e2 0xf41cf81bd1492 0x24a43c289c507fa) (w 0x6f420e841f1492 0x1e3c1cf849b001a 0x4e401e4045807a 0x2641ed80448133))) (q (q (w 0x15dc4648a7e808b 0x1a1442681be8133 0x16a43c482eb0d7a 0x1e1401983fd0b4e) (w 0x29241ed878b1252 0x127c02289f11036 0x6f41b8849b073e 0x962022c03d001a)) (q (w 0x1a6432c87670de6 0x1e24175865707f2 0x26410885a70b52 0xf6c1f283fd0bde) (w 0xb845248033083e 0x47601e841d037a 0x904266800505ed 0x67c2718555031a))))))) (q (q (q (q (q (q (w 0x26a427d81570f12 0x17a4284852b0576 0x3440708779138a 0x1a4446a886b0872) (w 0xf9416f83fd0d2a 0x1e2c0198325008a 0x4743c783bb0972 0xf6c52489290f0a)) (q (w 0x6f400683e305c2 0x195a0bec03d083a 0x1e2420f8a5d0b56 0xff4019817d143a) (w 0x24a43c2811d0f1e 0x341f183db1492 0x476170803d037a 0x5f60e981cd0529))) (q (q (w 0x10ca0c6c4671401 0x142443589c5088e 0x28744d483bb0d22 0x1e240c68785064a) (w 0x1e0c01e83fd037a 0x29620cac78b001a 0x96c3b341bf88f2 0x195c52e86990cb2)) (q (w 0x1e142d581590de6 0xc5c185818d099a 0x654171881b0972 0x6f42f781bf1492) (w 0x1e3c08e83fd001a 0xf4481818d807a 0x65423c8a6c832b 0xf40c68045037a)))) (q (q (q (w 0x6f425d81f2831b 0x6342ac8935023a 0xcaa0cac317008a 0x1140ca878909c6) (w 0x15340de85eb11ae 0xbac42c4195808a 0x343c183fd00de 0x222a0dfc18d0ece)) (q (w 0x16a40df41c383f2 0x14a440d87490ec6 0xf40c681bd032a 0x14a408e82e30386) (w 0x24a0dfc1bd032a 0x21741b383770652 0x20bc3a48753001a 0xfd434c86950c36))) (q (q (w 0xbac37986570e66 0xec42d387890b52 0x91c2f480990586 0x222c10281570b26) (w 0xb8c18b81bf16aa 0x65429585291036 0x6f408e83fd0f16 0x156449a800d0f06)) (q (w 0x17aa049c03d031a 0x2f5412884e30b62 0x27940f9851f102e 0x6f408e80450126) (w 0x24e0c68559126a 0xc6a08ec5a70319 0xfe4436869913ce 0x16a43b386f30cae))))) (q (q (q (q (w 0x15320cac7850bde 0x1e2417581950bba 0x1e2c192811d096a 0x10944f283170f0a) (w 0x24c223884508ce 0x6342ac89350f06 0xff400681bd008a 0x16843e54045807a)) (q (w 0x168c3e54093808a 0x1e3c540833c823b 0x1143e583fd0126 0xd4c0324093864a) (w 0x107401482e308f2 0x1140de87cb007a 0x1074171847903ba 0x1e1401e80290f96))) (q (q (w 0x24e0de80450126 0x6f423c852500c9 0xa43e5841d05c6 0x11401980930f16) (w 0x51c2524029807a 0x308c21a403d88fa 0x18a4435898d0e92 0xeec52e86990d22)) (q (w 0x1d4c49a80d50bde 0x1f2c01481bd007a 0x25b41b140458c3a 0xb9c426882f07ee) (w 0x137c311862505da 0x1d4a032c5ef024e 0x4ac09784a508fa 0x114399838300ca)))) (q (q (q (w 0x1e3430e8029037a 0x27a022c7cb050e 0x10bc4228781025a 0x187401e875301aa) (w 0xfea032c1bd0052 0x47409e85a110fe 0x29c4c68623109a 0x1d4c0328bcd0e92)) (q (w 0x340de85ef007a 0xf630e87cb0052 0x35413185a30279 0x1ccc3c687cb001a) (w 0x118421a4065807a 0x249433880db0d52 0x21ac41783630642 0x188431283ed05da))) (q (q (w 0x1034201812709be 0x1d4c0a28749014e 0x17bc252812b00ca 0x223c01481bd0b9e) (w 0x1e341c180450c3a 0x24aa032c03d0e66 0x3541318a9107da 0x111c23e8753025e)) (q (w 0x11401e873300ca 0x1e3430e81bd0bde 0xd8442d83fa807b 0x168c3b3813d0166) (w 0x110c1d8831f0b4a 0x1e143e5800d0882 0xf440a84a106e2 0x18740de85cf111e)))))) (q (q (q (q (q (w 0xec449b40458052 0x4f405981ed12c2 0x342d285a30ece 0x12841b887850f96) (w 0xf440a84a50256 0xa40de85cf111e 0xf602280d10c3a 0x1162cb82491229)) (q (w 0x2f72032c0b309bd 0x9342e640939062 0x27e01481bd11ba 0x1d8a08ec20502ad) (w 0x1274501418d961e 0x2a5a0cac467108a 0x1a6a0dfc43f07d2 0x16dc20d82190c06))) (q (q (w 0x218c0598acb04ba 0xca42d581590ece 0x20bc3c48363099a 0xb9c05f8611109a) (w 0x189417282eb05da 0x4944bd814b0c46 0xeac24480d10206 0x1e3c2f483b1079a)) (q (w 0x22fc3c583c10972 0x6fc1ef85e50a8a 0x17bc0958371074a 0x21dc049849d0272) (w 0x40e01e81bd0052 0x1ff43b384ad0541 0x18a446d88a91486 0xc7c1b1868b0d06)))) (q (q (q (w 0x1e3c3c581030886 0x6fc1ef83c1117e 0xe941b8812b0bde 0x6f40148093093a) (w 0x40e43b803d0272 0x1d240dfc1450ea5 0x17bc0938a91014e 0x1e3a0e1c12b10ee)) (q (w 0x16442bc84ab0fe2 0x1e2c28f88bf1346 0x22a44178363064a 0x1e140e186210c4a) (w 0xe7c24e81390206 0x21dc049800d06e2 0x40e0de8029007a 0x133c25589b70f11))) (q (q (w 0x65450d89a30966 0x11e423a800d0a3e 0x1e140e186230e22 0x24c08184a108ce) (w 0x6f4014803d10ee 0x119c23e87851186 0x17bc08184a1088e 0xf443b80930256)) (q (w 0x2b1a081c1bd0052 0x13942aa41398a56 0x62401f81c0832b 0x237404f85cd0bc6) (w 0x82c3b185a302ae 0x205c29b82070412 0xb8c27285550b42 0x40c233846f08d6))))) (q (q (q (q (w 0xfe0de8029007a 0x173418e81e70dc5 0x34106889b032e 0xb8c2728555102e) (w 0xf4081846f08d6 0x4e401f81bd0052 0x40c237846b05c6 0x90a04fc1bd007a)) (q (w 0x55c0e285a305f6 0xfc04f82050402 0xb8c272800d0aaa 0xa401e846f08d6) (w 0x360de84670206 0x1d9c3c482eb00c9 0xdc408185a50b46 0x119c2398887001a))) (q (q (w 0x1694081400d837a 0xfec4d98366807f 0x188c312884d105e 0x1d9a032ca430166) (w 0x1e241758065007e 0xfe00681030b46 0x1e1a032c52b1429 0x645e1409f9836)) (q (w 0x940ce80cf019a 0x139c2d2820b0506 0x55c46e8b2e8033 0x19404f8019004b) (w 0xfc0958acd110e 0x6f4081803d0052 0x249c0ab403f801a 0x26c42a285cd008a)))) (q (q (q (w 0x1654250839f074a 0x3401e8029164a 0x1160de8103007e 0x52c16089590f6d) (w 0x9ac02282830cae 0x17a42a285cd0b4a 0x4ac2ca85a31362 0xdc41cf83a50756)) (q (w 0x24d425084a5164a 0xa40de800d007e 0x40a006c103007a 0x2443c2403f8a82) (w 0x28441b38371102e 0xbac01f8625105e 0xf4273800d037a 0x40c2d187890206))) (q (q (w 0x221c00c809e807f 0x40c01e8029159a 0x4ac049803f0256 0xf401481bd007e) (w 0xa404981bc8033 0x155201fc12b007a 0x13941d481c51386 0xf401481bd1382)) (q (w 0x221c56680190206 0x92014c03f013e 0xfc443802900ca 0x6600c803d037a) (w 0x2cc1dd82eb126d 0x1e3c2d287671486 0x343c280190b42 0x3608185a30f12)))))))) (q (q (q (q (q (q (q (w 0xca00cca6b0b99 0x1d043b2400d801a 0x10d2012cb950efa 0x7c41ec40298776) (w 0xd0445e81571646 0x179c01c83511442 0x17042a3895f0bca 0x75c46284e509ce)) (q (w 0xf600687e28067 0x4ac60d88410f0d 0xf61408657007a 0x2d457885a50596) (w 0xcc2e681d7102e 0xeec1fd403f8b2e 0x1d8c4488024808b 0x55c0c082050bbe))) (q (q (w 0x7e42d287271092 0x75c05a852b0b42 0xfc2d2800d100a 0x168c01988170a9a) (w 0xce47b89b0804b 0x1c8c37b88db0d25 0x283c16180f30e4a 0x201428f800d02ae)) (q (w 0x14ac2ca81810bd2 0x241e183ea807f 0x60401f8157049e 0x217c19b85950bd2) (w 0x16942d0895f05c6 0xfe38480330a56 0x177c048c18102ad 0x1d7c40040b58a56)))) (q (q (q (w 0x195c3a286f711b6 0x53403d87250e46 0x262c3b180d71122 0x8140cb8047159a) (w 0x171400481570e6a 0x3415780b50bd2 0x147c38488ed0b42 0x7e429585a5100a)) (q (w 0x177404840478aaa 0x1732023c52b008e 0xbec0238597007a 0x201401f82df09ca) (w 0x169401287090066 0x345d840258b46 0x3443e87868067 0xe741cc8acd06e2))) (q (q (w 0x1d2201ec025003a 0x1fb40ab84090506 0xdc44938787001a 0x741ce8399159a) (w 0x2f4c2f480190492 0x66012803d088e 0x120a012c00d10f9 0xd3c4b8403d8a3e)) (q (w 0x1bdc392403f8a02 0x643c140478ac2 0x24617484be80f7 0x2d620780a707ed) (w 0x1c8a06bc00d12ad 0x343ee40f3801a 0x4e600686ee8207 0xfea0a6c72907f5))))) (q (q (q (q (w 0x1c6c2eb41818d2e 0x6f60068a128313 0xd9a0e0c6970205 0x70e344812907e6) (w 0x1c8a079c01d01e5 0x304459a41c59562 0x21ac22984510872 0x1c8c49182ed05ce)) (q (w 0x75e1dd83250dda 0x1c9a0eec39d0aa5 0x161c61541e79216 0x2e441541ed9686) (w 0x113424a40238046 0x48c30a81028173 0x866271855483e7 0x88615684470229))) (q (q (w 0xbda116c00d123d 0x17d40c44235802e 0x77c5b541898a16 0x343a0424183c2) (w 0x91e04682308487 0x1e02127c38b092d 0xa064228263884a 0x3430c4283979a)) (q (w 0xa5623e84a4850f 0x1332150c55d0871 0x179a154c55506d6 0x22f2157c2bb127a) (w 0xc2411a42cb8372 0x138c0b78219099a 0x153c5cd87208433 0x7b60a281ec846b)))) (q (q (q (w 0x79a0bdc17b0999 0xec15141e7864a 0x342f8403b854a 0xb9e18f8362859b) (w 0x6ca11acbf10469 0x241c25241b39102 0xbee4b1878885ef 0xc261ff84050ced)) (q (w 0xc5e1bd83750ced 0xc6e2d384b90999 0xcae2fb845b10f9 0x252a198c00d0fd9) (w 0x34392433d85d6 0xd1e2bd89508683 0xaaa1a7c51f10cd 0x2c2c52d426584ca))) (q (q (w 0xd6600687e886a3 0x2ed45e6826311f1 0x2e24336891c86bb 0x17c43c987910f1e) (w 0x1e3a1b0c01d001a 0x1a5c1b08785181e 0x3439187dd10d6 0x1d9a1b0c01d088e)) (q (w 0x16a4094836b8166 0x17c4314875301aa 0xdb600e8785001a 0xd740fc884306c2) (w 0x2ed421383fd0e86 0xd760288763179a 0x11021b0c9e10e59 0x15ac2b482a5012a)))))) (q (q (q (q (q (w 0x178c49640958b42 0x345f1437783c2 0xe3e2bd856086f7 0x1f721c8c21712ad) (w 0x81454543938bea 0x1ee524807a872b 0x141a163c521058d 0x22620ddc3390376)) (q (w 0xce600380ef0e02 0x205a1d1c1431639 0x23f21d2cbd50332 0xc6606280c90632) (w 0x18e06580630191 0x290a064c0390675 0x2f42065c0b3126e 0x2c340fb433b8fa6))) (q (q (w 0x11a1d6c21f0436 0x158c1fb4047895a 0x1e6c2fc879887b3 0xcf21f1c7950f3e) (w 0x345e4433d801a 0xfae44287b087d3 0x161c4c4814717d1 0x116175804487db)) (q (w 0x100e006801d0fb9 0x2d8c3da44098c2a 0x6e4281440d8db2 0x10761c183648837) (w 0x2112169c2d30fc1 0x210453184a714ca 0xec41fa44238732 0x1e3c2fc8784885b)))) (q (q (q (w 0x1e3a21ac78b0f12 0x343c58789008e 0x10f62378a3a808f 0x2be2227c29d1719) (w 0x2f9c3ce445382aa 0x11e620387da88eb 0x124e5a984530a61 0x10b224ec4070929)) (q (w 0xf94613442d85d6 0x1fbc44343e5894a 0x12ce4d78366893f 0x1cca261c2c113c5) (w 0x27a097c753025e 0x6d456844c5817e 0x137e2fb8ace89bb 0x5ca237c46f14b1))) (q (q (w 0x17f412741738416 0x2e62fb80b8849f 0x19a167c2cf13fd 0xd6c13b40678bf6) (w 0x13ae003890084ef 0x106a1aec14906b9 0xb7438642418482 0x276006809c8837)) (q (w 0x29c2249c4930a5d 0x17dc4a644f38bea 0x14962f98b8a8a37 0x11a10cc2050431) (w 0x743f14047803a 0x14a600688708a4f 0x190a033c5af00cd 0x17cc1a342d185a2))))) (q (q (q (q (w 0x14b62fe8854868f 0x14a2293c00d0a4d 0x7842994529803a 0x25604a85768a5f) (w 0x24e2298c2eb0195 0x27f41b145398166 0x15061588aa48a7f 0x7fe317864903fd)) (q (w 0xe7c1ed8a491251 0x1c9a1cfca6313e2 0x30542a64545919a 0x2b24290803f0aa6) (w 0x148613887f2807f 0x1526002800700b1 0xd8a2a5cb3f0f5d 0x38438e455d864a))) (q (q (w 0xfe01f89a28abf 0x343c287ff0ef1 0x343f54563803a 0x110c55d84448acf) (w 0x8ec1a585188ad7 0x214c2ea818b03a6 0x1c2c38c85b90b7a 0x237a28cc44d0af6)) (q (w 0x244c19a80f9107e 0x1064139827481f3 0x341c842738826 0xe462ac88c684eb) (w 0x1e32209c0b30edd 0x1ce4431441995b6 0x2b2c58084128aef 0x2e721fac3f707ea)))) (q (q (q (w 0x104e24a849906f2 0x207a24cc0ed1695 0xe9c1f6458f869a 0x98c20b43a7977a) (w 0x105e0e08a5c87db 0x157c38c886b09e9 0x13d607086190e46 0x2bfa2afc4271769)) (q (w 0x150c3c8459183fa 0x150e006878d0f12 0x3022cac00d1245 0x3439340c1801a) (w 0x258a2d0c7f50b2f 0x2b522d8c2eb095a 0x92c06345b58a16 0x1f7c0d9424b819a))) (q (q (w 0x18540e141b3801a 0xc94079840309fa 0x16ac02341c3803a 0xa8c1088a0d0af2) (w 0x249c15f85eb03b2 0x1c9437b843489fb 0xa8c108801d001a 0x119c2d581d9057e)) (q (w 0x169457041d989fa 0x76615f815503b2 0x7660ec85a515bd 0x1eb43d485b10f4d) (w 0x7662d481d889fb 0xc4e59883130951 0x1e343998ab31709 0xd0c1a584f68b6f))))))) (q (q (q (q (q (q (w 0x62c0c184c08697 0xb1e17082c68317 0x65617185890329 0x1d8a2dec4070fd9) (w 0x2cc27445c183ee 0x28bc52582e28b87 0xb3600e82cc8b8b 0x1a1a2e3c68906cd)) (q (w 0x8322e4c01d001a 0x1bb2106cbd5074a 0x172e00e800d15da 0xd9c1be896d0299) (w 0x38431e81ac829b 0xb4c0e480df09b2 0x3427482d10e82 0x1d8c278800b0b86))) (q (q (w 0x6b63c285a70f12 0x2cc343814d1421 0x1e0c09e85a90ece 0x6b402680550e66) (w 0x1e24005801d001a 0x21f20a6c7850b4e 0xdc419a8443088e 0x7407c87871226)) (q (w 0x102409241ad801a 0x740d680d106fb 0xdf2204c14d002e 0x32c27444d9803a) (w 0x49c1f784948b87 0x1a2c43486290d62 0x110418f844706ce 0x3442e183b1088a)))) (q (q (q (w 0x1e0c00e800d09b2 0x10242d3814d027a 0x111418f85ca8bbf 0x17be39489f68bd3) (w 0x13a22f9c01d001a 0xec42f480d1128a 0x2522274c7890be6 0xc7430484cf0c6a)) (q (w 0xdc41a18305120e 0x20bc18f8a11087e 0x188c31289530e22 0xf3c2f4812701a2) (w 0x13c42ac83b107de 0x1e1c3c48011003a 0x4f42ef84e907fa 0x169c0a684090f06))) (q (q (w 0x18a41674127802e 0x49c2e143cf8be2 0x49e2d38409027a 0x241c09684250141) (w 0x286095846308d2 0x3425183710a89 0x12cc0944409803a 0x1a6434a8629105e)) (q (w 0xec42f744b387f2 0x29c3a4881b11fe 0x28420483fd0966 0x3407c8783027a) (w 0x4ac2d38789003a 0x70600e81c08967 0x28441d8848f13ed 0x1f7418f8689087e))))) (q (q (q (q (w 0x1e2400e800d0b96 0x2b3402787830f0e 0x5c2d3814d0966 0x49c00280130022) (w 0x13a600e800d0e52 0x2cc06682670f21 0x27dc1fd83fd080e 0x82413d815684cf)) (q (w 0x106456983190046 0x2844084810706e2 0x1f7418f8689088a 0x1e2400e800d0b96) (w 0x11c43c187870256 0x28441358576820f 0xfe41fe848f019a 0x41c3b380b302c6))) (q (q (w 0x13a40e082670762 0x1343c1813d0ec6 0x2b34443809f009e 0x49c09584b30f0e) (w 0x5c2d38789029a 0x41e00280130022 0x1e0a084c80b0771 0x111418f88ef0b96)) (q (w 0x5360838655024f 0xdcc24789810611 0x1a2434b8a1113ee 0x1e0c2f887dd0c52) (w 0x1e1c016801d001a 0x1c641c3823e84cf 0x19c30c887d123e 0x6b417280cb0ece)))) (q (q (q (w 0x1ccc56685050a12 0x1e1c3c982670096 0x111c234847305fa 0xdc01c8b13147a) (w 0x5341d883c50012 0x7400685590caa 0x170a0a6c4bb020e 0x12c09781ad05ca)) (q (w 0xe422283b1029a 0x20bc1a18a10835b 0xb3c4a98625065a 0x9c483423f81a6) (w 0x4bc44380a104cf 0x1d24306867f047e 0x28c05380ad0162 0x10bc00e80d3023e))) (q (q (w 0x98c48340a18ea6 0x32c0978887025a 0x2843bc85e10ece 0xec40d68783027a) (w 0xdc01c84450886 0x12ec2788007005a 0xf14093402d829a 0x12ec083802d0012)) (q (w 0x7400683ce805b 0x31a050c779006f 0x23fc40d840904ce 0x2840958887025a) (w 0x1663a9878300b2 0x23fc40d8a9d120d 0x4ac443812d01f2 0x1de402c83cf0fce)))))) (q (q (q (q (q (w 0xf14077807d0106 0x1d4c01680350012 0x41c00e800d029a 0xc942e5402d80de) (w 0x268a02cc7850f16 0x832037c51f137a 0x30a050c51f16e6 0x12a2061c73303da)) (q (w 0x4f420e40cb9096 0x1c9c41780cb06be 0x4cc3a4881b0b4e 0x74006812b0e66) (w 0x11dc23d80c30f1a 0x1c7a065c12f159a 0x342de40f9889a 0xeec0708438823f))) (q (q (w 0x253c19a8785063e 0x2d043f641278ef2 0x741cc8787159a 0x150a0a6c371001a) (w 0xdc40a68ab30b4a 0x7430c86e912b6 0x1543b1414d801a 0x5362d5814d035b)) (q (w 0x16a42d58a750f1d 0x343bc81a517c6 0x6b43c5801d063e 0x49a0a6c009029a) (w 0x41c3c788c90fbe 0x3400e814d0242 0x22d458d41078012 0x1ccc3c68ab305aa)))) (q (q (q (w 0x3e420385188243 0x7b405087870f26 0x1d24090853709ba 0x13c4399800d1342) (w 0x1ba41dd801d0ec6 0x2124610875316c2 0x18643ee87270c2a 0x1ccc0068789096e)) (q (w 0x16ac00e85a90f1e 0x2863c28131020e 0x344076812f06f9 0x28419a85a90ad6) (w 0x41c004801d00aa 0x4bc09240a18262 0x205207cc0d101da 0x1fdc24a815d0b06))) (q (q (w 0x1ac43f183f307de 0x111c1df800d0c32 0x2b34234812e8243 0x1104217801d0242) (w 0x2f941d881a1034e 0x84418f8565008e 0x185407c88a10ad6 0x3439188a90806)) (q (w 0x1e3c2d58789095a 0x41c00e87630b52 0x3e6050878b0262 0x1d4090c0ad0251) (w 0x284c11c8c110002 0x3e421a87850776 0x22a42d58789095a 0x100c39186150d4a))))) (q (q (q (q (w 0x94c00e85a90f1e 0xa24004800b001a 0x2843c58131020e 0x31a03ac00900aa) (w 0x1403a40a187b6 0x1a5c1fb40f98006 0x49e13d8bfa820f 0x2b32098c5a90465)) (q (w 0x16242cc414d809e 0x2861f080a082bb 0x23ba098c13104d1 0x155a0d0c0870106) (w 0x7da0d3c35706b6 0x8360ba81af0402 0x98c2548ac510f1 0x141cd85ab12e6))) (q (q (w 0x4bc443812d0256 0xbda119c12f146a 0x2a7c41a423984c6 0x54c107423f8772) (w 0x9061208534841f 0x98e2538bbf0949 0x1e5a133c6a50865 0x902135c7b30da6)) (q (w 0x101c26f42418372 0x2d0c4838c2a84f7 0x1194109890685ab 0x22dc09b42139796) (w 0xbde2398b78826f 0xcea184c9e9094d 0x5245e68bb506ba 0x200403984388293)))) (q (q (q (w 0x1ce3ee86a501b6 0x138c0b782050551 0x7ce00e81f282df 0x2c42154c27104b5) (w 0xdfc19543198996 0xcee40488be8657 0x154a01ec8890079 0x1c721abc9cb0906)) (q (w 0x5dc033435b801a 0xf45ea417782ea 0xd762a38192807b 0xa3a1bec00d0fc9) (w 0xd54153428f863e 0x13e418f819f0886 0x199a1aac50b1262 0x1fe207ec0ff01fa))) (q (q (w 0x15ec0c440ff803a 0xe1e256877e8313 0xf3e224844b0c11 0x24a0adc1a502b5) (w 0x24e2338423073e 0x1102052c0a50e91 0xc340ae439f88ce 0x2ab20aec4ed05be)) (q (w 0xd4c488430d83e2 0xe0e1c1859087e7 0x1e32204ca510f1d 0x10763c9878b0312) (w 0x30a211cc4270471 0x108e096812f0256 0x2abc3c54439910e 0x115427a84af086e))))))))) (q (q (q (q (q (q (q (q (w 0x186438c84390f0a 0x67c00e872310d6 0xa0c3c982b30e3a 0x34c443812d025e) (w 0x271a159c00d0ea6 0x1cba224c4a306e2 0xdc42d38727105e 0x2ed43c1801d0952)) (q (w 0x340958887025e 0xe841f6836c8897 0x4bc095844b083e 0x1de21b6c887025a) (w 0xeec60342b38566 0x36c09043ed801a 0xbee17d878c8243 0x2dba20fc99f06c5))) (q (q (w 0x8943c7444b8402 0x89e113878e844b 0x1e3a232c5930f1d 0x156425c44779016) (w 0x120e2ba878e88f7 0x1e3a257c56f0f1d 0x156411844b38ae2 0x125600684948463)) (q (w 0x16e225cc00d0b7d 0x342dd44cb801a 0xf061e0878e89bf 0xf2a1e3c559078d) (w 0xf143c743cb8ab2 0x138e2b9878e878b 0x14ea274c56d0f1d 0x342ea44ed801a)))) (q (q (q (w 0x141600685da89eb 0x175a28cc00d0a79 0x3424b4535801a 0x12460068490892f) (w 0x16b229dc00d0bb1 0x15a43c7453d8ab2 0x8ae115878e8a87 0x12da117c22f0f1d)) (q (w 0x156436544b78ab2 0x155e006858a8a8b 0x27b22b4c5591401 0xf5c3c7456d8ab2) (w 0x15be2ac89ee87af 0x27122b8c00d143d 0x156453045738ab2 0x15de2ac8a2a8aeb))) (q (q (w 0x1c122c5c5591551 0x343fb4591801a 0x169e2ac8a5a8b27 0x2f1a2d4c00d0dd9) (w 0x156451845ad8ab2 0x16ee0068be48b73 0x1cfa2dec00d134d 0x3432f45bf801a)) (q (w 0x166e2ac859a8b87 0x15fa044c00d0111 0x156413b457f8ab2 0x11be2ac846e84ef) (w 0x2482168c00d05a1 0x3432345cb801a 0x175e00689f28bab 0xf722ecc5e10f1d))))) (q (q (q (q (w 0x156409d43dd8ab2 0x176e2ac88908277 0x238204cc0990f1d 0x340eb45df8ab2) (w 0x1786006876083af 0x12720f3c00d03cd 0x1564249449d801a 0xb4e00682d28927)) (q (w 0xf8a21ac5590869 0x156402343e38ab2 0x10f62ac843c808f 0xf922f4c559139d) (w 0x340e243e58ab2 0x25604a878e838b 0x114a2a0c00d0a81 0x15642b544538ab2))) (q (q (w 0x6ce2ac81b28ad7 0x14822f7c00d13b9 0x343ff4521801a 0x104e00684128be3) (w 0x9aa016c02d0f1d 0x4243c7426b801a 0x91e2ac82468213 0x1ca065c0cb0f1d)) (q (w 0x340ad4073801a 0x56e2ac8350801b 0x1e3a1a8ca690f1d 0x1a43c2436d86da) (w 0x15663c580698f12 0xe0401245f391aa 0x79c3b445f58f06 0x165c2568ba88bef)))) (q (q (q (w 0x743cc879b0bf7 0x17de2fb87708bfb 0x182e3b38217008d 0x15b22f7c2170bdd) (w 0x14d230cc43f07b6 0x163e2bd86670b1e 0x2eda124c2490509 0x2e5c55e4285828e)) (q (w 0x9230dc14504c6 0x13243b14025889a 0x16862d084c08993 0xa5a09cc01d0271) (w 0x1e0a0a8c151035e 0x145c282405980b2 0x12461c28490852f 0x95e12c8ba304ad))) (q (q (w 0xb141fe80a3082d 0x4ac1268351169a 0x1e2a12cc2c3004e 0x262161c7830b2a) (w 0xb0c1d883bb044e 0x111c12c851f0bba 0x2d3c2398785003a 0x4ac56689c1004e)) (q (w 0x1552113c481013e 0x20c088815d00c2 0x2d3c532824b111a 0x147c29585e302ae) (w 0x25c23f8a0908e6 0x27043a38481004e 0x8240ea8b5080c3 0x2f7c0ee854d11ee)))))) (q (q (q (q (q (w 0x2704095874700c2 0x25c23f8acd1412 0x1aa030c227013e 0x23d2021c2090086) (w 0x18402181570416 0x27c4e08a09004e 0x221c23f812b159a 0x24027805880c3)) (q (w 0x2f844448ad30082 0x9c443847300c2 0x1832041cacd013e 0x37c1d98677139a) (w 0xb0c1b9868901b6 0x1c7c19284030386 0x2794532878b0f06 0x2f2088c2fd003a))) (q (q (w 0x9342a3831d0036 0x2fb406780c70037 0x26c5a787910222 0x111c041820b02ae) (w 0x18423987850902 0x2b3404f80270086 0x2d32041c12b110e 0x55c5f6824b0036)) (q (w 0x9c02180610416 0x31a00dc12b110e 0x2b4c08680411532 0x27c013812b0036) (w 0x1841718acd1412 0x6e443847f0902 0x11943bd82250131 0x1a941358c0f01c2)))) (q (q (q (w 0x55c2018a650d2e 0x10a453b888b0416 0x20c00d83fd13ca 0xb8c50480270086) (w 0x4ac566809f0f0a 0x11fc030801d088e 0x6e443848108e6 0xa04096847d013d)) (q (w 0x127a020c887025e 0xc1c0484061873e 0x19ac1dd82f28107 0x1fc1184091879e) (w 0x2661528115048a 0x2204dc3db078d 0x60408140c7809a 0x1d4c22a8b88819f))) (q (q (w 0x1e42086c7930f0a 0x23ec3c94111883a 0x70e22a80288303 0x170c06085d30389) (w 0x17ea0eac2170776 0x11a459541dd8a16 0x89e02a80668413 0x2b320fec1fd0485)) (q (w 0x2743c342459466 0x1d60438074849b 0x91412cc46904c5 0x98e09580030466) (w 0x1294122c0030489 0x98c53b83c90256 0x98c051852684c7 0x1d603a80870176))))) (q (q (q (q (w 0xec405dc01d019d 0x21c00980bc819f 0x19343e6407580ea 0x1e1c08f879084c7) (w 0x6060c0877884d7 0xdc4135c01d04d5 0xaa605482a88503 0x1102161c41f06c9)) (q (w 0x165a162c46709c6 0x11ac4d642f3803a 0x48c06888ee860f 0x1ada091c0a300ea) (w 0x135c327431d93d6 0x4921a8c17501ee 0xae45d043c781be 0x74484837a8793))) (q (q (w 0x28242a943db89e2 0x44e08982a2882f 0x2eb220ec4690945 0x107e4da83350d66) (w 0x1cca214c43b0bd5 0x13d2099c7490266 0x10ee22680b9104a 0x132a235c2e506b1)) (q (w 0x11fe26984bf0602 0x1512037c06f04a1 0x24942d4448189fe 0x127e00e840b0802) (w 0x1682269c01d0acd 0x7414344d7803a 0xcc600e8330850f 0x155201fc06f007d)))) (q (q (q (w 0x17241b2406f840a 0xaf40da85da89c7 0x134e2698496836b 0xb0a27ac43113ed) (w 0x40e00e81030d12 0x302116c01d0459 0xdc408140c1803a 0x740b182a88587)) (q (w 0x7ae00e81ea8553 0x4920f4c01d03d1 0x740944125803a 0x96e00e825a8253) (w 0x247212ec01d04b9 0x743554517803a 0x151e00e89be8a57 0x16521a0c01d0681))) (q (q (w 0x742b84567803a 0x165600e8a908ae3 0x6f22c9c01d0b25 0x745c441bd803a) (w 0x168600e85ba8b2f 0xdf2279c01d09e5 0x7428d437d803a 0x14b600e852c8a37)) (q (w 0x57a2d4c01d0b95 0x742ea415f803a 0x172600e871e8b77 0xcf21a3c01d068d) (w 0x740eb433d803a 0x172e00e85e083af 0x79a1bdc01d06f5 0x741c941e7803a))))))) (q (q (q (q (q (q (w 0x71600e81c48727 0x14820d9c01d0365 0x742f84521803a 0x1ce00e80728ba7) (w 0xfb2195c01d0655 0x7408f43ed803a 0x48600e8120823f 0x4320c4c01d0311)) (q (w 0x742fa410d803a 0x77600e81dc8bab 0x17ea012c01d0049 0x7445545e1803a) (w 0x17c600e85f68bc7 0x95a088c01d0221 0x740ea4257803a 0x48e00e812283ab))) (q (q (w 0x2f2a00ec01d078d 0x5540da43c797d6 0x6d618c844a82ab 0xde3bc80370ea5) (w 0xd600380350ad5 0x4ba18ccb69066e 0xcde56680c38186 0x112e3bc85c30ecd)) (q (w 0x1cc22e1c051025d 0x93e3b9876d049e 0x4ca003c0070489 0x1c095804b04b2) (w 0x149a003c04b025e 0x1c18c824586d6 0x9660598526800f 0x2eac00443198eda)))) (q (q (q (w 0x7340d545f5800e 0x6ae1928b6709ee 0x4e4201855b020d 0x2a613880a90a42) (w 0x1e243c68c2d0e65 0xc4648a82820f 0x49c097427180aa 0x55c2b1812b0266)) (q (w 0x2bbc0d8804d0022 0x9c400980550006 0x9f409985628363 0x1340d881530262) (w 0x9c4002801302ea 0x6c61d783ca8263 0x100c34481070f05 0x9c62d58055009a))) (q (q (w 0xdc05381ed0e91 0x13413883370a4e 0xeb40898156806f 0x29e0ba820d0436) (w 0x55c0ec83910481 0x29c1078b6915ea 0x6e40fb804d0026 0x166a089c175006e)) (q (w 0x9040d8846714a6 0x16ac13485a5096e 0x7dc053820f0226 0x4c401b81b916d2) (w 0x14009804d00aa 0x119c128403782ea 0x29e19481a880ab 0x302047c09b011d))))) (q (q (q (q (w 0x142c0f3409b888e 0x4c606881248227 0x6a617585c70805 0xdcc1b1834509a5) (w 0xd9a0d8c4030d12 0x3843bc41b985de 0x1843c941e78f0a 0x7de2bd84ca80c3)) (q (w 0x1d8a024c0490ec5 0x111c2cb420d840e 0x12340e7850484e3 0x19d42768519029e) (w 0x53e2c289f904aa 0xe242e485d109d9 0x9bc13684cb029e 0xdf443286e90e16))) (q (q (w 0x53e20380f3050e 0x73e302867d0659 0x1974158829705b5 0x14ea12ac2790c4e) (w 0x95612a823b047a 0xed42c083ff07b1 0xa5e108825c84f3 0xbe017803106f5)) (q (w 0x1d8a16dc21704b9 0x6bc3b142ef8402 0x79c0608784835f 0x1e0c19e87888653) (w 0x18345ac8082865b 0xbfc048408392da 0x8b4198869714be 0xc40d440918806)))) (q (q (q (w 0xde44fb808b024a 0x18a4426882f13a6 0xbcc11683310162 0xbac19e82cd0682) (w 0xbfe58287628117 0x18e430180dd05a5 0x2e3c12e826f02d2 0x5a61668659042e)) (q (w 0xf221bcc84d0e29 0x2cc16d437d81ca 0xe461bf8a1085b7 0x128a0a8c20102a1) (w 0x2ec1fe811b0136 0x100c34b812b14be 0x13440a7409b8776 0x105a100c78d0237))) (q (q (w 0xd943d04207840e 0xcc408f868907e2 0x2a1a198c4030a4e 0x4a20a3c47d028e) (w 0x18a42d587670166 0xb4a1b2c1e7059a 0x2a1a1d7c7670166 0x116424b43c988fa)) (q (w 0xf7c54b43d986e6 0xf444482e30676 0x16ac122433b88de 0x9ae20c826a87e3) (w 0x119c40a81810ccd 0x1224217844708d2 0xfdc20089828303 0x36422083b10176)))))) (q (q (q (q (q (w 0x185409480d101ba 0x14fa1ffc4030d2e 0x4a41ff80d106ea 0x105e20186890c2a) (w 0xe5e17a839706dd 0x1d4050c0210141 0x28143f385f50ada 0xcda246c335072e)) (q (w 0xfda24bc12b17ae 0x1a5c2de80a3076a 0x100c2e481270e32 0x151c0b981570066) (w 0x16f20b9c57b080e 0x15ec01985c90e32 0x2cc10b82790067 0xea402181730ece))) (q (q (w 0xbf401387930f1a 0x111c50284730a8e 0x101c566809f0256 0xca013c7830f0e) (w 0xce16b82d908b2 0x944032894302ad 0x2cc01983fe80cb 0x16ac3b380650f26)) (q (w 0x1e0c3c38acd0a6e 0x1de43c882b3004e 0xce1b284f107e2 0x10fc032c0a10011) (w 0x28c18f856d14f6 0x27c095841706c6 0x1e0c2018689159a 0x2c4c019878d0832)))) (q (q (q (w 0x1de41b284f1004e 0xfc43c887870566 0xacc0958365091a 0x9e1f88acd013e) (w 0x2ba2019c1c11595 0x2f042944027804e 0x16ac3b380b3042e 0xacc23487790256)) (q (w 0x9c1b283f10ade 0x111c24e402795d2 0xec42038aca8143 0x104a0b9c46f1252) (w 0xf644a386770822 0x194c0c2825684a3 0x94431d860f09be 0x85c2bd8541001a))) (q (q (w 0xd94050817284af 0x95c3c984030d2e 0xd0430885ab0ece 0xa1c358870b0e32) (w 0x1de43c8878b0f06 0x1e1c13584bb004e 0x3406880608143 0xefc17681690bde)) (q (w 0x2cc56583590762 0x2bac2018697042e 0x1e1c3c180a1080e 0x12ec3bc87910f16) (w 0x1552030c02706ca 0xb8c54984e102f6 0x39c3f783c30b12 0x343b140a188de))))) (q (q (q (q (w 0x28410b879300a2 0x13c00485ab0ece 0x11ec1f88887159a 0x1de41b28061000e) (w 0x243a006c0270f16 0x1e4c2bc843d08e6 0x1334267814f0996 0x11ac16d888702b2)) (q (w 0x1c2c2d58767048a 0xb3414384070cb2 0x1e443c3800d0f1a 0xd9423d80610ef2) (w 0x1832006cae9004e 0x13e29380af0156 0x24c1f2890d14c5 0x2c7c483406188ce))) (q (q (w 0x3ac32d4093892e 0x129c2528b4b0c32 0x16cc56540a188d2 0x11bc49483b112de) (w 0x29605285288157 0x1e4c149875303da 0xd940c082170156 0x1d9c3c88779001a)) (q (w 0x100c34b82870e32 0x185c1a086f70c22 0x2ba42d58027059a 0x29605287668157) (w 0xd8a057c2cf037d 0x1ab418b845d068a 0xac41e8896f0c1e 0x4444e482930c02)))) (q (q (q (w 0x29405780610f26 0x12241b2842f042e 0x1e2c3c88779001a 0xa1c38c87670f06) (w 0x184420186890c2a 0xb3430b83410dee 0x2ac3c685ab004e 0x24fc3a940ab95d2)) (q (w 0x29405986150c36 0x85c055800d0806 0x2ba42d587670ef2 0x13ec14682d2814b) (w 0xf44356845d068a 0x13cc0e288d50c1e 0x200c28582b10272 0x44410b80fb0af6))) (q (q (w 0x1e2c15987930f1a 0x18404987790f22 0x12240138365085e 0x1d9c059812b001a) (w 0x4ca006c5ab014a 0x24e095861b150e 0xa3a006c00d15d1 0x10440e840a58762)) (q (w 0xdfc2968b17128e 0x104420a85bc8157 0x1c6422680250a56 0x144427c4025850e) (w 0x7c409f40af8346 0x1754186878481d7 0x7c223873312d6 0x147c29b803d0bd6)))))))) (q (q (q (q (q (q (w 0x2ff200fc821063e 0x34c19d8753040a 0xab41ad80d103ce 0x22f4291819f003e) (w 0x1a943bc84b70afe 0x1e0a00fc00d0806 0xf63c482270116 0xf6c06889fd03cd)) (q (w 0xa1c358849c8117 0x34422181e68273 0x734045817c827f 0x47419d408b8ef2) (w 0xd6c06881e700aa 0x148c0cf80eb055a 0x3425b857f117a 0x119c09f40558ef2))) (q (q (w 0x2941cf40eb83ce 0x47606881e701d6 0x7e00f80550f0d 0x1de42f0828d0249) (w 0x1e2c20186150f12 0x192c20889a480ab 0x134c116834b060a 0x14240e98b37029f)) (q (w 0x1e4c29b82ad00aa 0x1e2c48480f311b6 0x112c5a0803c80ab 0xc7c09c8447027e) (w 0x1de459984f70ec6 0x1e2c48480f311b6 0x34c2398752807b 0x1de40be808b03ce)))) (q (q (q (w 0x117c1e685448117 0x1e4c3bc80e101a6 0x1b9433c8125088e 0x22c0a789d90a3a) (w 0x1e4402a803d0a12 0x185c20186150a6e 0x242407988db059a 0x1e4c00f878b001a)) (q (w 0x1bdc08e8778807b 0x49407988db0682 0x24243c5803d0f0e 0x342018615003e) (w 0x174c3c2401f8f26 0xbec17282811226 0x1e0c1a087110f22 0x79c0288136807b))) (q (q (w 0x79c15080d680ab 0xc7c19a819f0f0a 0x1a943bc85010a06 0x154092408b8806) (w 0x1424276838b0e66 0x2ac3c1803d0116 0x13443bc84b70f0e 0x1ac43c487910f1a)) (q (w 0x100c30a82870dd2 0xf6278800d003e 0xcd44c388a70f05 0x79c06980eb0ea6) (w 0x1de4276837109b2 0x1e243c8878d09a2 0x3400f82870dd2 0x151200fc793007a))))) (q (q (q (q (w 0xe7c23385e507be 0x142409280d103ce 0x18543c9803d003e 0x29409f401f8806) (w 0x34c3a984730fde 0x1bdc3bc80d103ce 0x49407988db0682 0x1e2c48484030c2a)) (q (w 0x7e0068793003e 0xec414582710881 0x1bdc2bd81bd0ac2 0x19ea01ec0d10682) (w 0xd1c29a84470516 0x1d9a052c0d10af6 0x1834027800b013a 0x1424045878304a2))) (q (q (w 0x37406c803d014a 0x7c3c88779096e 0x1bdc14387190d62 0x132a01ec00d0682) (w 0x115c15884d5080e 0xd1c29a880d08b2 0x1c64385857b0ef2 0xf4092404f850e)) (q (w 0x7c2bd80250f0a 0x13c420186150f22 0x2d43a440258a6e 0x1d4c22081450762) (w 0x79c06981811032 0x1c643c8877901a2 0x4942018697050e 0x100c30a80250f0e)))) (q (q (q (w 0xa1c3858478804b 0x15ec00687890f1a 0x2d7201ec791003e 0x85c10a88130892) (w 0xec413986010e92 0x29422085130a2a 0x79c06981810ea6 0x1ba42bd877901a2)) (q (w 0x1bdc14387190e16 0x4943c383fd0682 0x1e3407f8b77007a 0x7c2bd8789004a) (w 0x1854143870b0f22 0x1352012c00d0806 0x101c24a84cb08ae 0x1ac43c4804f0a1e))) (q (q (w 0x1c642bd85410e16 0xf63bc8215050e 0xa2c2cb83d10b1d 0xf409280e101a6) (w 0x1c44385847f0f16 0x24240de87890682 0x1c642bd8025008e 0x1de43c8801f050e)) (q (w 0x7e00684030c2a 0x1d8a012c2070ec5 0xc40e7403d809a 0x2c450883670686) (w 0x13e5b4836a809b 0x34c22084690ea5 0x13c293408b81a2 0x2c424f401f803e)))))) (q (q (q (q (q (w 0x15c41758121008a 0x11620186970c2a 0x15c404d83d50585 0x1e8417580c10242) (w 0x100c30a87c10f5a 0x26e0a48336809f 0x27dc05d840b13e9 0x48422881a90862)) (q (w 0xbac20186150d2e 0xc843578556814b 0x1c2c2d484370766 0x1b0420186a5050e) (w 0x13d2055c6730e06 0x2ac4e981a90d5e 0x100c34b86890d82 0xc940d440ab85d6))) (q (q (w 0x258c02888b881a7 0x118206bc36f05ca 0xd2427640d9903a 0xfbc09440dd8a1a) (w 0x2c40418a1081d7 0x1a24069833d064e 0xef41a087110806 0x20c51687828107)) (q (w 0xff42d48437063e 0xeac5ec84a9088e 0x1a941b6812b066e 0x2ac25840b18806) (w 0x3ac04140ab81a6 0x1a9421b85a90c2a 0xff421640d38806 0xdc418f841d087e)))) (q (q (q (w 0x1a240958a110352 0x3ae23484030d2e 0x1144fb80830351 0x20e2018697080e) (w 0x4763c3814d0139 0x79c0418783075e 0x1e1c00687890f0a 0x672041c01f0f22)) (q (w 0x5c450b83e7149e 0x55c011820b04fa 0x10640108043024e 0x1d9c508809d06e2) (w 0xcf41ac86890146 0x27c3c4812b0806 0x1e443c38407159a 0xacc010c13d0f06))) (q (q (w 0x7d2011c01f001a 0x1e243bc82db02c6 0x7c08e8767159a 0x58c2f14043801a) (w 0x244c028878b0ec6 0x3743c54051873a 0x11cc2c887e70922 0x134407f879307a6)) (q (w 0x10c028878d0402 0xb941748acb0762 0x1c2c34b861110ae 0xb341ac86b10dd2) (w 0x1de414384030682 0x101c56687890566 0x1d9c04187910f0e 0x3400f8023023a))))) (q (q (q (q (w 0x2ac05280d28047 0x1c443c682fb09a2 0x79c02283410162 0x8c3c487910f0a) (w 0x3400f813d0f06 0x10c07587888087 0x7c159800d0f06 0x111c04940438046)) (q (w 0x10c01182b30652 0x186c0994051803e 0x8c02182b30107 0x111c54340a5803e) (w 0x35c18f84370157 0x4ac052839b0096 0x1c4420186a50086 0x144058878d0682))) (q (q (w 0x8c3c481e70f22 0x12e006801f0f0a 0x16d4285805f0a31 0x4cc39988430f26) (w 0xc8c1c6405f8256 0x16a421b82fd0766 0x1a9424484470b0e 0x1e4c2da80930806)) (q (w 0x1e2c02f805d0792 0x2c43c684d10096 0x79c14386e900a2 0xacc3c8812b0f0a) (w 0x8c0068789003e 0x24a006c04306be 0x8c021800d08d2 0x168c006c01f0566)))) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(3,14698537099),(6,2031802),(12,1139547611097399503),(13,1139543211910078497),(14,157236269940747),(15,1892538),(16,9150621011633360838689),(18,1085497266796634158),(19,136355214319802),(20,1558308699163549722),(21,4381495706021261461097490666356870),(22,15772377202),(23,58830448975883),(25,5906251831),(26,120410080370803),(27,1058469619772547207),(29,8633923006042299809964),(30,9731891246),(31,9335137998015014060238),(32,139103053250593),(34,544998783743385679),(35,1053968764427460658),(36,9731924014),(38,6774587282041147047049484793208850),(39,5030607102133806601611902011580442),(42,8670987641971211903003),(44,128658297274574),(48,9335106467319594090611),(49,7969822186296669536401),(50,527426233476203905599208038538),(51,1035928528602734689),(52,109416273159295822887477290),(55,1085495067505189033),(57,50032745381907),(58,14161666199),(59,28110587807869520008265734),(61,9335174030111171772494),(65,1013423726149107745),(68,9150666050926625734753),(69,1013430326774947867),(71,539807447921874420545266802803),(72,34760380886610823061553184),(73,1013430876330237985),(74,68312389427989571186147442),(76,544750443698991235197847158899),(77,1085491219147202593),(78,1117019163707097185),(79,15033630753),(80,70730462468690554849042547),(83,13355924648407215857675),(84,544998782736457753),(85,1013423726350442589),(87,13356005718149585920045),(90,188024609194009),(92,12987070831177367224352),(93,5503500310),(96,63228093358106),(97,132506251821089),(99,96217066512522),(100,14631444683),(101,121505699479585),(103,14160543766),(108,37480242601796606584487964),(113,27202970889757340920266758),(121,416),(123,1058470171944280203),(124,13893034119),(126,114852565094406978030247963),(129,409873750948438034),(131,1504334232373297231),(132,71031291772857637833588850),(134,9298140883638408863804),(136,9298276037814301646908),(137,4612194984015260409898),(140,792727003308638254),(141,37783396483986388672765985),(142,9150621011633428160545),(143,66526963695648),(144,19193880595),(145,10552596076484711604256),(146,19193397274),(148,19193348118),(150,10470228001),(151,10470162465),(152,19194404896),(153,10201727009),(154,123155504037921),(155,8670987648569691291822),(157,6936818046562150465651),(158,15436726343),(163,1139534414675681425),(164,1085491219147202705),(166,123159194951713),(168,8892366574258851537069),(170,8670811987840976789619),(173,626472622134709627167687671923),(174,614091105900306089425457766568),(175,11437526317883373985814),(176,213858702778378),(183,8892371099300633370793),(187,824254950284402785),(191,569514684466392652439331405958),(196,4612231017211802509372),(197,1612345298024603689),(198,132503232192558),(201,8597218666330316988586),(202,9187564032779678744752),(205,76473745654671269923790993),(208,1058466322848080019),(211,1085495068377850032),(212,6912860234),(213,60149737269758787654810196241998233606),(214,13892640814),(215,102815948431406),(216,53331616178208),(217,1053962173397491738),(218,1085496718316134573),(220,1504258905692782599),(221,1058470171138973835),(222,63779392733266),(224,343),(225,12765709912188456771610),(234,4612203982416274448410),(235,563013182521303119),(236,1139534413333717165),(238,4612203994514123972650),(241,8892389092256384262289),(243,14631256091),(244,166029477404714),(245,166029477404710),(246,132506251927705),(249,2147696662),(250,13892722734),(251,13872514559911175979096),(254,508963386433069073),(255,4132304886632550826000),(260,1013430326775996573),(262,132503030603822),(263,131953543487632),(265,1121528813467689120),(268,8892371099300566261929),(269,1085468127255675049),(270,34456525915544702910005266),(272,5903665253400881897533),(274,102816485367922),(277,102816619585650),(278,53332488683552),(279,102816350888050),(280,819754100241612915),(281,113811735674913),(282,76171219020335034714685615),(284,9187491979030776979601),(287,76170997447705630625464474),(288,9298240006267967332527),(289,56628540211247),(290,1490976),(291,950359589014364275),(292,1116996623853338792),(293,7969808679346279465096),(294,1117019166458962054),(295,871582331471045670604538036256),(298,63140865398117378243453527212329074712),(300,450592),(301,1396146674501730326),(302,1396146124410372118),(303,103912171069467),(304,1558308699096301594),(305,1135043460572610649),(306,842273747042099354),(307,1932094823784398922),(314,517946396431958042),(315,130306826412147),(316,4612203985716554121238),(317,12987070844371908952093),(319,132503030800430),(320,136354475941920),(321,139103321661585),(322,123709554925713),(323,413),(328,1414163272303001642),(330,1139534415279685789),(331,1396214294466838550),(340,11437526317883374034969),(343,1139540460647653546),(345,12483526689),(346,981888085410529436),(347,6936818045462168944774),(354,9335065931621728469106),(355,1121528814138679501),(357,9335137998015013806255),(358,432),(360,56628540203050),(361,3691200534),(362,1085491219952566425),(365,1396179110363324454),(371,183632065593423),(375,132503030833198),(377,424),(379,1139531115805499549),(381,13208949747138566045766),(383,1058470170803527726),(387,626472924366164547869290889416),(388,1085491219214500000),(391,129205167022126),(393,9150666052578712027296),(394,65289705903524282327285908),(396,123157516910624),(397,1053969871657287846),(398,71031328720404924974973062),(404,119859250618460),(405,4612194978516896579613),(406,126457662341142),(408,1117005963795759136),(409,1062978719843835950),(411,16174415905),(412,8634062628076712738963),(413,626472622171607635956560248947),(414,56630755057686),(416,420),(423,9335137998013403193519),(424,71032730817071915745009831),(426,7708211984171665776226566818062434),(427,1139543212715114672),(428,5906153527),(430,72846525437937515333279914),(432,139102919286941),(438,10469916705),(443,130307833176253),(444,1896135297608646678),(445,58830449360938),(446,102816485187731),(449,4169428074854378496017),(451,896306371617738378730550288463),(455,13651153631026661310514),(456,1504264404861722703),(457,28723617905),(458,1085494515534741673),(459,1040445326933696657),(463,1139534415481421978),(464,123709286916241),(465,65289410557456870878118033),(466,1139543212648169641),(467,1121520013012082833),(470,72844680538322124993282214),(471,1490970),(476,1058448728716075162),(480,120410819158130),(482,120410684416114),(483,1121528813467205789),(485,116562393710707),(487,1747449987975569480),(491,986399381619105906),(493,1035891143395065898),(494,70730241049186286936604787),(497,916146359718113031114648567858),(500,3154378774),(501,8634112177563386011744),(502,563016481593114715),(504,1892384),(505,8892398120348642025670),(506,12618608887593540714578),(513,428),(516,842266599142613106),(518,1080987069696835665),(524,131955220553809),(525,1117025214175879373),(527,76171182131347190535807111),(528,136903761952921),(529,123709756244001),(532,9335115471219240435867),(533,467997858884264306003884032134),(538,13651644583316340760626),(540,14698119201),(541,37783211994024354503131168),(549,837769593967050778),(551,8080525187430506422427),(553,9334894774494520754291),(562,139104664068210),(567,9335169526510470668403),(570,8892344070006086434985),(571,842271545871089778),(572,13872496542763753201761),(573,15705333875),(575,113652235457531251960594505),(576,626472621396740794924316057715),(577,124808731189362),(585,72544293987523164351414387),(588,1013430325232271517),(590,1585333595798208544),(599,15235440754),(601,15235178610),(603,15436898419),(604,1693419987324829752),(606,138548934877277),(609,1139531114798792861),(610,15032655897),(612,1049465718582886446),(619,57181517660198),(620,262170),(622,1085496717980688557),(625,5369356358),(628,134704335839346),(629,8634062628076712550547),(631,1080981022584717456),(638,7261716727097430491967127309467727),(639,130305953980587),(651,563016481593032760),(653,563003285641101341),(658,309521584070576447957808676896),(659,262166),(662,508960090113040416),(663,1135037413930401981),(664,463915846897950752),(666,1711436585663037500),(668,1540287702913114167),(670,136354878374003),(673,16443400306),(674,9335169523761758765171),(676,13825630352),(677,9298212975317508284491),(684,109416420787298211269074986),(686,1504261105521393743),(687,9187491972433707212945),(691,481935743771099215),(692,70730278001253119375802483),(693,986399379404505203),(694,990912328773484659),(695,1058469622188712051),(697,9335169523761758806131),(698,9187491979034602586227),(699,76171182131347190535807091),(708,132505379938511),(709,6899902034917157068915),(710,921139219441970303187357696050),(712,7626493056676983223126425174900808),(713,517972787932479526),(714,157236269940765),(715,563016481593065532),(716,614091105900292572028834799814),(718,9298244509318174343337),(719,614088989948012804407853056152),(720,517972787932512298),(723,626472622134709627167352127603),(724,50583642456090),(726,76473708689116178658041971),(728,108203325485551235583762511),(731,111230030490288337657126959),(732,1013430326574817395),(733,4169432579003291918374),(735,871585959134056323021737304096),(736,96768433111086),(737,113811198804001),(738,1058466323519627468),(740,66526963794000),(741,6107168797),(746,927794855726546961),(747,12986944727088460570656),(748,842273747041992818),(749,6936818044912748806259),(751,1103481976277581939),(752,517973337956999210),(756,6899902032168378056819),(760,70729761325728686972256298),(761,128457002446228620770697258),(762,1058466873409659014),(764,13651108587333000847410),(766,70730646877534465519370282),(767,213856219643910),(768,13651153631026661179442),(771,1121520016233693344),(772,213310893555784),(773,8634112154473709068347),(774,224851335921670),(775,1842038771873669164),(776,3449143),(777,1400676665629884454),(778,3514655),(779,3547451),(780,990912329109028979),(781,123708950945945),(783,3383583),(787,4427475311459307946008),(788,3547423),(792,220455571390504),(793,216059672625224),(807,71031291808897980798419078),(808,3088695),(811,12215058455),(812,3547447),(813,1053957225595887754),(827,224306009833544),(832,828762948696850587),(836,3514703),(843,3514711),(850,3514715),(858,102816485294234),(860,986403780672577675),(866,65288746528713412862705809),(891,3449203),(900,1035948324778795213),(904,3449191),(906,1540350927046377494),(907,1288079524898275357),(926,9298240005718076661856),(931,1085481323140030609),(939,119857236893723),(1000,12322934001327489499206),(1002,3449209),(1015,1139531116342124698),(1018,3481959),(1021,119311240405195),(1028,9335137990317962666160),(1034,121504357154906),(1037,123709622419609),(1040,1139543212648317130),(1043,1085491219751624864),(1044,1139513522008596634),(1046,3514721),(1047,3481935),(1049,2744623),(1050,1058449279075868826),(1054,102814874558598),(1055,1013431426891784399),(1057,1139534414675706009),(1059,1139531116141191322),(1062,3449175),(1072,1117015865104736310),(1073,170428060852262),(1077,3416411),(1091,15033663521),(1097,623996742093032377855052742828),(1098,623996742093032377854448730280),(1099,136351858475181),(1100,8634062630277010899082),(1103,102816753819802),(1104,8633918497494601515146),(1105,8633859946850014077069),(1106,1918659564040838266886),(1111,842269349062525062),(1112,76171514199766512648708300),(1113,129207784136843),(1115,15772434571),(1118,1139543212648317098),(1120,129207314767950),(1122,2040035),(1124,1859767),(1128,139100906021032),(1129,990912328639144083),(1130,3481963),(1133,3416427),(1141,1085491220020134095),(1143,1058466323049865370),(1153,136904298930380),(1155,123709890977992),(1156,128658296430691),(1160,1085491219147604166),(1161,1058466322915647686),(1163,986407629500252314),(1178,2039922),(1182,134702725243050),(1184,1139539913509298381),(1187,12987052816778052313120),(1194,9298240006267967471818),(1199,1035942277397692616),(1200,157233854021658),(1207,170428060852274),(1209,123709354016928),(1211,12322934004627232383050),(1215,9298244509318241714380),(1217,3099408830539973672970),(1220,123708816728209),(1221,128654538801323),(1228,9298240006267967611082),(1230,846779546095444138),(1237,1139531114798727325),(1252,114852565094406983399596124),(1256,76473450488742895968469198),(1263,76473192009122789901680778),(1277,9298244509318174605513),(1282,121510733349021),(1283,8080516178031825715357),(1284,132505379938449),(1288,183625354707023),(1297,986403230916870298),(1298,842273747646120104),(1307,921139219441970303187357958226),(1308,9150598484838728335512),(1310,986399382491603098),(1311,129207784521867),(1312,129207784562827),(1313,19193585696),(1317,1058466323519627465),(1322,8670987648019868377263),(1326,1540294300586934294),(1341,120960977551507),(1342,120411087610010),(1345,71032730812578761746538634),(1349,1040428282691272873),(1354,136905037275306),(1360,1135011021960126620),(1374,1013428677307007133),(1377,128108541304966),(1378,126458401448070),(1380,129207784546474),(1381,188022394601527),(1382,15033565217),(1387,1504264404458922058),(1388,183625354698826),(1390,940872213253382008009491488797),(1393,986399381686542483),(1394,213862662881379),(1396,1892466),(1400,102816753819818),(1402,101716571013289),(1403,842274846889312426),(1405,9335169526511208620205),(1409,9335151511563211866284),(1411,1135028616763613340),(1412,1099002567986659442),(1419,12987016787981905813536),(1423,9298244509318174744777),(1426,1085491220020134100),(1429,990912328639144093),(1443,9298280541963685331113),(1449,1080994218401956011),(1456,1499256),(1460,1499250),(1462,981870491076845706),(1468,990912328102273181),(1469,1058466323049701515),(1472,10403070086),(1473,120410617364555),(1475,12618117945200270843926),(1478,8080516174183870578843),(1479,11437499272096421175318),(1480,1139513522210095258),(1481,846779546028318867),(1484,9335110967618539217053),(1493,1058466873409659027),(1495,9187491980133442781341),(1497,1085496717511073962),(1500,123705595469969),(1501,1035951624051876045),(1502,1121520016233332893),(1510,123709823328401),(1514,1139543212648169648),(1517,1085495068646301872),(1527,103916399558813),(1532,134702188298408),(1536,9298244509318241558704),(1543,104584701487576381735501857),(1545,98967926169768),(1548,1058466322579603590),(1559,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e28f819b17a9 0xc52021c4730081 0x23bc48981350102 0x39c17a8a4b072e) (w 0x68419a812b140a 0x1460b182da8097 0x17e092803115ad 0xdea040c4070a59)) (q (w 0x1bdc2b283b11706 0x103c05440a58682 0x2c61fe833c8153 0x34e1cc82c70c0d) (w 0x1d8a06bc16b0ec5 0x5e43b140dd82ea 0x3ae0b6876281cf 0x1d8a02bc1e500ad))) (q (q (w 0x79402d40ff836e 0x49e0f8876280b7 0x1d8a09ac2030ec5 0x162c3b1413983de) (w 0x5160f289de827f 0x1d8a0a7ca8b0ec5 0x26743b1415995f6 0x5ae57a876282d3)) (q (w 0x1d8a0b6ca830ec5 0x2e4c3b141719732 0x5d657b876282e7 0x1d8a0bccb8d0ec5) (w 0x79409b405380a6 0x5ee10d8762826f 0x10aa0bec2b70ec5 0x3dc3b1418183ca)))) (q (q (q (w 0x66e327876281ef 0x228a0cec1e51141 0x64c3b141a183ca 0x6de0f2898a8327) (w 0x1d8a0bfc17f0ec5 0xee43b141bf906a 0xee0f2803a838b 0x1d8a0e6c2cb0ec5)) (q (w 0x6ec3b141cf8432 0x74611a87628377 0xce20f7c34f0ec5 0xe543b141e583ca) (w 0x806227876283e3 0x1d8a101c3ad0ec5 0x5bc3b1420594aa 0x6d60da876282df))) (q (q (w 0x1d8a084c1090ec5 0x8fc3b142078482 0x8561ae87628417 0x1d8a0bbc1770ec5) (w 0x5443b14219915e 0x31e063876282a3 0x1d8a10dc3510ec5 0x170c3b1406f80de)) (q (w 0xde01b8762844f 0x8d63158ae509ad 0x1e0c20186891421 0x1e4a11fc7870832) (w 0x1292120c78d0236 0x94609582950082 0x25cc20d85c50909 0x95e1cc8827094e))))) (q (q (q (q (w 0x9d40e5823b0c4d 0xb6c02a81830896 0x94c49a84b7171e 0xb3432c87790b5e) (w 0x10fa02ac0b3001a 0xec449a83290086 0xcf405d831f0916 0x1543c1813d12ee)) (q (w 0x96456684c50166 0x1e1c3c684030d12 0x3202ac00d0f12 0x85c4b741cb926a) (w 0x79c1d8808a8477 0x18a405989610176 0x4b2045c779059a 0x109c48181331312))) (q (q (w 0x3412c81e784a2 0x26642fa405580aa 0x752128c335083e 0x3863c9878501c2) (w 0x2ec4cc83b1087d 0x1e343e880b3063e 0xbac20186890f0e 0x1de407085770f06)) (q (w 0x9ae25b80550f12 0x4cc083861b0f05 0x96409582b3074e 0x1e343c983930d12) (w 0x156006826b00aa 0x41e0958baf0125 0x1e22135c3a1025d 0xb3432c877900a2)))) (q (q (q (w 0x15602a81ca80a3 0x1ee1af894100f5 0x1de2138c1f51599 0x1ec09b80e181c2) (w 0x15412c8271096e 0x1ee0068935001a 0x34a09bc2670805 0x15403d82590256)) (q (w 0x60c12a407b801a 0x25bc13c848b080a 0x1e1c059835905b6 0xa1c38c809f017e) (w 0x1e4c10b82cd0cb2 0x1e0c175820d0046 0x9643c48779159a 0x1ec02a800d0b5e))) (q (q (w 0x8c01f80e08047 0x8e25b807b00aa 0x34e25e85d50e65 0x14400680231269) (w 0x22c011c00d126a 0x752028c07b027a 0x84c1e387850eae 0x84c01f87790f26)) (q (w 0x144095807b096e 0x24d400680550046 0x101c0484023801a 0x1463c887870f0a) (w 0x1e0a013c0270045 0x1e443c3878d0102 0x12e0258baa80ab 0x55a03dc3350ad5)))))) (q (q (q (q (q (w 0x3341258897031e 0x22e08382268103 0x129427787fb0ae9 0x24623483a7177a) (w 0x8e01185a3004d 0x1e2a013c2df060d 0x1e343c18785070e 0x32066c7890f26)) (q (w 0x59c45240e18116 0x164c25f83bf030a 0x2bc05385650b06 0x1e2c484860b027a) (w 0x94c3c487930f06 0x85c07988db0e22 0xf2a053c3410dee 0x1fbc08a83e1012e))) (q (q (w 0x11e43c340af88e6 0x6941688788822b 0x1de401181678f16 0x196415487888307) (w 0x74c1484185859a 0x1c0c31881a30bc2 0x242411e858d0316 0x185c3c580470f12)) (q (w 0xd0437b8711059a 0x196411d87788317 0x1de410b818b059a 0x8c00685af0b9e) (w 0x342d1800d126a 0x2b340fa80a68317 0x1de4011818b04b2 0x59e011877902ce)))) (q (q (q (w 0x1de405380e104b1 0x60c011818b02ce 0x1c2445840238396 0x83418440a78b12) (w 0x7c01140e18756 0xb84013401f8ece 0x7c2d2800c8047 0x4cc0a3812c801b)) (q (w 0x19a00fc12b1086 0x16fc3c34027807a 0x47e1c0811e828f 0x59e3e3879b0e76) (w 0x60e3c28b870e91 0x1e5c3aa851b0f45 0x63e144800c8317 0x3418788c10a0d))) (q (q (w 0x141c18f81a88347 0x68c006830f096e 0x68e0168789096e 0xf5c0d2c1ad0011) (w 0x12dc0068053066a 0x72e006833505fe 0xc7c172828106dd 0x1e4448483db05f6)) (q (w 0x74e17987f50f16 0x111c2d0849d0f8d 0x2b8c04688d3063e 0x7743e641d5801a) (w 0x7743c442178f82 0x1cf42f0423b8f26 0xcac3ad423d8f62 0x1bfa125c1dd0f32))))) (q (q (q (q (w 0xec40f98a3702c2 0xc7c221843f01a2 0x12b422383d506f6 0x1f0c2968b1700be) (w 0xa1c35887770f46 0xbcc41782cd0c52 0x92c02fc3410dee 0x4fc123889882c3)) (q (w 0x92e00686b50556 0x95644382590ee1 0x111c0fa8a43049d 0xf6c18f81310886) (w 0xb3431482870d62 0xd840cf8255110e 0x1eca127c00d0346 0x8ec3c5423d847a))) (q (q (w 0x67c0d1824f0f1a 0x87e10f800c8477 0x32111c2230019 0xaec0064225844a) (w 0x95615c800c849f 0x32133c30f0019 0x3c4006427388ee 0x3be077800c81e3)) (q (w 0x32076c0ed0019 0xa6c0064275853e 0x3a6074800c84f3 0x32072c0e50019) (w 0xa9c006427d8546 0xa26152800c8503 0x32145c2c10019 0x8ac006428d8556)))) (q (q (q (w 0x6be0d7800c8457 0x3207fc0ff0019 0x8a4006422f845e 0xa3e14c800c8453) (w 0x32148c2bf0019 0xa740064293857a 0xa6644f800c852b 0x3214dc93d0019)) (q (w 0x1024006429d91a6 0xa8635c800c853f 0x3209fc13f0019 0x5a40064145828a) (w 0x5b60b6800c82d3 0x32151cb2b0019 0x2bc400642a59356 0xaa6512800c854f))) (q (q (w 0x32155cb7b0019 0x5c400642b195c6 0xace5c8800c82e3 0x320b9c1730019) (w 0x5e4006417582ea 0x38e0c780e282f3 0x3215bc8d10019 0x20f400641e383c6)) (q (w 0xaee5f7800c8573 0x320bec17d0019 0x66c00641818302 0x6760ce800c8337) (w 0x3215ecb790019 0x4ec00642bf8bb2 0xb062ed800c8277 0x320dfc1bf0019))))))) (q (q (q (q (q (q (w 0x13ac00641c5838a 0xb1e503800c8587 0x32157c2af0019 0xccc006403b8076) (w 0x7360e6800c8597 0x320e8c1d10019 0x79400641ef83de 0x996132800c83cb)) (q (w 0x32167c4930019 0x80400642d78986 0x80e101800c8403 0x87216cc5e90019) (w 0x1374006421d831e 0x25604a800c85b7 0x32172c4530019 0x81400641d983b2))) (q (q (w 0xba624c800c840b 0x3215ac2b50019 0x63c00041098212 0x81e103800c8003) (w 0x32105c20b0019 0x1ad400642f586aa 0x86610c800c85f7 0x3204cc0990019)) (q (w 0x824006415182a2 0x86e10d800c8413 0x3217ecc2f0019 0xbdc00642ff86fa) (w 0xc1618e800c85ef 0x6aa0aac1550019 0x20a4006418f831e 0x1e6c1c887bc801b)))) (q (q (q (w 0xbcc41787b30f8a 0x1e0a0d5c23b0346 0xc7c2b68447162e 0xa1c35884ad06f6) (w 0x8c0d58789033e 0x8e11d853d0346 0x3441fd83b11131 0x1e5c4b080b305d6)) (q (w 0x1e34011876d0f62 0x100c34b82cd0c52 0x8e11d80ff0346 0x2c5c18f84470579) (w 0x17c28585fd09f6 0x235414386b102c2 0x8c11e878d05e6 0x14f42d781a30356))) (q (q (w 0x1e4a011c23b033e 0x16840ee831f05ee 0x1e343c588870f12 0x8e0d1819f0046) (w 0x17e15288870489 0x1f243ae832b0f35 0x3b425682f482c3 0x1e2c44387890f26)) (q (w 0x8c02f82450f1a 0xa1c179871911aa 0x13a42f640238346 0x11cc42387ef16a6) (w 0x17e076828b05ae 0x86413983c50129 0x62e296818a8357 0x17e1b6805f0549))))) (q (q (q (q (w 0x1d9c3c882410f11 0x68c122802300be 0x841b6405f8f0e 0x24d4122802300be) (w 0x74c5b440218046 0x3fc1ee4023833e 0x74e044800500bf 0x7ca0adc15b04d1)) (q (w 0x9d414a815b0146 0x3740d781d301a2 0x2b7410b40a38112 0x1d4c0c5816104c6) (w 0x1c6405181d301da 0x2da40cf878d050e 0x1ecc2d887b08147 0x1e5c5b482f30fea))) (q (q (w 0x68c01180a30f72 0xa32011c0210f1a 0x3e417e800901de 0x103419840a3800e) (w 0x1eca0adc089007a 0x1ee43d887970b62 0x1e3417987f502b6 0x8401180a316d2)) (q (w 0x8e01085a50346 0x1e4c156818916d1 0x3b43c682d70512 0x28a0adc791110e) (w 0x16c40528783033e 0x56c108822b095a 0x3b43c5878d0f22 0x1e2417987f5110e)))) (q (q (q (w 0x16940d180210046 0x14e43d040218042 0xfd443084070f82 0x9fc40484428047) (w 0x93c2378157067e 0x34a051c0ff04ce 0x1a5c01140a5841a 0x1e1c00481ad0806)) (q (w 0x3fc04a83b1078a 0x34e13384b50a7a 0x9fc1ab85dd13a1 0x16fa0adc46502ae) (w 0xec4584815b007a 0x1ac407682950046 0x6b42018697050e 0x3fc06980ef0012))) (q (q (w 0x840a884b50a7a 0x25843b6415b84ce 0x344166862902b6 0x7543e040d381a6) (w 0xa1c11686b1080e 0xc64046829d088e 0x34c147819f0432 0x15920adc1ad04ce)) (q (w 0xec41a086f71212 0x3fc133815b1132 0x56e06982750422 0x1db43d885310f2d) (w 0x22641d881c10046 0x9d40ad8273035a 0x34e13380ff01a6 0x1aa052c0a50f0d)))))) (q (q (q (q (q (w 0x1ae164810f0216 0x1ac504846d0415 0x55c14e85c10322 0xbec2a4808d031a) (w 0x1d9a035c1bf05b2 0x51a087c62912c2 0x9fc15b810f0d76 0x3440768201041a)) (q (w 0x28fa0a3c27d051a 0x42460c82ab095e 0x55c2e0811901d6 0x51c112822f031a) (w 0x840a881cb0a7a 0xda4037414781a6 0x6340ab84450326 0x92c17d828d011a))) (q (q (w 0xb32037c15105b2 0xa340adc0d1021e 0xc44040874a82c3 0x154408580b50046) (w 0xddc17184870382 0xec41e08809034e 0xe405e82a10886 0x6443c8800900a6)) (q (w 0x4640b4819301d6 0x8bc0c681570b82 0x51c29e8161044a 0x8e010815101a6) (w 0xf40e2806b0211 0x2b3407681710092 0x54413381cb110e 0xbac06740818042)))) (q (q (q (w 0x2cc0fa87831132 0x2b343c480ed0092 0x8c3b38081110e 0x99c03581c48047) (w 0x195c09e83f880d7 0x1a642e683fd0842 0xb24087829b054e 0x195c29340bd84ce)) (q (w 0x9f42ef85cd0842 0x3b407780bd0276 0x73410a806b01a2 0x72c5d98a950102) (w 0x24d4462815104ce 0x652035c0230042 0x211c00c8a7d024e 0x154c1b48a228033))) (q (q (w 0xb7c1708533024e 0x5440378019014e 0x84011893500d6 0x660fa8acd02b6) (w 0x153c53d83530ad1 0x55c13f84e71012 0x20614489350566 0x1394012827705c5)) (q (w 0x145a381d102fe 0x226404683c30102 0x54449a813f07ba 0x304c17f80a4804b) (w 0xf0c040802504fe 0x1bc44c83dd011a 0x8449a8151027e 0x1be03580190046))))) (q (q (q (q (w 0x1bc040c0d109b1 0x3b4106802480df 0x640378887159a 0x66010802300d6) (w 0xafc10184b70435 0x9a2011c267038a 0xa9c004801301ba 0xaa413e82b70592)) (q (w 0x3c4077817905de 0x99c0bd82c70046 0x9607c824c8047 0xf72035c0190b4a) (w 0x3fc051833f0562 0x9942e0406f88de 0x16940ac806f014f 0x35c13440bd8046))) (q (q (w 0xb0c067c8951126 0x6bc07f83dd0452 0x34e05e85a50046 0x8441f5838f0f75) (w 0x1e4414685c102ee 0xd0437b80bd01a6 0x292069c0230b4a 0xa2460980a304aa)) (q (w 0xbbc13f82a9051a 0x2962d28b6901a6 0xec43c9857b0379 0x8342568899017a) (w 0x1e2c56687890092 0x1ac5b480a50f22 0x6401080230b4a 0x3b444381308033)))) (q (q (q (w 0x6600c82cd0c52 0x169a010c2ad04f9 0x177c58140238446 0x296156828080d7) (w 0x18a43c285950ea5 0x69205ec28b059a 0x3441d740d3853e 0x3ae459816c81bb)) (q (w 0x42e3ca84fd0f55 0x43e25b83bb01d6 0x5b2098c6290249 0xae209dc0eb027e) (w 0x8fa009cb6d0026 0x9143c48acd03ea 0x55c06483a4827f 0x99c28f81ef055e))) (q (q (w 0x15ec203843a8193 0x140c28487850f26 0x1e440a880c9096e 0x2e43c9414784ce) (w 0x101c521861f0d62 0x1e443c281510192 0x1aea05cc019027e 0x1ddc226849d0262)) (q (w 0x34c06887850172 0x5440648053028e 0x99c3c88019027e 0x1f0c17885fe80a7) (w 0x37c202844d079e 0x29741fd843301b6 0x21343c283bb04c2 0x290c310862310d6)))))))) (q (q (q (q (q (q (q (w 0x2314283831f0166 0x14c49a876704ce 0x6409f81510192 0x4ea029c2710f0e) (w 0xae408440b9896e 0x221c5668049007a 0x6402980b9048a 0x7d456682448093)) (q (w 0x12600c804900b2 0x272029c0f90139 0x14e029816d0006 0xae444385cb0eb1) (w 0x12407c81bb0336 0x81400c87a5096e 0x12400c84b700a6 0x122029c04916d2))) (q (q (w 0x16c43c84059804a 0x1e343c587890f06 0x4c617987f50193 0x47e3ca811f0e6d) (w 0x19dc1e783b70acd 0x251c039860d0bfe 0x1e0c19285d7003a 0xb343148167023e)) (q (w 0x9c00582870d62 0x1e440138acd00ce 0x16402980490032 0x1ee40228796804f) (w 0x16401387b10f4a 0x660248b690032 0x9e0ab829102e5 0xc9425681b9031d)))) (q (q (q (w 0x1242d2801880a7 0x119c24084428033 0x12d40d681aa8093 0x16600381cb01a6) (w 0x3de15584af01ed 0x82c10384830411 0x542e081db031a 0xbec16280f70212)) (q (w 0x6413381c5037e 0x3de07f81aa802b 0x426221865b0941 0x44208fc5f305e5) (w 0x4fe144813b855a 0x34a052c0a50221 0xa342598205116e 0x65c0c885c081a7))) (q (q (w 0x54076836c828f 0x97200ac2450a7a 0x99c06941518c26 0x4ca00ac53d002a) (w 0x5d40ab80c5026a 0x4ac12a81050526 0x5606e801481a7 0x2af430d849b0b3d)) (q (w 0xdb4049c12b0126 0x64122801500b2 0x3b404940598a7a 0x6429e805906da) (w 0x12a200ac015048a 0x16609580a104d6 0x28609580e10185 0xcb2061c0ed0845))))) (q (q (q (q (w 0x1292070c28507fa 0x1e0c06587890162 0x1d9c09580b301c2 0xf410c40b186da) (w 0x91405880188197 0x10d200ac53d002a 0x162070c28d0422 0x20fc0218463040e)) (q (w 0x4ac10984a9094a 0x10c213812c8087 0x912021c12b05d2 0x16600c80150116) (w 0xbcc46a81e70199 0x10c02c80b90142 0x6400a8245096e 0x9a200ac015126a))) (q (q (w 0x2db40ab80d702d6 0x99c13e828b049e 0xa9c583802a8087 0x3d40ab84a100fa) (w 0x186c40d814916da 0x52c12b402b8732 0x5ec01581f50576 0x9f40f08043040e)) (q (w 0x2b240dd82fd0336 0x2da425b85a50596 0x5400c80370396 0x12dc45b402b84ce) (w 0xdc0e282bf05fa 0xde13380150032 0x10e07780f10011 0x540d188c901d5)))) (q (q (q (w 0x1512015c0370056 0xde233839f0786 0x2d4c0be82ad0222 0xa3410c80191776) (w 0x2da407c800705fa 0x542d2802b002a 0x3e40be80bd00b3 0x5f41568111002a)) (q (w 0x545b4802b01f2 0x8ca03ec0150b4a 0x16403e808b0126 0x16600a802b0032) (w 0x9c1e1827f08e9 0x154a013c39f049e 0x864013852f024e 0x5f417e828d1776))) (q (q (w 0xe6400a80f9000e 0x49c2aa40278032 0x166400a80f91586 0xa3203ec0190732) (w 0x1554177808b8552 0x9c03e817b02ba 0x9e00c8399002a 0x9c03ec5a50029)) (q (w 0x150a013c02b00b2 0x42427f85e50ae6 0x226400c84670886 0x4ec0be405981fe) (w 0x12d407b8059002a 0x2da205cc02b004e 0x3fc05c800507ba 0x2e60158027002a)))))) (q (q (q (q (q (w 0x8a42b5803907b9 0x9c05c82bf051a 0x2da201cc0150056 0xac0138015023e) (w 0x38205cc19f0072 0xafc1a086f70072 0xe601580150172 0xe2045c1d90115)) (q (w 0x156201cc0150b4a 0x2da417988d500b2 0x67c0158027002a 0x55c14c826880b3) (w 0x8a4067813904fe 0x2da444c83dd010e 0x156407f81af002a 0xbcc46a819f00b2))) (q (q (w 0x9c00a803916d2 0x2a8405340598056 0x21e1638281051a 0xc9400e807300a5) (w 0x1e243c587830f0a 0x235420186890c2a 0x5ec045808705e6 0x284015802700b2)) (q (w 0x5400c803916d2 0x32200ec0150b4a 0x74077821901f2 0xac00a82f30fea) (w 0x3940978124804f 0x5407c821903ea 0x9c2ac801d01a2 0x100c179861511aa)))) (q (q (q (w 0x545b4802b033e 0x740508080804f 0x9e01380190073 0x14e10f82790b4d) (w 0x55c06b816b0d01 0x74029827d049e 0x540ec802b004e 0x14e00a8b690032)) (q (w 0x16600a80f91701 0xac02980210221 0x16400e4021804e 0x9e00a80210452) (w 0x152a02cc0810039 0x43c130804f0c02 0x164061810b07c6 0x1bdc0108211004e))) (q (q (w 0xbcc1a086a50fea 0x7406880190806 0x545b480530056 0x5603e80190072) (w 0x1e4416b81890f25 0xab4122878b110e 0x660e2878d0512 0x9c425d835f00a1)) (q (w 0x4fa00cc0150032 0xb3c01b801d838a 0x7ca010c1c50b72 0x1d9c3c280b304be) (w 0x9e15681110b9e 0xae3b387170f09 0x9c14440378ea6 0x8600c8021038a))))) (q (q (q (q (w 0x9e09582e9044d 0x89a00ec01f0039 0x7401040398126 0x6b410c40198032) (w 0x6600a8ae90032 0x100c30a800d006d 0x3fc00c83dd0222 0x760e28289055a)) (q (w 0x44400680cb025d 0x71414482ad003a 0x8600c8054803b 0xac44c83c30091) (w 0x185407f800d0ea6 0xab408881c50806 0x7401081c50032 0x1e4c08987848033))) (q (q (w 0xa22010c78b0f06 0x8844e440198032 0x343c9878d0312 0x27c4438791012e) (w 0xae09581c50f16 0x1040968bcd025d 0x71409d4037801a 0x640158289006e)) (q (w 0x2ba41438719003a 0x1aa00cc28d002a 0x8c133828f035e 0x76133828f035e) (w 0x2343c688990041 0x7600e80188047 0x4ca013c0270071 0x9c138402b818a)))) (q (q (q (w 0x111c4e4402784ce 0x1e443c9878d0132 0xde095878b110e 0x67c1ee80210f19) (w 0x9c011826701fe 0x99c0cf8245003a 0x54574801901fe 0xb9417d8156803b)) (q (w 0x7d4149812e8043 0x91414082fb02ae 0x109448b4023803a 0x221c0968063021a) (w 0x91c03f808502aa 0x1524156824902ae 0x1e440df82fb05b2 0x8401180a50042))) (q (q (w 0x8e122801d0032 0x4d403f80850055 0x53c0b581470462 0x914095802302a6) (w 0x2ba400e8019002a 0x1ac413d4019802a 0x187c3c987530f0e 0xbfc00ec7911486)) (q (w 0x99c23d816f02ae 0x116c2924023835e 0x1ddc3a888610eda 0xbfc01180278eea) (w 0x99c23d816f02ae 0x14ba011c2ad035e 0x2f6c2a984c707e6 0xa2401181270732))))))) (q (q (q (q (q (q (w 0x55c15981ad0432 0x99c23d801502de 0x86411181af0032 0x540b78157035a) (w 0x99c23d81af0032 0xae13f859c8047 0x9a01cc26700bd 0x55c12a82ad003a)) (q (w 0x760d782670056 0x2c941fe80330ecd 0xf0c00e8b1f120e 0x226405183b10072) (w 0x3fc0d78019002a 0x55a00ec2670046 0x9e0d782b3039e 0x1f1c3d081d70f59))) (q (q (w 0x7412a810d0f9a 0xac0ab8289055a 0x99c23d8023004e 0x760d780150032) (w 0x1e2c3c281d70f05 0x9642f8876a804f 0x1bc5fc85e70a12 0x67c00c8015039e)) (q (w 0x8c133847b035e 0x1e4a019c01d051e 0x88c01c8027804e 0x5400c802b02ae) (w 0x8c019801d035e 0xbfc0ab401d84ce 0x7d401e81cf0432 0x740508887159a)))) (q (q (q (w 0x5413381af08f6 0x6d40ab401d8032 0x5400c81f105f6 0x13246004023803a) (w 0x8414082fb031a 0x7400a801903e2 0x6600a8ae90046 0x6200ec4550181)) (q (w 0x7c443402182b6 0x1e1400e87928047 0x3bc07280230ea6 0x7606881ad0432) (w 0x4ac0768061110d 0x10e2011c0d10366 0x8400e81b301da 0x2ba4133801901a2))) (q (q (w 0xae4113401d802a 0xae0108019035a 0x4410780d30581 0xae408c80c70026) (w 0x4607680e501d2 0xfb4009c0430f09 0x81c3c987910956 0x4b40978283007a)) (q (w 0x7400c8011110e 0x70c00940118042 0x34415c87530f26 0x4e20186a50046) (w 0xc6c56681990625 0x39c08c8017007a 0xac0088013000a 0x4ac00e8019002a))))) (q (q (q (q (w 0x28456640118042 0x83407281188027 0x440508013110e 0x2ba400e80190042) (w 0x168c00a85ab002a 0x2cc1bc4011802a 0x4e3c88767080e 0x844168819f0519)) (q (w 0x18443c4816304ba 0x443b380b30682 0x5e14580ae802b 0x4ac0f38887013e) (w 0x14d41a680768033 0x1e400082370b2e 0x59400785928003 0x149c092802f0002))) (q (q (w 0x158438c84030c2a 0x1fd423f83410dee 0x6143870b05e6 0xb440c381c903fd) (w 0xcdc02e800f8486 0xa54214401d8a6e 0xfc45e851f1042 0x45c0d082808043)) (q (w 0x111c08087530286 0x16dc08889c9055a 0x1e443c5878d0e92 0xb9a011c79301a2) (w 0x1694122402b86e2 0xdc430c84a08067 0xe656c8a11063e 0x136402280ad0099)))) (q (q (q (w 0x1e0c3c88527027a 0xf620186890f12 0x1061f884f10066 0x10401983f10261) (w 0x600081bc8083 0x7e456c883303d1 0xfc18f819f0676 0x4441088bd0042)) (q (w 0x15f402340218f06 0x5142ff82110c12 0x6c44a380030016 0x100c4168791013a) (w 0x1e0c23380388007 0x67c12f82808017 0x1e1c00580690f0a 0x34403888db0006))) (q (q (w 0x1364079802f0d12 0x1e2c484840307d2 0x4425b87930042 0xf2001c7890f06) (w 0x2424000400b89e2 0xc2bd800b0f16 0x91412987890f22 0xcc1f880110082)) (q (w 0xbf4077819c8003 0xe00880070012 0x4400382fd0339 0x17d42e788148017) (w 0x1d4a010c42f04a2 0x2d43a4861b0b96 0x1e443c287870776 0x84017c4030d2e)))))) (q (q (q (q (q (w 0x8607c84b70112 0x840018089005d 0x914000803307e2 0x86122800101f2) (w 0xe63c881f70f25 0x6044af874702ad 0x15c07782b1073a 0x4419a81230012)) (q (w 0xf652080f905b6 0xf407c809d005d 0x100c30a84b70042 0x914000803307e2) (w 0x11f40db82b4805f 0x23ac0ef897f06ee 0x2b145ed854d05ba 0xe642cc8ac305f2))) (q (q (w 0xbc07c8003004a 0x914008802107e2 0x221a000c0330002 0xe0f3801901da) (w 0xbb42b5806d01c5 0x2b5c271831f0062 0x221c3c380fb06fe 0x5a00cc0d1085e)) (q (w 0xba4096401781da 0x409585ad0043 0x1e3400c8128804b 0x100c34486150f06) (w 0x43b380b30033 0x128c01582bc805f 0x1d243a9881b08d2 0x1e4c09480a901fa)))) (q (q (q (w 0x2cc09587830f22 0x1c6420186890c2a 0x15bc0128001050e 0xae2d18767005e) (w 0x260a009c0130f0d 0x37c08180bb06ea 0x4a420083bb0242 0x1e443c683790f0a)) (q (w 0x100c30a80b30f06 0x1d9c015802f8682 0x5c04f402b8b46 0x40958025110e) (w 0x24411c812c802f 0x1e2c00c87930b6e 0x1ba409587830006 0x2cc0088001050e))) (q (q (w 0x8a00cc02b0ece 0x1e4400b81290152 0x18543b380b30f06 0xa1c38c86e90806) (w 0x6601580190022 0x79c3c3848f0ab9 0x1e0c3c587850e2a 0x1a243b380b3004e)) (q (w 0x401584030d2e 0x1d9c00c802f0032 0x400180168033 0x18cc1b985c88007) (w 0x136c22086d1088e 0xc0c13783b1076a 0xd6428b8acb0072 0x1d2416a8787080e))))) (q (q (q (q (w 0x3442d187910152 0xa1c16986970e16 0x1e0c00187930806 0x12ec00080b30256) (w 0x2ee40c140178a6e 0x1d4c2d187910026 0x100c1a080d50d2e 0x2cc19b878505a6)) (q (w 0x43b38019002e 0x6606e8014802f 0x8e2d58017802e 0x15ac238895503c9) (w 0x3b40d4831f0886 0x12dc3c488870f06 0x40018423004b 0x9417480110046))) (q (q (w 0x8c000812b0006 0x1145b040258022 0x9e3c487830f0a 0x9600b8023004a) (w 0x15ac01a800500b5 0x221c07681a9063e 0x1416a8020800b 0x8c3c4812b0022)) (q (w 0x9c00080250f06 0x28f2002c0170046 0x19200bc0ed072e 0xb8c15183c300ea) (w 0x2b34003812b140a 0xda003c09f110e 0xab42d582870e32 0x168c3c687910312)))) (q (q (q (w 0x1400b83350f16 0x3b40018793159a 0x2a010c001110e 0x12dc00a8251029a) (w 0x444380ed0042 0x108c010c003000a 0x409582e90002 0x12c03d40218042)) (q (w 0xd02011c0ed0002 0x168c2d580138026 0x157c09740258042 0x9e0958107025a) (w 0xeec06a84550b51 0x843c287930ea6 0x7e0008005003e 0xd041bc83fd1579))) (q (q (w 0x843b380b30256 0x9400f8001000a 0xd1406c40258b56 0x984180848b07aa) (w 0x2b2c06880bb0052 0x1a5c3b380150166 0xeec01284030d4a 0x9400c40158002)) (q (w 0x47400a40298b4a 0x1e1401280050b9e 0xa444380fb0042 0x15ec08a40158002) (w 0xa43c880150f26 0xa1c38587890f1a 0x2ac6074015804a 0x1a5c0958abd07fa))))))))) (q (q (q (q (q (w 0x1e1404184030d4a 0x40028015003e 0x27ec00340158042 0xc00b8023065e) (w 0x540028337073a 0x4a001c001110e 0xe2d580030b46 0x25c1d140138032)) (q (w 0x1ec00385c5016e 0xae41ce87090016 0xc00a8337013e 0x14009814d110e) (w 0x23c36240078002 0x95405b809702ae 0x78c182800905fa 0x2615c84b7116e))) (q (q (w 0xfb4108800d0f25 0x243c583eb0bf2 0x19c15c80070f0a 0xd0437b85a50f22) (w 0xc3c48013029a 0xcdc0028887013e 0x4da001c001002a 0x1e1448883bb063e)) (q (w 0x28e422384690616 0x209c01384a7025a 0xcdc1ce80030136 0x1400a80010256) (w 0x1ccc1c1878c8003 0xe3b387830f12 0x2da2002c0011269 0x457440078002)))) (q (q (q (w 0x2ba40c280108013 0x4016400b8002 0x1d9c0058748801b 0x143c8800116d2) (w 0x4e00382448017 0x5625c865104b5 0x87431480db0251 0x12c426081510d9e)) (q (w 0x9b4137860f0d86 0x16441e98aca802f 0x19043ea884d08f2 0x16ec0f58389070a) (w 0x54000801703f6 0x101c008816309a2 0x6c2f540158166 0x543c240178a3e))) (q (q (w 0x1e1c0048789001a 0x143c885cf09e2 0xdb414580170f1a 0x9043b380130002) (w 0x3600987670f0e 0x1844431826d001d 0x1e4400685370682 0x243c48163000a)) (q (w 0x1d9c566805d0022 0xe9c001400d8026 0x4ac00880270b46 0x2c003800d03da) (w 0xe000801306da 0x58c26882350281 0x1e343c4879103fa 0x2c05f80010022))))) (q (q (q (w 0x1d9c07d84f115d2 0x1c00681ed0912 0x2c000801306da 0x58c14b40038006) (w 0x2425a8789012a 0x1e1c2038acb0762 0x184405980050f22 0xc0088341109a)) (q (w 0x41b680ed0ece 0x71c01d40078026 0x9741368211043a 0x1e240b1815f10c6) (w 0x101c56583bd0012 0x2cc00287910f0e 0x441a0884d0c22 0x1c3c287670006))) (q (q (w 0x4009836d0516 0x1e34136801c8007 0x1e240b1811b10c6 0x143c887870012) (w 0x1d9c00883410c22 0x2da400980030f26 0x186c05840038002 0x4122836d0012)) (w 0x45b480030016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h79 h95 h96 h97 h107 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1212,(R u43 Z2226 43),Z3318⟩,⟨(R u65 Z441 65),Z1436,Z2375,Z3680⟩,⟨Z681,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3843⟩,⟨Z970,Z2020,Z2971,Z4062⟩⟩,⟨⟨Z172,Z1264,Z2265,Z3462⟩,⟨(R Z510 u66 66),(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨(R (R u15 (R Z746 u7 7) 15) u47 47),Z1854,Z2782,Z3881⟩,⟨Z1027,Z2052,(R u127 (R u123 Z3045 123) 127),Z4112⟩⟩,⟨⟨Z275,(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3539⟩,⟨Z588,Z1536,(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨(R Z803 u32 32),(R Z1903 u97 97),(R Z2883 u55 55),Z3917⟩,⟨(R Z1071 u81 81),Z2096,(R u123 Z3099 123),Z4156⟩⟩,⟨⟨(R u71 Z382 71),(R u123 Z1376 123),Z2355,Z3593⟩,⟨(R u15 Z634 15),(R u98 Z1739 98),Z2679,Z3809⟩,⟨Z934,(R (R Z1979 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),Z3222,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1224,(R u43 Z2230 43),Z3324⟩,⟨(R u65 Z449 65),Z1447,Z2435,Z3686⟩,⟨Z706,(R u98 Z1826 98),Z2753,Z3854⟩,⟨(R u18 Z983 18),Z2028,(R Z2989 u50 50),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R Z188 u66 66),Z1273,Z2269,Z3467⟩,⟨(R u43 Z522 43),(R Z1498 u125 125),(R (R Z2486 u111 111) u128 128),Z3745⟩,⟨(R (R u15 (R Z750 u7 7) 15) u47 47),Z1868,Z2793,Z3885⟩,⟨Z1043,Z2056,(R u127 (R u123 Z3057 123) 127),Z4128⟩⟩,⟨⟨(R u71 Z329 71),(R u82 Z1325 82),Z2330,Z3547⟩,⟨Z614,(R Z1552 u96 96),(R u123 Z2629 123),Z3787⟩,⟨Z821,(R u34 Z1916 34),Z2901,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u18 Z1077 18),(R (R Z2112 u97 97) u107 107),Z3111,Z4161⟩⟩,⟨⟨Z392,(R Z1388 u95 95),Z2359,Z3613⟩,⟨Z652,(R u43 Z1754 43),Z2692,Z3826⟩,⟨(R Z940 u17 17),(R u71 Z1988 71),(R u123 Z2941 123),Z4038⟩,⟨(R (R Z1153 u7 7) u55 55),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128),(R (R Z1153 u7 7) u55 55)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1235,Z2235,Z3333⟩,⟨Z459,(R Z1469 u61 61),(R Z2456 u47 47),Z3718⟩,⟨Z718,(R u98 Z1836 98),Z2762,Z3861⟩,⟨(R u82 Z999 82),Z2040,Z2997,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u81 81),Z2281,Z3491⟩,⟨(R u43 (R u15 Z530 15) 43),Z1509,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3758⟩,⟨(R u15 Z781 15),Z1881,(R Z2802 u114 114),Z3901⟩,⟨Z1053,Z2064,Z3086,Z4135⟩⟩,⟨⟨(R u71 Z336 71),(R u82 Z1332 82),Z2335,Z3572⟩,⟨Z618,(R u63 Z1571 63),Z2652,Z3794⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R Z2908 u119 119),Z3944⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3194,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1404,Z2364,Z3635⟩,⟨Z664,(R u43 Z1766 43),Z2700,Z3832⟩,⟨Z951,Z2011,(R u123 Z2953 123),Z4045⟩,⟨(R u71 Z1158 71),(R u43 Z2179 43),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1251,Z2243,Z3341⟩,⟨Z488,Z1478,(R Z2460 u47 47),Z3724⟩,⟨Z722,(R u98 Z1840 98),(R Z2776 u50 50),Z3873⟩,⟨(R u82 Z1009 82),Z2045,(R Z3013 u114 114),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3500⟩,⟨Z546,Z1532,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩,⟨Z788,Z1894,Z2870,Z3909⟩,⟨Z1064,Z2074,(R Z3092 u59 59),Z4139⟩⟩,⟨⟨(R (R u71 Z348 71) u79 79),(R Z1364 u59 59),Z2343,Z3579⟩,⟨(R u15 Z630 15),(R u34 Z1723 34),Z2665,Z3803⟩,⟨Z917,(R u98 Z1943 98),Z2912,Z3952⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),(R Z3200 u61 61),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1420 u32 32),Z2369,Z3642⟩,⟨(R Z668 u79 79),(R (R Z1796 u97 97) u107 107),(R (R Z2722 u55 55) u61 61),Z3839⟩,⟨Z962,Z2016,Z2965,(R (R Z4050 u32 32) u96 96)⟩,⟨Z1182,(R (R (R u43 Z2195 43) u47 47) u59 59),(R u63 Z3269 63),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R u43 Z2227 43),Z3319⟩,⟨(R u65 Z443 65),Z1440,Z2377,Z3682⟩,⟨Z700,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3847⟩,⟨(R u18 Z972 18),Z2021,Z2972,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z175,Z1267,Z2266,Z3463⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),(R Z2483 u111 111),Z3738⟩,⟨(R (R u15 Z747 15) u47 47),Z1860,Z2783,Z3882⟩,⟨Z1032,Z2053,(R u127 (R u123 Z3049 123) 127),Z4113⟩⟩,⟨⟨Z287,(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨Z590,Z1545,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨Z814,(R u34 Z1906 34),(R Z2884 u55 55),Z3918⟩,⟨(R Z1072 u81 81),Z2097,(R u123 Z3100 123),Z4157⟩⟩,⟨⟨(R u71 Z384 71),(R u123 Z1377 123),Z2356,Z3594⟩,⟨Z643,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3813⟩,⟨Z935,(R (R (R Z1982 u7 7) u47 47) u55 55),(R (R Z2935 u59 59) u61 61),(R (R Z4019 u32 32) u96 96)⟩,⟨Z1126,(R u98 Z2154 98),Z3223,Z1126⟩⟩⟩,⟨⟨⟨Z88,Z1227,(R u43 Z2231 43),Z3325⟩,⟨(R u65 Z450 65),Z1453,Z2448,Z3688⟩,⟨Z713,(R u98 Z1827 98),Z2755,Z3858⟩,⟨(R u18 Z985 18),Z2031,(R Z2990 u50 50),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R Z2270 u107 107),Z3469⟩,⟨(R u15 Z524 15),(R (R Z1499 u95 95) u125 125),Z2488,Z3747⟩,⟨Z777,Z1872,Z2794,Z3886⟩,⟨(R Z1044 u17 17),Z2057,(R u127 (R u123 Z3062 123) 127),Z4129⟩⟩,⟨⟨(R u71 Z330 71),(R u82 Z1328 82),Z2331,Z3553⟩,⟨Z615,(R u63 Z1566 63),(R u123 Z2635 123),Z3789⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1917 34),Z2904,Z3931⟩,⟨(R u18 Z1081 18),(R (R Z2114 u97 97) u107 107),Z3112,Z4166⟩⟩,⟨⟨Z405,Z1394,Z2361,Z3620⟩,⟨Z653,(R u43 Z1763 43),(R Z2696 u114 114),Z3829⟩,⟨Z948,(R u71 Z1991 71),(R u123 Z2942 123),Z4040⟩,⟨(R (R Z1154 u7 7) u55 55),Z2166,(R (R Z3227 u125 125) u128 128),(R (R Z1154 u7 7) u55 55)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1236,Z2239,Z3335⟩,⟨Z460,(R Z1470 u61 61),(R Z2457 u47 47),Z3719⟩,⟨Z719,(R u98 Z1837 98),Z2767,Z3864⟩,⟨(R u82 Z1000 82),Z2042,Z2998,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1286 u81 81),(R (R Z2297 u47 47) u61 61),Z3493⟩,⟨(R u43 (R u15 Z531 15) 43),Z1510,Z2525,Z3759⟩,⟨(R u15 Z782 15),Z1886,(R Z2804 u114 114),(R (R Z3903 u32 32) u96 96)⟩,⟨Z1057,(R u43 Z2065 43),Z3087,Z4136⟩⟩,⟨⟨(R u71 Z342 71),Z1341,Z2337,Z3574⟩,⟨(R u15 Z621 15),(R u63 (R u15 Z1572 15) 63),Z2655,Z3799⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3196,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1410,Z2365,Z3637⟩,⟨(R Z665 u79 79),(R Z1769 u33 33),Z2706,Z3833⟩,⟨Z952,Z2013,(R u123 Z2954 123),Z4046⟩,⟨(R u71 Z1161 71),(R u43 Z2185 43),(R u63 Z3265 63),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1256 u17 17),Z2249,Z3439⟩,⟨Z497,Z1479,Z2472,Z3726⟩,⟨(R u15 Z725 15),(R u98 Z1841 98),(R Z2778 u50 50),Z3874⟩,⟨(R u82 Z1011 82),Z2046,(R Z3015 u114 114),Z4109⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),Z2311,Z3506⟩,⟨(R (R Z560 u79 79) u107 107),Z1533,Z2594,Z3764⟩,⟨Z790,Z1898,(R Z2880 u55 55),Z3913⟩,⟨Z1065,(R u43 Z2076 43),(R Z3093 u59 59),Z4140⟩⟩,⟨⟨(R (R u71 Z352 71) u79 79),(R Z1366 u59 59),Z2345,Z3582⟩,⟨(R u15 Z631 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3805⟩,⟨Z922,(R u98 Z1948 98),Z2922,Z3955⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),(R Z3201 u61 61),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1423,Z2370,Z3651⟩,⟨Z671,(R (R Z1798 u97 97) u107 107),(R (R Z2724 u55 55) u61 61),Z3840⟩,⟨(R Z964 u81 81),Z2017,Z2966,Z4056⟩,⟨Z1186,(R (R (R u43 Z2196 43) u47 47) u59 59),(R u63 Z3270 63),Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,(R u43 Z2228 43),Z3321⟩,⟨(R u65 Z446 65),(R Z1442 u96 96),Z2380,Z3683⟩,⟨Z703,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3848⟩,⟨(R u18 Z974 18),Z2025,Z2977,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z184,Z1268,Z2267,Z3464⟩,⟨(R u15 Z518 15),(R (R Z1496 u95 95) u125 125),(R (R Z2484 u111 111) u128 128),Z3739⟩,⟨(R (R u15 (R Z748 u7 7) 15) u47 47),Z1866,Z2787,Z3883⟩,⟨Z1038,Z2054,(R u127 (R u123 Z3051 123) 127),Z4124⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨Z612,Z1546,(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨Z816,(R u34 Z1910 34),Z2897,Z3923⟩,⟨(R Z1074 u81 81),Z2109,(R u123 Z3101 123),Z4158⟩⟩,⟨⟨(R u71 Z387 71),(R u123 Z1382 123),Z2357,Z3595⟩,⟨Z650,Z1746,Z2690,Z3816⟩,⟨Z936,(R (R (R Z1983 u7 7) u47 47) u55 55),(R (R Z2938 u59 59) u61 61),Z4034⟩,⟨Z1129,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1229 u96 96),(R u43 Z2232 43),Z3327⟩,⟨(R u65 Z452 65),Z1455,Z2450,Z3691⟩,⟨Z715,(R u98 Z1828 98),Z2756,Z3859⟩,⟨(R u82 Z997 82),Z2033,(R Z2991 u50 50),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z194,Z1277,(R Z2273 u107 107),Z3488⟩,⟨(R u43 (R u15 Z525 15) 43),Z1500,Z2499,Z3749⟩,⟨(R u15 Z778 15),(R Z1877 u33 33),Z2795,Z3895⟩,⟨(R Z1048 u17 17),Z2059,(R u123 (R Z3068 u107 107) 123),Z4131⟩⟩,⟨⟨(R u71 Z332 71),(R u82 Z1329 82),Z2332,Z3559⟩,⟨Z616,(R u63 Z1568 63),(R Z2643 u119 119),Z3791⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),Z3935⟩,⟨(R u18 Z1083 18),Z2117,(R Z3123 u128 128),Z4167⟩⟩,⟨⟨Z406,Z1398,Z2362,Z3632⟩,⟨Z654,(R u43 Z1764 43),(R Z2697 u114 114),Z3830⟩,⟨Z949,(R u71 Z1997 71),Z2948,Z4041⟩,⟨(R (R Z1155 u7 7) u55 55),(R u43 Z2172 43),(R Z3229 u128 128),(R (R Z1155 u7 7) u55 55)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1242,Z2240,Z3337⟩,⟨Z472,(R Z1471 u61 61),(R Z2458 u47 47),Z3721⟩,⟨Z720,(R u98 Z1838 98),Z2768,Z3866⟩,⟨(R u82 Z1007 82),Z2043,Z3003,Z4104⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1288,(R (R Z2299 u47 47) u61 61),Z3495⟩,⟨(R u43 Z532 43),Z1519,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩,⟨(R u15 Z784 15),Z1892,(R Z2805 u114 114),Z3906⟩,⟨Z1058,(R u43 Z2067 43),Z3088,Z4137⟩⟩,⟨⟨(R u71 Z345 71),Z1342,Z2339,Z3575⟩,⟨(R u15 Z622 15),(R u63 (R u15 Z1573 15) 63),Z2656,Z3800⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128),Z3949⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),(R Z3198 u61 61),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1414,Z2367,Z3639⟩,⟨(R Z666 u79 79),Z1778,Z2710,Z3835⟩,⟨Z960,Z2014,Z2958,Z4048⟩,⟨(R u71 Z1167 71),(R (R (R u43 Z2191 43) u47 47) u59 59),(R u63 Z3266 63),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z146,(R Z1260 u17 17),Z2261,Z3445⟩,⟨Z498,Z1481,Z2476,Z3733⟩,⟨(R u15 Z730 15),Z1850,(R Z2779 u50 50),Z3875⟩,⟨Z1021,Z2047,(R Z3016 u114 114),Z4110⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),Z2320,Z3524⟩,⟨(R (R Z564 u79 79) u107 107),Z1534,Z2597,Z3765⟩,⟨Z792,(R Z1900 u97 97),(R Z2881 u55 55),Z3914⟩,⟨Z1069,(R u43 Z2077 43),(R Z3094 u59 59),Z4153⟩⟩,⟨⟨Z353,(R Z1367 u59 59),Z2351,Z3585⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),(R Z2673 u50 50),Z3806⟩,⟨Z924,Z1955,Z2932,Z3956⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3220,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1428,Z2371,Z3665⟩,⟨Z674,Z1799,(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨(R Z966 u81 81),Z2018,Z2968,Z4059⟩,⟨Z1192,Z2223,(R u63 Z3272 63),Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1218,(R u43 Z2229 43),Z3323⟩,⟨(R u65 Z447 65),(R Z1446 u96 96),Z2381,Z3684⟩,⟨Z704,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3849⟩,⟨(R u18 Z981 18),Z2026,Z2978,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z185,Z1271,Z2268,Z3465⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1497 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3741⟩,⟨(R (R u15 (R Z749 u7 7) 15) u47 47),Z1867,Z2788,Z3884⟩,⟨Z1039,Z2055,(R u127 (R u123 Z3055 123) 127),Z4127⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),Z2329,Z3543⟩,⟨Z613,(R Z1547 u96 96),(R u123 Z2628 123),Z3786⟩,⟨Z818,(R u34 Z1911 34),Z2898,Z3924⟩,⟨Z1076,(R (R Z2111 u97 97) u107 107),(R u123 Z3105 123),Z4160⟩⟩,⟨⟨Z391,(R u123 Z1383 123),Z2358,Z3596⟩,⟨Z651,(R u43 Z1751 43),Z2691,Z3823⟩,⟨Z937,(R (R (R Z1984 u7 7) u47 47) u55 55),(R u123 Z2940 123),(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z1151 u55 55),(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128),(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1234 u96 96),(R u43 Z2233 43),Z3328⟩,⟨Z455,Z1464,Z2453,Z3716⟩,⟨Z717,(R u98 Z1829 98),Z2761,Z3860⟩,⟨(R u82 Z998 82),Z2039,Z2992,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1280,Z2276,Z3489⟩,⟨(R u15 Z529 15),Z1507,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3756⟩,⟨(R u15 Z779 15),Z1880,(R Z2800 u114 114),Z3896⟩,⟨Z1051,Z2060,Z3071,Z4132⟩⟩,⟨⟨(R u71 Z333 71),(R u82 Z1331 82),Z2333,Z3561⟩,⟨Z617,(R u63 (R u15 Z1569 15) 63),Z2647,Z3792⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z3937⟩,⟨(R u18 Z1087 18),(R u34 Z2119 34),Z3177,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1403,Z2363,Z3633⟩,⟨Z663,Z1765,(R Z2699 u114 114),Z3831⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),(R u123 Z2952 123),Z4044⟩,⟨Z1156,(R u43 Z2174 43),(R u63 Z3236 63),Z1156⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1248,Z2242,Z3339⟩,⟨Z486,(R Z1473 u61 61),(R Z2459 u47 47),Z3722⟩,⟨Z721,(R u98 Z1839 98),Z2773,Z3868⟩,⟨(R u82 Z1008 82),Z2044,Z3004,Z4105⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3496⟩,⟨Z541,Z1520,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u15 Z786 15),Z1893,Z2859,Z3908⟩,⟨Z1063,Z2070,Z3090,Z4138⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),(R Z1363 u59 59),Z2341,Z3577⟩,⟨Z628,(R u34 Z1719 34),Z2664,Z3801⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),(R Z2911 u128 128),Z3951⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),(R Z3199 u61 61),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1415 u32 32),Z2368,Z3641⟩,⟨(R Z667 u79 79),(R (R Z1794 u97 97) u107 107),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z961,Z2015,(R Z2963 u125 125),Z4049⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R u43 Z2193 43) u47 47) u59 59),(R u63 Z3267 63),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z159,Z1262,Z2262,Z3460⟩,⟨(R Z509 u66 66),Z1490,Z2479,Z3735⟩,⟨(R u15 Z736 15),Z1852,Z2781,Z3880⟩,⟨Z1023,Z2051,(R Z3017 u114 114),Z4111⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨Z565,Z1535,(R (R Z2615 u55 55) u59 59),Z3771⟩,⟨Z795,(R Z1901 u97 97),(R Z2882 u55 55),Z3916⟩,⟨(R Z1070 u81 81),(R u43 Z2080 43),(R Z3096 u59 59),Z4154⟩⟩,⟨⟨Z373,(R u123 Z1371 123),Z2354,Z3591⟩,⟨(R u15 Z633 15),(R u98 Z1736 98),Z2678,Z3808⟩,⟨Z926,Z1958,(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3221,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1430,Z2374,Z3670⟩,⟨Z675,(R u34 Z1800 34),Z2736,Z3842⟩,⟨(R Z967 u81 81),Z2019,Z2969,Z4060⟩,⟨(R Z1208 u32 32),(R u43 Z2224 43),Z3317,(R Z1208 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
