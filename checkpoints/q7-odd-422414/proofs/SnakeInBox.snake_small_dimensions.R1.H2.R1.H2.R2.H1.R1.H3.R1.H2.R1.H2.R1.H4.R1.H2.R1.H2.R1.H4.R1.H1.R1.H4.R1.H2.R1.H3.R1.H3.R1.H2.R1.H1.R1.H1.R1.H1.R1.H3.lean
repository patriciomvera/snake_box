import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369207836) (lf 155655) (lf 155655)) (lf 1384611) (lf 129207314800843) (lf 16175145137)) (node (node (lf 43432789794823) (lf 133052584837166) (lf 43432789794823) (lf 43432789794823)) (lf 4094042157) (lf 120410953392339) (lf 3187075)) (node (node (lf 47830836371475) (lf 15369715802) (lf 47830836371475) (lf 47830836371475)) (lf 4094074901) (lf 53332555817037) (lf 3506491)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 13208337187768711561254) (lf 3309941))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 14832771277) (lf 112434676543674628493180980)) (node (node (lf 113810124955783) (lf 138550679928886) (lf 113810124955783) (lf 113810124955783)) (lf 1360113478899417102) (lf 14832804051) (lf 3162383)) (node (node (lf 17044376608779) (lf 1876070) (lf 17044376608779) (lf 17044376608779)) (lf 12349530290) (lf 123709890977949) (lf 3211591)) (node (lf 87971601793166) (lf 175925887369248) (lf 1630362445917470794) (lf 86871082516496))) (node (node (node (lf 1812062219) (lf 13825761358) (lf 1812062219) (lf 1812062219)) (lf 11879653513) (lf 1712209) (lf 991287)) (node (node (lf 7674638247921714299016) (lf 14630469699) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703085) (lf 15101255881) (lf 3473695)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 9298167940976811278492) (lf 3473755)) (node (lf 2214830097) (lf 56630151028807) (lf 68726792478765) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 96218878664843) (lf 132506252353743) (lf 136905574121656)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 1794139) (lf 3359023)) (node (lf 1286173) (lf 846779546229620890) (lf 133056209641634) (lf 3309929)) (node (lf 123705863905425) (lf 14027399305) (lf 9298226494919463764140) (lf 10201382936)))) (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 981897982156300426) (lf 64329148424243)) (node (node (lf 96216999387275) (lf 12214362166) (lf 96216999387275) (lf 96216999387275)) (lf 12684992683) (lf 120410953375891) (lf 3293443)) (node (node (lf 1253401) (lf 133055537627226) (lf 1253401) (lf 1253401)) (lf 12685090997) (lf 68725718605901) (lf 3375425)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 11208351879) (lf 128653464518686) (lf 11208351879) (lf 11208351879)) (lf 819750800968704162) (lf 14832738445) (lf 139104664576213)) (node (node (lf 7600842263877932630150) (lf 119859250413626) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96218744414351) (lf 1745045) (lf 3375385)) (node (node (lf 50031738724379) (lf 16108003440) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 121510733389981) (lf 3359055)) (node (lf 18144022470681) (lf 680003) (lf 15906726115) (lf 102264245534736))) (node (node (node (lf 5033385995) (lf 14631067738) (lf 5033385995) (lf 5033385995)) (lf 8560118009301034123400) (lf 62127843434569) (lf 843863)) (node (node (lf 1812111379) (lf 15704342595) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 14430052505) (lf 3195173)) (node (node (lf 120409073885339) (lf 133057014022256) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628740264) (lf 193520556802128) (lf 3318163)) (node (lf 53328528744465) (lf 118211393167559) (lf 110016824868412175078228012) (lf 10200834072))) (node (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 129205167055019) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 133603213631667) (lf 1558296054712582170) (lf 3506479)) (node (lf 85837127537679366701088780) (lf 102816283967642) (lf 893029) (lf 3506539)) (node (lf 1008894837687255184) (lf 1663051) (lf 1974447) (lf 136349643374616)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 5436448843) (lf 133605898215603)) (node (node (lf 113809185431687) (lf 123157516910646) (lf 113809185431687) (lf 113809185431687)) (lf 15906250925) (lf 1089988771796639890) (lf 3514795)) (node (node (lf 10330428900450345582600) (lf 15369764960) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16443220149) (lf 68725987057741) (lf 3506497)) (node (lf 1288047087694594070) (lf 1135011022429913260) (lf 136905372803241) (lf 3391869))) (node (node (node (lf 9740205152083120300038) (lf 138549069316126) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825541159) (lf 44535523139599) (lf 139104664330421)) (node (node (lf 82209907429036952849072140) (lf 12483084346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 792729753094504590) (lf 5839151127) (lf 3277083)) (node (node (lf 50029859659787) (lf 16644874360) (lf 50029859659787) (lf 50029859659787)) (lf 8120639541) (lf 139103322218701) (lf 3342673)) (node (lf 18144022437905) (lf 1745097) (lf 130307900137643) (lf 119856431841296))) (node (node (node (lf 11476787339) (lf 1876131) (lf 11476787339) (lf 11476787339)) (lf 58827831877675) (lf 62128917192781) (lf 8121131113)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328744) (lf 16711852185) (lf 3326245)) (node (node (lf 120407194820747) (lf 138554706460786) (lf 120407194820747) (lf 120407194820747)) (lf 1414163272303001642) (lf 15101305041) (lf 3473761)) (node (lf 88521357631633) (lf 113263121064070) (lf 139104127639757) (lf 102264782405656))) (node (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (lf 8633859947400709554314) (lf 132506252353681) (lf 139104127525053)) (node (node (lf 99516339658901) (lf 14362132566) (lf 99516339658901) (lf 99516339658901)) (lf 8929061900174174208146) (lf 120410684874907) (lf 3277107)) (node (lf 86322065875085) (lf 4094124061) (lf 1941733) (lf 3285391)) (node (lf 811043) (lf 99739700883462732043010058) (lf 131957100495022) (lf 95667980976156)))) (node (node (node (node (lf 1543626759) (lf 10603749406) (lf 1543626759) (lf 1543626759)) (lf 56628540203047) (lf 14027432139) (lf 133605831098546)) (node (node (lf 96217938911371) (lf 128655075131446) (lf 96217938911371) (lf 96217938911371)) (lf 8707709976289488486540) (lf 7852433491) (lf 3211529)) (node (node (lf 12416393353) (lf 133055940280416) (lf 12416393353) (lf 12416393353)) (lf 3825655831) (lf 105180088500219139439820828) (lf 3195205)) (node (lf 88521357615247) (lf 4094107697) (lf 1925227) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 1504246261309030414) (lf 9298276040562678857908)) (node (node (lf 114910844559497) (lf 136351925076026) (lf 114910844559497) (lf 114910844559497)) (lf 62125695688745) (lf 14430126278) (lf 3522845)) (node (node (lf 87421711769747) (lf 16107044966) (lf 87421711769747) (lf 87421711769747)) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3424599)) (node (lf 53328528793617) (lf 1876181) (lf 1941613) (lf 9664512016))) (node (node (node (lf 13624500363) (lf 15704809578) (lf 13624500363) (lf 13624500363)) (lf 90067113590792198824411146) (lf 123709085573325) (lf 16712114409)) (node (node (lf 10403094675) (lf 13825253454) (lf 10403094675) (lf 10403094675)) (lf 63225878437907) (lf 16711753881) (lf 3326247)) (node (lf 6862900449933387776138) (lf 103916399648939) (lf 1859683) (lf 3162467)) (node (lf 123705863954577) (lf 7047094345) (lf 139104396091565) (lf 119856968712216))) (node (node (node (lf 43433863553039) (lf 15369355310) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 1728595) (lf 139104060407996)) (node (node (lf 17044108140563) (lf 136353804124246) (lf 17044108140563) (lf 17044108140563)) (lf 3557187605) (lf 120960977551514) (lf 3211577)) (node (lf 121508719730843) (lf 8389107765) (lf 7047274535) (lf 3482023)) (node (lf 1859747) (lf 113813212455051) (lf 1657386792527724592) (lf 113260167282716))))) (node (node (node (node (node (lf 548871) (lf 10469818396) (lf 548871) (lf 548871)) (lf 1417379) (lf 120410416439435) (lf 1085497268139327664)) (node (node (lf 43433863667727) (lf 136351119769646) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 133605092925651) (lf 3195139)) (node (node (lf 47830836371463) (lf 14630568026) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 68725987057755) (lf 3522875)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 1908841) (lf 3342709))) (node (node (node (lf 9597689991) (lf 10604027934) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 15906513101) (lf 139104933028083)) (node (node (lf 113811198697607) (lf 12482797626) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899384334) (lf 16443416787) (lf 3457297)) (node (node (lf 32437673631771) (lf 15704342629) (lf 32437673631771) (lf 32437673631771)) (lf 101167352135846) (lf 139103053766869) (lf 3375433)) (node (lf 10738720910) (lf 175925618933792) (lf 1630362445917470762) (lf 10939924496))) (node (node (node (lf 2885804043) (lf 14362001443) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 53331750412365) (lf 942183)) (node (node (lf 7674638256168252850316) (lf 15033172035) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703081) (lf 16711950551) (lf 3490079)) (node (node (lf 120407060603027) (lf 133056611369066) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 9298154428528259072156) (lf 3490139)) (node (lf 53328528777233) (lf 47834057990151) (lf 68727060930637) (lf 138548129792016))) (node (node (node (lf 95117487743115) (lf 16643981347) (lf 95117487743115) (lf 95117487743115)) (lf 102815948431499) (lf 123709085573265) (lf 2072701)) (node (node (lf 945853788618653843) (lf 133054732320846) (lf 945853788618653843) (lf 945853788618653843)) (lf 133602945179827) (lf 51133398212635) (lf 3408175)) (node (lf 51129237069837) (lf 103366643826858) (lf 1876069) (lf 3359083)) (node (lf 1008894837821505688) (lf 1908937) (lf 9298240007367613317292) (lf 128653061865496)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 1876137) (lf 1053955576194228362) (lf 7718330451)) (node (node (lf 113809185431691) (lf 113261912113206) (lf 113809185431691) (lf 113809185431691)) (lf 11611234445) (lf 133605092909203) (lf 3326211)) (node (node (lf 31337759285257) (lf 136354072559706) (lf 31337759285257) (lf 31337759285257)) (lf 12416622741) (lf 68725718605853) (lf 3408193)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (lf 783718705347707014) (lf 15906480269) (lf 139104664576181)) (node (node (lf 7600842271574581174410) (lf 123157785346106) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11745452199) (lf 16443482325) (lf 3424537)) (node (node (lf 32437673615379) (lf 16241279077) (lf 32437673615379) (lf 32437673615379)) (lf 3825655833) (lf 139103053766813) (lf 3408207)) (node (lf 18144022470673) (lf 811075) (lf 15906726091) (lf 9664225296))) (node (node (node (lf 9597722763) (lf 15033172003) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 62128917192783) (lf 843831)) (node (node (lf 3422724115) (lf 16107044931) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 16711868569) (lf 3227941)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424494424216) (lf 193520556802080) (lf 3375457)) (node (lf 6509830169) (lf 118210990497927) (lf 110016824881924623227781164) (lf 10939990040))) (node (node (node (lf 112711552868493) (lf 100067235512366) (lf 112711552868493) (lf 112711552868493)) (lf 129204361715851) (lf 132506252353737) (lf 1711436585662906428)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 133602945163411) (lf 1558295504352788506) (lf 3522863)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 958565) (lf 3539307)) (node (lf 319523) (lf 50033081294923) (lf 1925327) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 95668115193886) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 6241755211) (lf 134156727894226)) (node (node (lf 96217938927759) (lf 12214640694) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 1089990970819895442) (lf 3547567)) (node (node (lf 10805780629) (lf 15033221216) (lf 10805780629) (lf 10805780629)) (lf 1499191) (lf 53332555702301) (lf 3522881)) (node (lf 1288047087694594062) (lf 1135011022429913244) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (lf 7046766631) (lf 43435743043599) (lf 9298276040563618513076)) (node (node (lf 114908697059469) (lf 128655343566906) (lf 114908697059469) (lf 114908697059469)) (lf 1450033) (lf 5839052823) (lf 3375389)) (node (node (lf 50031738740763) (lf 16912449637) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 123709890863261) (lf 3277139)) (node (lf 2214846489) (lf 1876169) (lf 15772442795) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 835619) (lf 13624270987) (lf 13624270987)) (lf 32438747488267) (lf 62128917192777) (lf 8121131065)) (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 1080961229026328720) (lf 16711950537) (lf 3162407)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272303001626) (lf 15101304993) (lf 3490145)) (node (lf 123705863954589) (lf 117661167575174) (lf 139104127639725) (lf 10201096216))) (node (node (node (lf 43431850270727) (lf 117659421818926) (lf 43431850270727) (lf 43431850270727)) (lf 8633913990596238000266) (lf 8855446076609906966728) (lf 139104597410012)) (node (node (lf 117108525703317) (lf 128657222615126) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 120960977617098) (lf 3309875)) (node (lf 103914386186389) (lf 8389107771) (lf 2007269) (lf 3375473)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 1974385) (lf 100066027552796)))) (node (node (node (node (lf 2617368583) (lf 113260301500446) (lf 2617368583) (lf 2617368583)) (lf 56628003266567) (lf 14832738507) (lf 2007157)) (node (node (lf 113810124955787) (lf 131953610063926) (lf 113810124955787) (lf 113810124955787)) (lf 1433647) (lf 7852499029) (lf 3293449)) (node (node (lf 828750302635262088) (lf 136354475212896) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437233557518980268054) (lf 123709890978005) (lf 3227973)) (node (lf 87971601793166) (lf 4094042145) (lf 59930565173291) (lf 3383707))) (node (node (node (lf 900812294652502150) (lf 12483584058) (lf 900812294652502150) (lf 900812294652502150)) (lf 11342766217) (lf 1504245711217672206) (lf 991347)) (node (node (lf 114910844690577) (lf 138550948364346) (lf 114910844690577) (lf 114910844690577)) (lf 3288719377) (lf 15101255893) (lf 3359007)) (node (node (lf 87421711769739) (lf 16241279078) (lf 87421711769739) (lf 87421711769739)) (lf 101717107974297) (lf 9298167940976811344076) (lf 3539287)) (node (lf 6509830175) (lf 125358554317000) (lf 68727060930667) (lf 128652524994576))) (node (node (node (lf 7453250302387237781643) (lf 16107044899) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 90068884478223274941366282) (lf 114912858316945) (lf 136905641238713)) (node (node (lf 14161191059) (lf 15369617486) (lf 14161191059) (lf 14161191059)) (lf 92487031301390908245950482) (lf 1008923978503880856) (lf 3162411)) (node (lf 8043492070650799079562) (lf 103916399648923) (lf 63229100089443) (lf 3359079)) (node (lf 88521223381137) (lf 12101532530700077023240) (lf 132507057627309) (lf 123155503644696))) (node (node (node (lf 25840603750411) (lf 11677777966) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 50033483997203) (lf 1139544861982818492)) (node (node (lf 17044108140551) (lf 138552827412566) (lf 17044108140551) (lf 17044108140551)) (lf 7852171315) (lf 120410617757850) (lf 3359035)) (node (lf 103914654638229) (lf 8389107757) (lf 6913024071) (lf 3506545)) (node (lf 368681) (lf 129207314784459) (lf 1657386792259289136) (lf 117658213859356))))) (node (node (node (node (node (lf 155659) (lf 128653330300956) (lf 155659) (lf 155659)) (lf 1482915) (lf 129207314768011) (lf 1990771)) (node (node (lf 81605370723237347941498886) (lf 138550143057966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315365933) (lf 133605361361107) (lf 3227907)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 53332555816989) (lf 3277117)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 11208302727) (lf 15369224222) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 14027432077) (lf 136905641320661)) (node (node (lf 113811198828687) (lf 113262180548666) (lf 113811198828687) (lf 113811198828687)) (lf 1360112928808026126) (lf 1810645) (lf 3490065)) (node (node (lf 50029859676187) (lf 15705350250) (lf 50029859676187) (lf 50029859676187)) (lf 12349530278) (lf 121510733455517) (lf 3162443)) (node (lf 10671571086) (lf 581699) (lf 1630362445917274154) (lf 95667175669776))) (node (node (node (lf 5033287691) (lf 14362632278) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 62127843434573) (lf 942167)) (node (node (lf 7674638256168252850312) (lf 1876035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703057) (lf 15101255833) (lf 3522847)) (node (node (lf 102814874558603) (lf 136355146301546) (lf 102814874558603) (lf 102814874558603)) (lf 136901614182553) (lf 9298167940976408625308) (lf 3539291)) (node (lf 6509830173) (lf 56630151012359) (lf 68727060930605) (lf 85772107743256))) (node (node (node (lf 112709673787531) (lf 16644333688) (lf 112709673787531) (lf 112709673787531)) (lf 129205167038635) (lf 132506252353741) (lf 68726792364093)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 133603213615283) (lf 1558296054712647754) (lf 3440943)) (node (lf 51131384569883) (lf 103366643826842) (lf 827491) (lf 3391851)) (node (lf 1008894837821505680) (lf 1646729) (lf 1974507) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 1053962173263995018) (lf 7718199347)) (node (node (lf 87420906365063) (lf 117659958689846) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 133605361344659) (lf 3350935)) (node (node (lf 10330320810210796666888) (lf 138553095848026) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16443187381) (lf 68725987057749) (lf 3440961)) (node (lf 1302559) (lf 139100905906333) (lf 108807751456828358694338600) (lf 3219847))) (node (node (node (lf 13356032135) (lf 133051511095326) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 8707854109071898132620) (lf 139104933028053)) (node (node (lf 7600842271574514024582) (lf 12483076154) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11745452175) (lf 14832803989) (lf 3522841)) (node (node (lf 50029859659795) (lf 16242221170) (lf 50029859659795) (lf 50029859659795)) (lf 8120639543) (lf 139103322218709) (lf 3457359)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 15906726059) (lf 113259361976336))) (node (node (node (lf 10403029131) (lf 15033720928) (lf 10403029131) (lf 10403029131)) (lf 32438747504683) (lf 53331750412305) (lf 712759)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 16711950549) (lf 3260709)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 1585320401323032608) (lf 3408225)) (node (lf 6509830161) (lf 118211393151111) (lf 139104396091627) (lf 95667712540696))) (node (node (node (lf 112711552966797) (lf 102266258800686) (lf 112711552966797) (lf 112711552966797)) (lf 129205167022219) (lf 123709085524113) (lf 1711436585126035516)) (node (node (lf 46732801155093) (lf 14362124374) (lf 46732801155093) (lf 46732801155093)) (lf 133603213598867) (lf 121510733439179) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 4094124085) (lf 1876195) (lf 3244397)) (node (lf 352291) (lf 58829979639883) (lf 1925295) (lf 86871887822876)))) (node (node (node (node (lf 89070240874630) (lf 100066161770526) (lf 89070240874630) (lf 89070240874630)) (lf 1368103) (lf 6241787981) (lf 134156727894194)) (node (node (lf 113810124972175) (lf 15369420854) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 1744981) (lf 3383707)) (node (node (lf 12416393365) (lf 128657893703776) (lf 12416393365) (lf 12416393365)) (lf 3825655859) (lf 68725987057693) (lf 3547567)) (node (lf 1288047087694561294) (lf 1135011022429847708) (lf 1080992018976014504) (lf 3473789))) (node (node (node (lf 92918464454791) (lf 12214255651) (lf 92918464454791) (lf 92918464454791)) (lf 3825606697) (lf 1504246261309063238) (lf 9150688575524852891828)) (node (node (lf 97316510998665) (lf 131953878499386) (lf 97316510998665) (lf 97316510998665)) (lf 3288719405) (lf 1540278906820018198) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 16913309820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 8120639529) (lf 139103322218653) (lf 3342675)) (node (lf 53328528793625) (lf 1745101) (lf 15772246187) (lf 9664503824))) (node (node (node (lf 11476885643) (lf 1335398) (lf 11476885643) (lf 11476885643)) (lf 58827831894059) (lf 62128917192721) (lf 8121032761)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 1080961229026295952) (lf 15101141145) (lf 3211559)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 15101206689) (lf 3514795)) (node (lf 88521357598865) (lf 7047028807) (lf 130307900154029) (lf 113259898847256))) (node (node (node (lf 25840603766799) (lf 119858445107246) (lf 25840603766799) (lf 25840603766799)) (lf 8633913991695749628042) (lf 8855378520966094717072) (lf 139104597409980)) (node (node (lf 954862087250813074) (lf 131955757547606) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 990912328639266970) (lf 3326259)) (node (lf 103914386186381) (lf 68723570860061) (lf 7047274595) (lf 3408241)) (node (lf 1400995) (lf 99740291233316286277107722) (lf 1657386792527921232) (lf 102265050841116)))) (node (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 88858040197222780681601030) (lf 15906480331) (lf 68727597867123)) (node (node (lf 113811198697611) (lf 133053121708086) (lf 113811198697611) (lf 113811198697611)) (lf 26941189349391) (lf 7852433429) (lf 3195149)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 101717107957927) (lf 123709890977997) (lf 3293509)) (node (lf 87971601793166) (lf 175925887434800) (lf 59930564976683) (lf 83572547584016))) (node (node (node (lf 900812294652559497) (lf 1335363) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749927) (lf 14027448523) (lf 991335)) (node (node (lf 6493974569610265067656) (lf 13825065027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703087) (lf 16711868629) (lf 3408159)) (node (node (lf 102815008792731) (lf 16643981414) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 8265136760400524181660) (lf 3359067)) (node (lf 2214830105) (lf 1630279) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 9887797121270329483274) (lf 16107462768) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 90068884532266470469812234) (lf 123709085573321) (lf 16712114361)) (node (node (lf 12013756563) (lf 13825261646) (lf 12013756563) (lf 12013756563)) (lf 92487031319405306755432466) (lf 1117010369560772760) (lf 3244331)) (node (lf 8043618171440365453450) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3178857)) (node (lf 123705863938201) (lf 1646791) (lf 139104127393965) (lf 10201374744))) (node (node (node (lf 43432789794827) (lf 128654538260526) (lf 43432789794827) (lf 43432789794827)) (lf 3020251149) (lf 50033618214931) (lf 1139544861982818492)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 4094107701) (lf 1810525) (lf 3391803)) (node (lf 103914654638221) (lf 8389107741) (lf 6913024039) (lf 3539313)) (node (lf 434217) (lf 120410282221707) (lf 16175177961) (lf 119857237147676))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 1053962173398221003) (lf 7852679219)) (node (node (lf 87420906365067) (lf 102266795671606) (lf 87420906365067) (lf 87420906365067)) (lf 11879686315) (lf 133605361377491) (lf 3260675)) (node (node (lf 84023517546404981246148614) (lf 131956025983066) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443154611) (lf 68725718605909) (lf 3350935)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 13355786375) (lf 10604036126) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 15906611405) (lf 136905641320629)) (node (node (lf 7600770206283894702214) (lf 117660227125306) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879702699) (lf 2007253) (lf 3277079)) (node (node (lf 50029725442067) (lf 16107044965) (lf 50029725442067) (lf 50029725442067)) (lf 12282380454) (lf 139103053766861) (lf 3342667)) (node (lf 1318945) (lf 614467) (lf 1630361895557480490) (lf 100065222246416))) (node (node (node (lf 2885902347) (lf 14630469667) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 53331750412361) (lf 942135)) (node (node (lf 7674638256168252833928) (lf 835651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526737) (lf 16711868617) (lf 3178789)) (node (node (lf 120407060603019) (lf 138554169589866) (lf 120407060603019) (lf 120407060603019)) (lf 833265998702641304) (lf 1843297) (lf 3244381)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 86871619387416))) (node (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649227) (lf 123709085556881) (lf 1711436585663037532)) (node (node (lf 46730922074131) (lf 138552290541646) (lf 46730922074131) (lf 46730922074131)) (lf 102816619585683) (lf 1558296054712647706) (lf 3457327)) (node (lf 51131384569877) (lf 103366643761306) (lf 860261) (lf 3457387)) (node (lf 1008894837821472912) (lf 15638012041) (lf 1974479) (lf 133051108442136)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 1679437) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 119858981978166) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 981902380739747986) (lf 3482023)) (node (node (lf 10330428900450345598996) (lf 15033213024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12685058197) (lf 53332555767837) (lf 3473729)) (node (lf 17044242358287) (lf 851282596235411612) (lf 136905372803273) (lf 3375485))) (node (node (node (lf 891803995215036551) (lf 136350046027806) (lf 891803995215036551) (lf 891803995215036551)) (lf 3288670247) (lf 1695823) (lf 139104933028021)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 1761367) (lf 3244315)) (node (node (lf 32437673615371) (lf 16643981413) (lf 32437673615371) (lf 32437673615371)) (lf 3825639449) (lf 123709890928797) (lf 3490127)) (node (lf 53328528793629) (lf 1679561) (lf 130307900334251) (lf 117657408552976))) (node (node (node (lf 10403045515) (lf 1335397) (lf 10403045515) (lf 10403045515)) (lf 58827026571307) (lf 62127843434513) (lf 2039929)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 15101239449) (lf 3309861)) (node (node (lf 102815008776331) (lf 136355683172466) (lf 102815008776331) (lf 102815008776331)) (lf 33539064422427) (lf 193520556703776) (lf 3440993)) (node (lf 88521357631641) (lf 117661570236615) (lf 132507057873101) (lf 100065759117336))) (node (node (node (lf 918828891648401546) (lf 11677491246) (lf 918828891648401546) (lf 918828891648401546)) (lf 6862972516324592599178) (lf 132505178546321) (lf 139104664395965)) (node (node (lf 86321931657363) (lf 15369683030) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 121510733439131) (lf 3195187)) (node (lf 121506840682651) (lf 4094124077) (lf 1908965) (lf 3342701)) (node (lf 417827) (lf 50033081278475) (lf 1695919) (lf 10940022812)))) (node (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 7315529805) (lf 134156727763122)) (node (node (lf 113811198713999) (lf 12214648886) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 6241820755) (lf 3178761)) (node (node (lf 12416458905) (lf 131956428636256) (lf 12416458905) (lf 12416458905)) (lf 3825655847) (lf 68725718556701) (lf 3178821)) (node (lf 1288046537603203086) (lf 1135011022027194524) (lf 1117020815994978472) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 1504246261309063182) (lf 9298262528114529304756)) (node (node (lf 114910844559501) (lf 133053390143546) (lf 114910844559501) (lf 114910844559501)) (lf 3288719401) (lf 14430134471) (lf 3490077)) (node (node (lf 85232590957988797898440714) (lf 15704342630) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 8120639513) (lf 139103053717661) (lf 3359063)) (node (lf 2214846481) (lf 1876173) (lf 1062978719843958954) (lf 15369109520))) (node (node (node (lf 13624369291) (lf 15704342563) (lf 13624369291) (lf 13624369291)) (lf 58827026554891) (lf 101553310987325458780586000) (lf 1693419988130267192)) (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 16711950489) (lf 3309863)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 123709823778976) (lf 3539297)) (node (lf 123705863954585) (lf 4899528713) (lf 139104396091597) (lf 117657945423896))) (node (node (node (lf 43432789811215) (lf 123156980039726) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 8855446076609906933904) (lf 139104597278908)) (node (node (lf 954862087519273109) (lf 133055269191766) (lf 954862087519273109) (lf 954862087519273109)) (lf 4094074931) (lf 120960977617050) (lf 3359031)) (node (lf 121506572230797) (lf 4094074909) (lf 7047274567) (lf 3457393)) (node (lf 1466531) (lf 120410416455883) (lf 1657386792527921200) (lf 10469531676)))) (node (node (node (node (lf 4764917767) (lf 119857371365406) (lf 4764917767) (lf 4764917767)) (lf 88859811120682653817520134) (lf 13758980237) (lf 112434528969722038816768052)) (node (node (lf 96217938911367) (lf 136351656640566) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417126) (lf 1745107) (lf 3244301)) (node (node (lf 17044376608787) (lf 835685) (lf 17044376608787) (lf 17044376608787)) (lf 101167352135846) (lf 139103322218715) (lf 3342661)) (node (lf 10738720922) (lf 175925887434784) (lf 58830516477995) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 13825064995) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 936862535504150670) (lf 991319)) (node (node (lf 7674566190327676371080) (lf 14362001475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688721) (lf 14430150809) (lf 3440927)) (node (node (lf 120407194837147) (lf 16912449638) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 9298167940976811344028) (lf 3391835)) (node (lf 53328528777241) (lf 47834058006599) (lf 62129722712109) (lf 133050571571216))) (node (node (node (lf 9887797121271134789642) (lf 16241279011) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102816082665643) (lf 114912858284177) (lf 16712016057)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 1117015867118911640) (lf 3309867)) (node (lf 8043618172539877081226) (lf 102816351084699) (lf 128658163130530) (lf 3211625)) (node (lf 123705863938193) (lf 1712329) (lf 8855504637150434525356) (lf 15369175064))) (node (node (node (lf 25840603750407) (lf 131953073193006) (lf 25840603750407) (lf 25840603750407)) (lf 7315234859) (lf 102158438002440724053245970) (lf 3162371)) (node (node (lf 47830836387863) (lf 14630559834) (lf 47830836387863) (lf 47830836387863)) (lf 7852204085) (lf 53332555817045) (lf 3473723)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 6912794663) (lf 3178869)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 16175145169) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255616282bd0f49 0x24e24abc44b0869 0x256e4a589598c7a 0x23e24aec3df0775) (w 0x25542fd495f8c92 0x258e325889e92c3 0x1aea3adc79b0eb5 0x259638486bb8f36)) (q (w 0x1e6c38449678322 0x25ae4b283a092d3 0x1f824b6c1330321 0x18f448d496f8c7a) (w 0x1a4c38949719226 0xe8c348871092e7 0x1e243c349758d86 0x25de09988aa8f0f))) (q (q (w 0xeea4bcc3df09bd 0x1e6c370497b8992 0x25fe0dd854e92fb 0x260648181331161) (w 0x6544c1c6bb0e95 0x258e31e8962930b 0x225a4c3c63d1295 0x258e4b1893d0c82)) (q (w 0x1ee237dc79b0df5 0x1e824c4c93908aa 0x1b3a4c5c82b08aa 0xeb40ff871d0e92) (w 0x263e11c8320931b 0x1b824c8c63d1225 0x1004279499392d2 0x265e1948320932b)))) (q (q (q (w 0x24da4ccc41912b9 0x1e6c3b9499b8c7a 0x116c22f83ba933b 0x1b1634986c4933f) (w 0x172436587850ed9 0x1d5435245c983fe 0x26864be87728d4b 0x201a4d1c2bd0745)) (q (w 0x1b024d2c9070a0a 0x201a4d3c6e70ef2 0x18f445c49a986e2 0x18fc4a549ab9162) (w 0x26be10a8326935b 0x153a4d8c6491161 0x23c24d9c4550392 0x24f24dac63d0c7e))) (q (q (w 0x64a4afc9b512be 0x26e60dd89b78266 0x26ee31f864d113d 0x26ec47c86411119) (w 0x25862c2896091f3 0x205c4ddc2550541 0x6dc3d949bd9026 0xbb400a49bf8376)) (q (w 0x7640d149c183ee 0x271631e89029387 0x1b1c376c78b0dd9 0xe724e3c1ff05b6) (w 0xc3431c49c986e6 0x2736012803a9397 0x6524e7c9a70325 0xbba4e8c1b501fa))))) (q (q (q (q (w 0xa3433a49d38606 0x1bec38449d58512 0xdcc1cf835113af 0x1b9c15149d98376) (w 0x276e0ca86c10d1e 0x13dc2ab849f1331 0x1e1438d49dd89f2 0x146628c83ad0e8e)) (q (w 0x6523a3c6230c2d 0x1d324efc3a112ca 0x204a4f0c7910f26 0x211400a49e3833e) (w 0x279e3aa875293cb 0x27ae2a689e98e22 0x1de439649ed8742 0x1a5437082a28e5b))) (q (q (w 0x27be1d086e18e12 0x27c634a87290871 0x1d5439749f38e96 0xa8c21c872f8dd2) (w 0x20bc320881493eb 0x27e64c1854c93ef 0x27ee3c887930e15 0x1d4c34887110741)) (q (w 0x27fe3cd873c93fb 0x1a443804a018e96 0x1bf63c986fc9407 0x280c3a14a058d7a) (w 0x212642480149407 0x52503c9ff0f1d 0x213400a4a0990d2 0x20ee41d8014909b)))) (q (q (q (w 0x282e298852d0775 0x283629383f709f1 0x1b9a4bdc4bf12f5 0xe3c33a46e78d1e) (w 0x83c10885710ae6 0x284622c83ba941f 0x21461dd88510029 0xd4a37bc79b0ded)) (q (w 0x15cc3394a1385ae 0x1e2439c4a158ae2 0x1cde3cd87368e73 0x1c4c2fd86930ef9) (w 0x2394320888a8e27 0x2866326881c942f 0x1baa41bc8370029 0x149c1dd46eb8d26))) (q (q (w 0x1cde39b874a9437 0x1b0a50ec7930f21 0xcb448d46918d22 0xd0c19046c39122) (w 0x288604d81a0943f 0x211647788450425 0x19d2511c7170759 0x84a512c5710ae6)) (q (w 0x20ba434c93510d2 0x23e2513c81d0c7e 0x1b42514c4c509ae 0x682346c1ff0d1a) (w 0x52c0cf46d18132 0x28b62b986149457 0x1541b14a2f8ada 0x1441b44a3186ca)))))) (q (q (q (q (q (w 0x28d64be874a9467 0x54c0d24a378546 0x7cc0fb83269473 0x53c0a588489477) (w 0x2640d2484982a6 0x69251fc14f147b 0x190448d4a41814a 0x188c30a4a439122)) (q (w 0x291e0a6819e948b 0x1d2c524c79b0e51 0x29363c9873e9497 0x10e4527c72d0d81) (w 0x294e20184f294a3 0x29561b983711019 0x295e45883711005 0x29664048371116d))) (q (q (w 0x5252dc9750329 0x28ec00a4a5d9066 0x210642080149477 0x297e2b685730c25) (w 0x23da115c1f30455 0x200a530c6490c86 0x298e45888270246 0x29962b785730cc1)) (q (w 0x1dda533c2e70641 0x142c47e4a698d1e 0x1d8a535c7ff123a 0x9541aa479b8f36) (w 0xaec1d14a6d86ea 0x29c637083a294df 0x168c2fb899d0ec5 0x29d60e7819e94e7)))) (q (q (q (w 0xd2253bc9690ec5 0x102a53cc207041a 0x29ee27b84fb0836 0xe7a114c2390451) (w 0x15c42f04a7d93f6 0xc0c18483648bc3 0x2a064eb835294ff 0x1e2c33f4a83873e)) (q (w 0x7fc00386c7150b 0x2a261278257150f 0x54c424808d0f61 0x2a2e12a82a49093) (w 0x2a3615089930741 0x1a547c2bb06e6 0x169233fc6810cfe 0x28743ba46818ec6))) (q (q (w 0x1a0634a86808ec7 0xe82548c61b0cd1 0xa1c1394a9393ae 0x2a5e3c986e2952b) (w 0x220a4ebc9d706a9 0x1c0a54cc8b904aa 0x15b42b046938d26 0x1bec3c7456183f2)) (q (w 0x68a54dc3530e07 0x26743944a9d8142 0x1ddc347870e8e53 0x19ca3bbc3a30d1f) (w 0x148c50d499d8b9a 0x18d250dc4f30a47 0x13bc1b34a9f894e 0x2a8e3bc87669543))))) (q (q (q (q (w 0xa82552c7930ec9 0x2a5c3b249a19342 0x2a5e25586788ecb 0x1c5c392c78b0e49) (w 0x29721f8c3ad07e2 0x1ef2553c0a1014a 0xaf4554c87f0576 0x25545544aab8536)) (q (w 0x2ab62dd866c9553 0x12e4557c3dd07a1 0x2ace24384fa9563 0x8aa55ac5bb0bf1) (w 0x14741dd498f931e 0x2ae601684b8956f 0x10fa55dc4a50775 0xeea55ec029005a))) (q (q (w 0x13041dd4abf894e 0xa3c1c74ac18976 0x2b161e684b89587 0xeea563c1d30aad) (w 0xb5c1934ac989a6 0x2b36103834a9597 0xeea567c5610b6d 0xc141c74ad18942)) (q (w 0x2ade28d8ab695a7 0xb4e16a820705a5 0x8aa16ac45d1421 0x263c193445d8472) (w 0x1f2e3e580149423 0x1a5634a878f0cd9 0xeb40038a850e2d 0x2a162f6855e8e2f)))) (q (q (q (w 0x19be33783110c71 0xeea100c2010029 0x21c0d0446b88d6 0x2b5e174832695ab) (w 0xda256cc5830cc1 0xf7c2ab4adb85d2 0x23a409487fa95bb 0x21c0ec81a095bf)) (q (w 0x157e2b6855e95c3 0x15024fec9fd0a95 0x153a29fc53f076a 0x1d543bd454188aa) (w 0x149c1fd84f895c7 0x2b9e255861295cb 0x28aa574c48509ee 0x147c33b4aeb83ae))) (q (q (w 0x2bbe1ee84b895db 0x302578c6771109 0x13da579c4210852 0x64257ac4fb0836) (w 0xba430c4af781fe 0x2bee3c986bc95f3 0xd5257eca050325 0x48c57b8aff940a)) (q (w 0x2c0e14a86729603 0x13dc27980570815 0x2c1e1be839e960b 0x2c26183860f0c69) (w 0x1a5627286950e79 0x112c21b8a4b0a91 0x2c362dd85a09617 0xeea39fcafb0e7d))))))) (q (q (q (q (q (q (w 0x2b2257dc4d5099e 0x11942354ac9899a 0xfb409284e888d7 0x1d9c3bc8740961f) (w 0xfb42d384e50ecf 0xc1c18883629623 0x2c564c1854e9627 0x1dc2268b178326)) (q (w 0x2c6e09181909633 0x31c06180230075 0x2c7e28184e8963b 0x139c590ca010a95) (w 0x2c960ea81a29647 0x1852571cae30ea5 0x114c2fa4b2785d2 0x121c43a4b298b0e))) (q (q (w 0x21c0ea819a9657 0x153c5258434965b 0x21ec325886a965f 0x2c5658a81909663) (w 0x2b6a599c44b0be9 0x18f443d4b3584da 0x21ca59cc883166f 0x18f44414b3b8c92)) (q (w 0x2cfe3a6854a967b 0x141444283890fe1 0x2bc62818af10a06 0x2cea5a0c64910f5) (w 0xc925a1c87b097a 0x2bc25a2c225067e 0x1c7c1d64af189fa 0x21ec5a18b3c8e3f)))) (q (q (q (w 0x2d264fd866c968f 0x27025a5c37310d9 0x260c0c84b4d84da 0x1d5c4b98b069307) (w 0xdd41a94b4f8a96 0x2d065a0887296a3 0x2d4e2fa8ae30a91 0x17ac438844b0a91)) (q (w 0x199c3c887930e9a 0x2d5644286130c36 0x2d5256ccad916a5 0x173c43f85b90b52) (w 0xeec2e888850a06 0x17e25aac879168e 0xd0456c4b578896 0x2d662618b3a95b3))) (q (q (w 0x21dc5adc87b167a 0x13cc43a4b5596aa 0xeec213841d16aa 0x84a5a3c879168e) (w 0x2b6630782e315b2 0x1e443c9874d0a91 0x185430d86670f23 0x17ac438844b15b2)) (q (w 0x16e443c88330b52 0x1532419c87f168e 0x20cc5984ad99402 0x17442ea88850a06) (w 0xeec2418b3a9067 0x2d1c43c88331663 0x21dc43d8b3d10f6 0x20cc2e78b309067))))) (q (q (q (q (w 0x173e43d8b4710f2 0x173c43a84871675 0x21ec5ac887b168e 0xc922e7c87b167a) (w 0xb8c30a4833847e 0x1c6c1d64b318c4e 0x2d1e1748b4a8e37 0xe7a1e8c3d10971)) (q (w 0x1d4c3aa8711168e 0x1f340e585030a92 0x1c441cf4b478996 0x1d4c33a875506d6) (w 0x72c5a3854f110a 0xc9419383290cba 0x192c43583d11572 0x132c3e6887b0b9e))) (q (q (w 0x17ac43f88710896 0x2d2e1b98350968f 0x2c1a5aac6230ce5 0xf4455c83250652) (w 0x6fc43d864b10d6 0x1d5438884cb0f9a 0x21c422585490ea6 0x148c3f888850bd6)) (q (w 0xfec27984fd0a52 0x21e41dd8b4710ea 0x130c43b43d190fe 0x197419043d187a2) (w 0x2d1e09983568ea7 0x13ca5acc3430649 0x2cea5aec3fb0a3a 0x16521e8c87b07a2)))) (q (q (q (w 0x186c3354b3b847a 0x189c171861696bf 0x2d8e59d832496c3 0xeb25b2c13309d1) (w 0xfec279471d8e3a 0x1864183863896cf 0xf4459e4b698c26 0x15321e8c5e510f6)) (q (w 0x153a5b5c4371496 0x2d2c43649f393e6 0x1d0e3aa87429697 0x13ea1e8cb4307a1) (w 0x25a439e4b4382ae 0x19ca4b4c39f0e7b 0x19cc4424b6d8a5a 0x2cf25b7c4fd0a06))) (q (q (w 0xd421e8c87b07a2 0x4742734b7185ae 0x2dd6252855696e7 0x2dde0cf804f0345) (w 0x64a5bcc1a51025 0xcac1d14b7b80ee 0x1dc528819296fb 0x273611d89cc94a3)) (q (w 0xbc22afc1f90abd 0x15cc31a42f183ee 0x18de2b986368c6b 0x9ca137c1f504dd) (w 0x7d4138427383ea 0x18ce2b9863284e3 0x272a177c1f705dd 0x15cc31c49cb8ae6)))))) (q (q (q (q (q (w 0x9d60fa82748c73 0x16522efc5710bbd 0x15c42f145958ade 0x165e2b785968bc7) (w 0x2a9a4e9c1f713a5 0x7cc1144aa78136 0x2a7e2b98a9e8453 0x2a1254ac1f51529)) (q (w 0x15cc5844a8583f2 0x19be255866e9613 0x188212dc1ed04b5 0xe9c1fa46218ad6) (w 0xfce1d383f287eb 0x163212ec1ed04b9 0x15ac30f458d8ace 0xb760f782dc8c3f))) (q (q (w 0x87216dc1ef05b5 0x15a42e5421d83d6 0x171e2b485c68b97 0x96223fc3a908fd) (w 0x7ac10f425983da 0xf1e1d283c6843f 0x271a0f8c1f10ab9 0x7b4544455d83de)) (q (w 0x1a263448006938f 0x1a345c68b000d 0x1a1400346838d06 0x1e34380068d0b) (w 0x7fa343c6c703fd 0x1b2c0ff46c78d92 0x1b2e36681fe8d93 0xeb20ffc6cf03fd)))) (q (q (q (w 0x1c8c1ed43ad8e32 0x1ad63c986b487b7 0x1a8a355c7890d55 0x1d5435b46a38ef2) (w 0x1ab638a86ac8d6f 0x1d6235cc7150d71 0x1e2c35046cd8f16 0x1b3e3c586d28d43)) (q (w 0x1bba369c78b0db5 0x1e3434e46db8f1a 0x1a0e3c686828d3b 0xeb2363c78d0d8d) (w 0x1e1434243ad8f1a 0x1b263c286c88d0b 0x1a377c7850e35 0x1dc436540078ee2))) (q (q (w 0x1a6e3a4869a8d97 0x1c72344c7490d11 0x1c1c36c47158e92 0x1bd638386f48db3) (w 0x52345c7070d15 0x81400a41f383e6 0x7e60fc8014840b 0x520fac1f50029)) (q (w 0x80c00a41f783ee 0x1c1e41e80148407 0x5238cc84f0029 0x215400a471b9022) (w 0x1c8e43080148e3b 0x523a4c85d0029 0x219400a47558fde 0x1dc642c80148eb3))))) (q (q (q (q (w 0x84a00ac7a30029 0x44109400d801a 0x4e00982128023 0x7c62b283ab03e1) (w 0x2c22109c56d1509 0x15cc33747798946 0x1e160d48b008cdf 0x2d423c4c1b91631)) (q (w 0x157c309478b8252 0xd4c38186688f1b 0x1e8e012822a8f27 0x7da3f7c029064d) (w 0xe7a408c011001a 0x4a43f8483d86e2 0x21560058a10909f 0x9c242cc289072d))) (q (q (w 0x21761b483650512 0x17e2430c00f01be 0xc92432c3a10d1e 0xff427c4a85842a) (w 0x2b9e2508ae69513 0x2c0630a84a30c31 0x10ec527ca4f0325 0x2c6608e81a09613)) (q (w 0x177a5a8c73f09d5 0x2db45bfc677052a 0x2e0e1bd868c9703 0x4a43368a0709d1) (w 0x1c5a5c2c3750a16 0xe8238bc3c3077e 0x2c3a5c3c3730d1e 0x3842474b898a16)))) (q (q (q (w 0x2e362ac86189717 0x14cc23381df0aad 0x2e460288270971f 0xd525c9c2350ab9) (w 0x3452e4afd95fa 0x185a5cac0110026 0x2e6616b8b9788f2 0x1dc527ca4f086d)) (q (w 0x2e76005815c9737 0x2e7e03b844f149d 0x2e3616b84791719 0x265a5d0c2eb0641) (w 0x25cc1cf4ba385ae 0x16ec1f68694974b 0x2204321887a8d2b 0x6444b2839e974f))) (q (q (w 0x17d439484349753 0x2eae1c486768e53 0x68a5d6c2d70641 0x75c0d14baf811a) (w 0x2ece50e86689763 0x19ca5dac5bb0be9 0x2ede3168b7f96fe 0xe8a5dcc3e909e5)) (q (w 0x142c27347138e26 0x38442a4bbb824a 0x2ef601584b890ab 0x9fe2d0827f0b95) (w 0x27f25cac8791729 0xfb42724bbf838a 0xeea5e1c4791783 0x13925e2c5370a72)))))))) (q (q (q (q (q (q (q (w 0x1a343b74bc788f2 0x2f2e0e5839e9793 0x139a2e3c76d0b8d 0x120c3094bcd88f2) (w 0x18ac30a4bcf8c52 0x102a5e9c2e317a3 0x27842a54bd5883a 0x152a5ecc66b17af)) (q (w 0x2f761cf8bdb93d2 0x2e961b98ba50ead 0x2f7e0ab840509f1 0x9c25f0c61b0c29) (w 0xc825f1c369070e 0xdc45df4be59396 0x2fa6188863897cf 0x9b45f5c14506cd))) (q (q (w 0x2fbe07780e297db 0x2fc627c80df0921 0x155a5f9c0dd0641 0x4745094bf588d6) (w 0x21825fbc4f70c2e 0x170c2fa486181c2 0x12ec5fa4445888a 0x102e20584f88b87)) (q (w 0x2c14248800f01be 0x2fee174831e97f3 0x1e0a5f0c55917c1 0xca41cf4bfd8d1a) (w 0x14a429283ba97ff 0x300630d86608a4b 0x96e36486dd04b5 0x19b24f1c1a713c5)))) (q (q (q (w 0x14541ba854d13c2 0x30162eb86729807 0xc9c192830305e1 0x302619483a2980f) (w 0x302e26384bd0775 0x134626c84d10775 0x2572606c72707e9 0x13ca4aec4a50842)) (q (w 0xdcc1cf4bf197e2 0x30461b983a0981f 0xef425b8bb9165d 0x18bc19e86609773) (w 0x174c1c386789827 0x19e41ae85b6982b 0x2b961fd8ae50ba2 0x17ea60bc2e7064d))) (q (q (w 0x1e6c5864b87970e 0xe2c1c68b949833 0x30762ee86789837 0x19da60fc37313f9) (w 0x13f428287f11836 0x21ac2f28b629837 0x1852610c87b0c96 0xba45a547538ea6)) (q (w 0x16dc125875305ae 0x2de25a5c4c70b9e 0xd0411581330052 0x2b6c190832710da) (w 0x4745a585b30c22 0x27fc27284e707d2 0x15243ab874b0d26 0x21ac2f2887f0896))))) (q (q (q (q (w 0x131c1e884790c96 0x2ce443d864910e6 0xf445958503174e 0x21ec3248873098e) (w 0x19aa595cb39174e 0x9941b14a7d94fa 0x123430c4b4b85d2 0x21dc595888496f3)) (q (w 0x197c1f18c209657 0x213c5914c2190f2 0xe1c0e5853910da 0x2d5433a8b6f08f2) (w 0x17441e887cd172a 0x131c2658c130682 0x192c439886b1816 0x3084330887b0c92))) (q (q (w 0xf4643b862310f2 0x21e42e7852316a9 0x213c2638b40909f 0x2e9c59583d110ea) (w 0x16ec5a943d19672 0x2c743d2484f8896 0x1fc422681a700da 0x1d343c585490a96)) (q (w 0x2e543a28a4d0d26 0xba417184e510da 0x184c30a847905ae 0x157c43586010bfe) (w 0x302c265887b0c96 0xf8c1f68ba710f2 0x213c43f85910cb2 0x2ce443e85030b06)))) (q (q (q (w 0x30643a5406d9682 0x112c42785490aea 0x15ec1a785a68bff 0x287421a84e90cd6) (w 0x1d3452489ff0f36 0x140c1f685490e96 0x72c1b989688c03 0x11e417484e510da)) (q (w 0x198430986150652 0x213e2818b39174e 0x176c4b4c2cd0c05 0x47409989e28bb7) (w 0x27fc4f384e90a96 0x16e4333878f0f2e 0x176c5ca82cf0c06 0x1804220844d0f4a))) (q (q (w 0xfb428185ff10fe 0x180617483208bff 0x189c32e85ff10da 0x302c5d3884f0c36) (w 0x21ec325886b10f2 0xfb459c84cb0f9a 0x2d04036887d0abe 0x1b643b83d1110a)) (q (w 0x139452681cb167d 0x175c2f845ff88f2 0x157c30985ff16de 0x17fe43e83ed085e) (w 0x1f32427c9e90a9d 0x21e460584cb0bfe 0x2d045d38b390c46 0x1b643b83d100da)))))) (q (q (q (q (q (w 0x1e322ffc6590f19 0x1d3450e86670c36 0x278e22585bb0a92 0x12e2595c0fd0321) (w 0x292421a8b53877a 0x2e9c24385490e96 0x109c20e84f296df 0xb3c2ed8b949833)) (q (w 0x110422686030f4a 0xd5c2ce86668f4b 0x1d5c3a68693143a 0x21b43d2854916de) (w 0x186443582d705d2 0x189c43d855f0c96 0x278c43f878d0c36 0x2bd408e887d0bfe))) (q (q (w 0x21e459c8c0b1832 0x2d524f1cba7090e 0x278c4428b6f8a4e 0x21e42438c0b1832) (w 0x21dc5a08ba71672 0x278e036887507a2 0x1e925cacbb90971 0x112c43f878d0c4e)) (q (w 0x204c0da85ff172a 0x13dc60c87cd027e 0x21e42438c0b0996 0x1e964f387688bff) (w 0x14543f885ff1681 0x21dc59c8ba7110a 0x13f4036887507a2 0x306460543d193c6)))) (q (q (q (w 0x279c2a745ff890e 0x2d542ff8b40972b 0x21e44f184fd07a2 0x2e9c03688751672) (w 0xf4621083ba80db 0x2ed24f1c2e906c9 0x17fc5b74bb58896 0xe2429e45ff9816)) (q (w 0x2dbe3118b550cea 0x2d525dcc5d90ce9 0x1852610c3bb0bae 0x1b25c5c6131716) (w 0x7440d0406d96b6 0x90c2ca4c23812a 0x288c39283f2984b 0x309e2e986748e4b))) (q (q (w 0xd925dbcbb70775 0x149427c4c298622 0x30b61d8853c9857 0x30be16082c30d19) (w 0xbd42ae4c318746 0x1b42f588709867 0x204c55381a4986b 0x2c8c08e88138266)) (q (w 0x122c174887510da 0x18544358479090e 0x21ec2af864b0c26 0x1d3450e86670c36) (w 0x21c45a0887d0b76 0x1f3243ec88500da 0x21cc3e6c1cb0996 0x21f4553c87b0c92))))) (q (q (q (q (w 0x1e0430f487d9106 0x2a9c2a547158e2a 0x2e9c43b8c3510fa 0x21b23c0c88310fe) (w 0x47443582e91026 0x122c43a84e70c96 0x184c30a8479090e 0x1d2c4ff887b0abe)) (q (w 0x30d4311806d10e2 0x1e065d388830f02 0x220c3c087cd0a95 0x106c55d478190ee) (w 0x2cdc3c08b408f9b 0x204e5fe861e8f03 0x2b5a436c6250c25 0x21c243ec2e9131e))) (q (q (w 0x1e063c0806d0bce 0xda243fc30505dd 0x106c568498f85da 0x2b4616b8614954f) (w 0x2cde2fa8ae30a9d 0x13dc0a18ac514b9 0x1fc427e848714a6 0x2e9c03688710a2a)) (q (w 0x1e04442850310ea 0x124a442cb4110ee 0x188c59c4a5d893e 0xd045b186609673) (w 0xbbc2ef83af167a 0x18541c5838d0916 0x19dc60d8af10c26 0x2e9c27e88790ce6)))) (q (q (q (w 0x1e0428287f1110a 0x2bc643d855f10ee 0x2ce65d38b391109 0x2e2c59ec3b50bbd) (w 0x19cc33b8af1071a 0x17ac2f3855f1672 0x2e9c27e806d10e2 0x21d428287f1110a)) (q (w 0x12e23f8c8770f02 0x157c5e784df0792 0x13cc4ca83f712f6 0x13f443c84870bfe) (w 0x1fc44428ba70f02 0x17ea036c06d10e2 0x11542a0878195c6 0x1b60368b408fe3))) (q (q (w 0xd52438c9c106c9 0x2d6c03648779406 0x21e616b831e80db 0x22162ab84d31415) (w 0x18da578c4591591 0x2d063308b39894e 0x139a5adc7810a9d 0x18ec44f4b638252)) (q (w 0x225c324888c974f 0x22841c487f297fb 0x307a60dc5030a0a 0x140c4fe4c358a06) (w 0x30e609c8836986f 0x2d3a61dc24b0541 0x14544fe4b4f8a2a 0xdf43f94c3d86fa))))))) (q (q (q (q (q (q (w 0x31063218896987f 0x310e28189eb1821 0x30e2622c3750cd9 0x2d246084c398276) (w 0x311e13683689693 0x2f72624c68f1569 0x264c1504c4b866e 0x4ac097868a989b)) (q (w 0x31461bc839e989f 0xde41cf82ff0cd5 0xad415b868698a7 0xdcc4eb8c1098ab) (w 0x4b4098868898af 0x14cc29783ba98b3 0x317620b85ca98b7 0xe7a62fc50517cd))) (q (q (w 0x7fa630c36d065e 0x20da631c2b5056e 0x319644a80130022 0x2c8a633c14906cd) (w 0x346324c698a0a 0x129c24f861298cb 0x31b61c4836698d7 0x31be0e682bb1885)) (q (w 0x1572638c49f091d 0x74c0d04c7381ae 0x152c50084e498eb 0x53c0a5883698ef) (w 0x31ee525843698f3 0x155a632c89518c9 0xbb41b24c7d88c6 0x61c06c818a98ff)))) (q (q (q (w 0x91c1f38b1c81b3 0x27045bc43e7818e 0x189c30a4b1d906e 0x3741b1462785ca) (w 0xa4c0374c8186ce 0x29b2037c183030a 0x4940c94c838252 0x1b0c26587da990b)) (q (w 0x91401e46c38656 0x1c0c556403d8232 0x10fa08cc37514da 0x13da381c3cd0122) (w 0x9544d04a6d8a46 0x275c1d049a1956a 0x13e425083d0990f 0xc1c17743d189f6))) (q (q (w 0x2ac2644c6190c26 0x121c30c4c8b8912 0x184c1838618991b 0x9ec5434c8f890e) (w 0x323c17786189923 0x31246084c93890e 0x72c3ec4c95858a 0xdc40e083a0992f)) (q (w 0x2fbe2458bee9933 0x2b12361c6c31121 0x109c2f1449f893e 0x1d963b285a49937) (w 0x169a64ec5950cc1 0xbc41904c9f9546 0x301c11582090472 0x86c10b8a869943))))) (q (q (q (q (w 0x19d4213853c950f 0x18541ad8ca38cee 0x46628a8118994b 0x1a1a653ca651261) (w 0x1bac14f46d38da6 0x2df615e8b7c9953 0x16a4c9c993053d 0x2aba655c28d052e)) (q (w 0x7a2557c4b90056 0x197c3014cad8996 0x13e421385b6995f 0xa542f14cb187f6) (w 0x32840148c068bc7 0x32d615e8a8c9967 0x304265bc36b1519 0x14ac27c4cb98576))) (q (q (w 0x2f8c1b24cbb827e 0x124425084f897c7 0x85443c4cbd9686 0x1bac349829f06a2) (w 0x32fe2af861490f3 0x7a2660c2191225 0x12145364cc38a4a 0x8545654cc58776)) (q (w 0x188c5b68b8a9597 0x331e2dd866896db 0x5aa664c3dd07a5 0x2c9a072c12701ca) (w 0xd6417741278c46 0x19d420d83050b6e 0x16da665c5d10ce6 0x19cc33a84ed06b2)))) (q (q (q (w 0x2a863388aa089db 0x2a8433b835b09f1 0x274c27685ab0b5a 0x302c1f18b8b0cc2) (w 0x184c0708ccb0776 0x2a8663586230c2a 0x2e2c5b784c5068d 0x15c465382ef09da)) (q (w 0x31ac55082110416 0x184c0708ccb0c9e 0x24e2276c6230c2a 0x1e82550c8f50c92) (w 0x1eb25b7c0790106 0x329e5b7881b00ea 0x2e2c26184cb03c5 0x30406284f900d2))) (q (q (w 0x1c46538c6b15e6 0x1ffc5dd88209997 0x17ec225891d11fa 0x1b8c4be8a4d0ee6) (w 0x2372666c2bd0542 0x3334667c88b0c96 0x1bac15e82a0999b 0x244a668c54b0eae)) (q (w 0x3344669c8910c96 0x60421681a709fa 0x2acc07a8ccd00d2 0x32d266ac4c30996) (w 0x32d648e87ff06fa 0x10a406381a719a2 0x13e427e851d0a52 0x38423c8cd51716)))))) (q (q (q (q (q (w 0x332c10485830c2a 0xeec2ca82470486 0x15bc3098c6b07c6 0x115422587ac99a3) (w 0xf3c0174cd58bf6 0x113c2fd43cf8986 0x336646b87b319af 0x25f43b98cd5079e)) (q (w 0x334405589550542 0x1b46658b3b0b06 0xeec2ca82470486 0x332e2b78c6b07c6) (w 0x334644d864b1271 0x14a465a4ccb9996 0x1f6a65ac4f90a3a 0x130c265889116fa))) (q (q (w 0x1dcc66a8cb51716 0x2554150897d0e12 0x15bc1dd858319a2 0x694046807107c6) (w 0x1b4635819f034e 0x16d42f585ad1996 0x9b41af8b4d06b2 0xbbc276824b04d2)) (q (w 0x3841f185950412 0x2cda2d6c6150c26 0x334466985b58896 0x60c1cb4b37999e) (w 0x32d40d38b36996b 0x332e2dc84270856 0x10dc2258cc11121 0x1c244be8a490546)))) (q (q (q (w 0x333c66882bd0742 0x3306038836b00da 0x112c63dcc7b0a9d 0x69c660802e99b7) (w 0x107c1ff8cb503ee 0x332c2db83e90836 0x130c26584b701ea 0x13b465883671716)) (q (w 0x91c1038b3b0b06 0x3842ca820905de 0xeec2f585ed0c2a 0x15bc3098c6b07c6) (w 0x3f415e8a5a996b 0x208444887db0d86 0x16e42db83e919b6 0x1b46678cd1166e))) (q (q (w 0x78a660c0710332 0xbc100814f17da 0x130c26584b71982 0xbbc1ad8c6b1716) (w 0x185430980e10412 0xaf408289de8403 0x24743ff88eb06fa 0x2fb648b88211122)) (q (w 0x86415e810513b5 0x206c44588dd11a6 0x4165f68cd10b6a 0x7960f280c100e2) (w 0x1c243268b7d0fad 0x2ff450c81930d76 0x135c1e7807119a2 0x16e421585cf03ca))))) (q (q (q (q (w 0x54c0a485b703ee 0xfec24384ef17be 0x82417784ed0402 0x17b430a861301c2) (w 0x4120f2c11d0bd6 0x10ac2e780c7194e 0x5242db85570b72 0x2e2c1fd84ef02a6)) (q (w 0x7942f585ed09da 0x1854070820905de 0x91c12185ad196a 0x31ac1dd85951676) (w 0x160c1f1856f0c26 0xffc0c5815a820b 0x16e42db841b083e 0x334a100c5eb166e))) (q (q (w 0x16e459b43cf99b6 0x33441e783e90b6e 0x8040d18071199e 0x130c265848701ea) (w 0x2cec2c181e5020a 0x32d41ad85eb048e 0x1854070820905de 0xeec2d685950486)) (q (w 0x15bc3098c6b07c6 0x79628184e6820b 0x8644818913127e 0x1dcc37589ff0546) (w 0x79445042018efa 0x8044ff888f1122 0x33620f2c11d0ee6 0x73448b43cf99aa)))) (q (q (q (w 0x2aa40f283cf0f7a 0x31a0f2c071011a 0x794055815b00d2 0x2ae0d3804f03ee) (w 0x20ac40a8201079d 0x68c6538aa9137e 0x2e2c26180ab018a 0x474635847909da)) (q (w 0x1b430a861301c2 0x192441340ab834e 0x26fc100c81d03cb 0x16dc2ab842b018e) (w 0xfec24384ef02a6 0x160c08281a70156 0xbbc65a85eb048e 0x90c30a80e10412))) (q (q (w 0xeec2d685ed0b2a 0x15bc3098c6b07c6 0x225432589208157 0x175413285b6820b) (w 0xfec26d83451022 0x90e18183af076e 0x274c12181050775 0x192c446424381c2)) (q (w 0x193444b43458c92 0x121c1a2c34511e2 0x21240d143cf8c26 0x26cc0da881f033e) (w 0x67a1ffc1a70fb2 0x6d441885ad827a 0x140c28287eb101a 0x15242a781a707fe))))))))) (q (q (q (q (q (q (q (q (w 0x72c1d143ff8896 0xffc3ab8973057a 0x226c43588910f9e 0x173e4e983291116) (w 0x1d5c4b981cb16f9 0x21ec49c87e107fe 0x173c32588dd1226 0x130c26585eb0bda)) (q (w 0x19844e983cf1716 0x184c07084ed0156 0x17da055cc6b0c2a 0x48c40343cf94d2) (w 0x152a424c8b51056 0xd7c177487b8a2a 0x16541e885b70412 0x198453283fb0846))) (q (q (w 0xf7c070824308e6 0xbbc106826e8487 0x13e42db805506be 0x41456489990846) (w 0x38424382430aa2 0x17ac63586150c26 0x296a121c0ab0bda 0xaf40e5826f81fa)) (q (w 0x244c49c88270fc2 0xbc3258071011a 0x132c19482290b9e 0x333466842298986) (w 0x2cec0178071011a 0xd411486610b06 0x99440880f50312 0x189c5a6835906be)))) (q (q (q (w 0x1854070847909da 0x184c25b84cb0bda 0x109421083b708ee 0x108c20c85b70496) (w 0x90c5c584c308e6 0x2ac1ef85eb18d6 0x274c1048c9c8453 0x8a4036424385de)) (q (w 0x2ac1ef85ed0486 0x179430a861301c2 0x8a615e87768157 0x90e40a864b104d) (w 0x11de49f864b1141 0x23722e7c44b086d 0x173c46947778c92 0x286615e85f693a7))) (q (q (w 0x96612c86890dbd 0x24b4008800d0e45 0x44006883a8dbf 0x54c1b44b37915e) (w 0x2fb604f81a2969b 0x124a59bc013166d 0xc9a5fec4ef0942 0x2c044e54c9d844e)) (q (w 0x45c0d14cb58c2a 0x332e18483629983 0x123a0eac1d5175d 0x2a5c31a4ccd8942) (w 0x335606e8326952f 0xac2665c3031995 0x18ca66cc23f0472 0x11544704633952e))))) (q (q (q (q (w 0x14144064a97889a 0x52c4264cdd8a06 0x330266fc8ab029e 0xd7c0fa83270052) (w 0x3302670c0550296 0x130c1a54ce3813e 0x84c30a4ce583d2 0xbc263803c99cf)) (q (w 0x33a632e8612807b 0x33ae45585050fe9 0x10d2676ca49086d 0xfb421b443587da) (w 0x33c609c819e99df 0x14cc2ab84250315 0x33d62458ab099e7 0x27c04980990029))) (q (q (w 0x33e652e8ab899ef 0x28ea67dc09f0349 0xd9a67ec087011a 0x2a40d24cff82a6) (w 0x1ff428a890c9a03 0x17942af4cdd99ba 0x341631186749a07 0x341e10f86cf0eb9)) (q (w 0x177a684c2a71995 0xe0c1b14d0b884e 0x2e5e30d8b969a1b 0x150e1d783b10a85) (w 0x2b72535ccdd14d5 0x37c30b45438a86 0x16ec4144cdd98fe 0x19d468586769a1f)))) (q (q (q (w 0x344604782b09a17 0xeea689c2cb0446 0x14f268ac46708da 0x2f142108a0b0a46) (w 0xf8c59d4d178956 0x346e59c8d198cc2 0x101468ec14709f1 0x3486225854c9a3f)) (q (w 0x319a691c5850bed 0x345c33c4c678712 0x190c4134d178cea 0x349e02b81589a4b) (w 0x19d22cbc5970c05 0x180a694c62f0706 0xfb440f4d2b847e 0x34be1f684e89a5b))) (q (q (w 0x19da698c46f0775 0x302c6384d338716 0xa8402083549a6b 0x34de12a897d0df6) (w 0x207a69cc2550b45 0x13f433c4d3b8a06 0xe4c10683949a7b 0xe562f385948727)) (q (w 0x34fe04f8227005d 0xbc266accd5033d 0x3506183860f01c2 0x18626a1c3ed128d) (w 0x177c33e4d458abe 0x2bea2efc3b50a5a 0x18f44134d47875e 0x2a3e0e68a8e9a93)))))) (q (q (q (q (q (w 0x6940a7814b1475 0x2cae0d48b2a9a97 0x136a6a6c4fd16a9 0x87a6a7c3b30772) (w 0x1d7c36783ad0006 0x159c119858d0eba 0x1e840e688208007 0x112c44543ad937e)) (q (w 0x14844ee475d9136 0x3546041888a937f 0xeea6a9c44b0a9d 0x108c55f46318c62) (w 0xf7c4ae8d170cee 0xdc40e289ec9aab 0x355e2608ab693db 0x1a46acc38f0cf1))) (q (q (w 0xed426d4d5b8856 0x37c5fe4d5d875e 0x15be2b78b3a97fb 0x20422edc4690bb5) (w 0x297c5b448118026 0x1c562b587149677 0x962392c3a70e49 0x299468c425983da)) (q (w 0x30f60e28c3c96d3 0x3392543c1eb150d 0x1ac6ad4ce5822e 0x356e2f78ab09a33) (w 0x2b9266ec2ed19b9 0x72c6254ae58a4e 0x34662148d189897 0x185259bc8af166d)))) (q (q (q (w 0x301a6afcb010c72 0x2c0ac4d61844e 0x26c445341598012 0x35961be8a7c9ac7) (w 0x6945cec0091739 0x35a64f3854a9acf 0x35ae473844d0f85 0x23ea6b6c3ed1709)) (q (w 0x35be3fd88eb1806 0x2ac26b8c0dd05e1 0x2c1154d7388f2 0x28745564d7585e2) (w 0xc1c6b84d778e9a 0xc926b8c1a50642 0x2fcc0cf4d7996d2 0x33142918a889af7))) (q (q (w 0xc9411381f29513 0x35f61888660998b 0x35fe3d9844f11ad 0xc826c0c0931385) (w 0x1d626c1c661060e 0x24c400680110026 0x361e1f684ea9b0b 0x19aa6c4c3ed0b4d)) (q (w 0x32d25ddcbbb140e 0x1d9c2d34d8b85d2 0x36362ec86788ecf 0x363e2ec86331771) (w 0xd8a6c8c5331581 0x7e26c9c2b1063a 0x15b400680110026 0x365e16f88109b2b))))) (q (q (q (q (w 0x446ccc01303e5 0x128e25186369b37 0x18764a6861d1291 0x184a31bc6cb0e09) (w 0x35dc6904d9d890e 0x1a2a6cfc5151aef 0x52427c4da181f6 0x2ab43b18ab49b47)) (q (w 0xd9c1c28d968ec7 0xba41b14da586d2 0xd860a083609b4f 0x36a61128d970641) (w 0x19da319c6330ce9 0x2aea3bcc77917fa 0x123a55dc4b907ba 0x2cf431a4dab89de))) (q (q (w 0xc92319cd0b0c66 0xafc3d046358052 0x139c5cb866a967b 0xcf41a08d94972f) (w 0x36be1c183649b5b 0x2aca614cc29164d 0xe726d8c05500b2 0x12cc0ca4db38dc2)) (q (w 0x36de43086169b6b 0x335a581cb030ced 0x1b045288a690aee 0x1dc22789b70266) (w 0x320612f8c8094a3 0x36e6009800d03e9 0x4c008800d1081 0x48c3fe4dbb91b6)))) (q (q (q (w 0x26ea6dec193136e 0x30023b2c2550eca 0x48c4024c018b06 0x1bf41a8835304aa) (w 0x19826dfcdbd0d7a 0xfb447e4dc18c46 0x15443394dc391ae 0x15cc316846a8aa3)) (q (w 0x238a2a8c6030aa2 0x192c49d4dc580f2 0x221c12a88989b8f 0x4c006884c9b93) (w 0x6fc3ce4dcb8022 0x4cc3f64dcd8386 0x6d43d94dcf8252 0x269c4db41b18362))) (q (q (w 0x4400a4dd18542 0x372e4888dca9ba7 0x1c7251aca350541 0x24840088013001a) (w 0x1b7e00986de9bab 0x1cbe150872f086d 0x13da6ebc0751ba1 0x37662438af51576)) (q (w 0x261669080831309 0x32426edc0830875 0x3776151829f0086 0xe826efc2e517a1) (w 0x6cc1cf4de1857a 0x8cc2c64de38656 0x20c46b4de58af2 0x37a604189da9bcf))))))) (q (q (q (q (q (q (w 0xb6c30f86f50f05 0x8fc16842fb85f6 0x37ae2dd8d388deb 0x23bc3fd853315f5) (w 0x9041684ded898a 0x2eea168c0c3017e 0x185a5ddc37d0a16 0x8345664def85d2)) (q (w 0x37c643b84e8959b 0x37ce09980750325 0x20726ebc2551bad 0x17143434df580ea) (w 0x37e64b98bca9bef 0x2e0a6fdc3371795 0x30bc3c14b8386f2 0x976021825c9bfb))) (q (q (w 0x144428682ff0e29 0x16ec5568669073e 0x1444286871e8e2b 0xbfc6fe861e9bff) (w 0x28742a686690a1a 0x17d43bd877513ce 0x1dd630d8ad08beb 0x97614f825d0545)) (q (w 0xa7c150801b043d 0x2b46229854e8037 0x308a6fec0831039 0x8844224c23827a) (w 0x143422583f09c03 0x2ad456885030a22 0x287453489e7155a 0xe84385870f0e22)))) (q (q (q (w 0x2b4632588f087e3 0x6e34386cf0035 0x1532701c0930341 0x4cc40e4e058a06) (w 0x2ece5d9870a9c0f 0x312704c13b15a9 0x194c5ee4e0b83b6 0xa456b465397b2)) (q (w 0x2236568888c97bb 0x171a568c12f0cfd 0x2e3c57d45c78d92 0x383e3d787fb1c1b) (w 0x23aa708c7830c3d 0x6ec0db81ad1c1e 0x383e0d987d711de 0x31d608e8c7515bd))) (q (q (w 0x1fea709c2c519ad 0x1ebc4f281c119e2 0x69c049809f0132 0x331e30d8cc69c2b) (w 0x385e30c8b01091d 0x3866336859d09d1 0x2e5a70dc1a70345 0x23ca5cbca1d149a)) (q (w 0x17b467388f5198e 0x28140cb4cc78bd2 0x1154702419786aa 0x2a5c64a88f29c0b) (w 0x17a42f785ed11ea 0x2bee22c8afa9c3b 0x14541a98d690e01 0x211270fc3750246))))) (q (q (q (q (w 0x34f2710c38b071a 0x279c2fc854d0b72 0x34f6387871114d2 0x1652587c73f161d) (w 0x1aec0c9459587c6 0x4cc27c88e89c47 0x14145b14e25823a 0x38a609183529c4f)) (q (w 0x339a569c29515a5 0x13345fa4e2b8c46 0x38be254818a9c5b 0x3452718c50513d9) (w 0x2d52719c557099e 0x19da569ce2b15a6 0x16e45484e2b8c46 0x10a41f386029c6b))) (q (q (w 0x155c56484d7084e 0x23d43d781d908e2 0x23bc15982bd0576 0x34e45f086689c6f) (w 0x2b460958ad097c3 0x2b2271cc51d1591 0x38f62ab8e3b8a66 0x38fe2c183291b81)) (q (w 0x274a720cd690ed1 0x2eda4e9c3e90802 0x390e1d883b515ce 0x391603f807b0d11) (w 0x19da723c0e105dd 0xf642c64e498c52 0xa0414285f90bee 0xaf42f288f49c97)))) (q (q (q (w 0x1ebc0ef8bf49c9b 0x23bc15e82bb11ea 0x76423885569c9f 0x38ac29a87fa88e3) (w 0x3d2728c36b06e2 0x108c06c867d0c5e 0x135c2668cf3084a 0x14d40e98e3d1592)) (q (w 0x23bc1b583710ff6 0x269e4d382a081b3 0x394e2818133172d 0x66c596808d13c9) (w 0x395609f8a748337 0x140c28a88e90ff6 0x4cc5098e529caf 0x287470c83549ca7))) (q (q (w 0x1c2438586fb13fe 0x396e1f68b649cb3 0x1e5a72ec44b109d 0x17d42c38715172a) (w 0x16ec72e839f1822 0x23c447a88f30896 0x23b445f85e90bda 0x229c47d83731086)) (q (w 0x6ec302895f0c9e 0x17d62f788d311d6 0x1c5619e83411089 0x20723cbcc010cd1) (w 0xadc14f45f58bea 0x4bc095855d150e 0x1bec1a8835505ea 0x300612a837312fa)))))) (q (q (q (q (q (w 0x16ec69b83f10b49 0xe84384879b04aa 0x23ca1f8c373057a 0x179c47a83f10bd6) (w 0x229c47d88ed117e 0x21cc475881d0376 0x35c17d4d378bea 0xd4c273866b0932)) (q (w 0x1af437e8a4d143a 0x397e2818133136e 0xa92234c4691a61 0x1c2416b897d135e) (w 0x6ec1b9839f13b2 0x198471a860293b3 0x18d40198e0a9c6b 0x13e41fe89e509b6))) (q (q (w 0xc841dd852505d6 0x22344778e350b1e 0x48c57487fb08d2 0x2bf445388ef023a) (w 0x27641948c010f1e 0xad43d78d0311e2 0x9545468a8f0566 0x23b445f85e511e6)) (q (w 0x234c0418e5f11d2 0x6ec2fa88731a6e 0x257c3278605103a 0xc4c47588fb06e6) (w 0x38924ecc8a7111a 0x64c4e98d2109fa 0x23cc35d8a4913ce 0xe844d087090e22)))) (q (q (q (w 0x276447a82bd0896 0x234c0418e5f11d2 0x6ec2fa88731a6e 0x257c3278605103a) (w 0xc4c47588fb06e6 0xd422fac8a7111a 0xb3442249a184aa 0x2a3403c87af059e)) (q (w 0x10c44f649d38566 0x15f43fd85a70a2a 0x1ebc0d0829f03a2 0x1e408e897d0f36) (w 0x2a3462b870900e2 0x9541b988eb0742 0x176c69886028863 0x18545f0865b0b72))) (q (q (w 0x28741a882d71602 0x1c2438586fb0f36 0x23bc1948715073e 0x229c12a888d06e6) (w 0x1bec5d6835093b3 0x7440cf4a8f8e12 0x37c408e8adf15fb 0x229c474850307da)) (q (w 0x34c6194be191d6 0x2bf2069c35506a2 0x152c28a87fb027e 0x2f84069870113ce) (w 0x1ebc4ec8a8f073e 0x10c415d82b7056a 0x23c4479825513a6 0x1794598887311a6))))) (q (q (q (q (w 0x23b42f485e71a06 0x23ec1b988eb0626 0x17d4302895f114e 0x7544f24431911a) (w 0xd0c5d0819b0276 0x7343fd87d70f5e 0x10c40d381c50396 0x22342fa895f11d6)) (q (w 0x68409d8cc48863 0xe7c0e88cf10652 0x16ec0498e5d1ade 0x234c47987af0896) (w 0x23ac2f785ed1c3a 0x17d445388fb06e6 0x274e21888f5111a 0x23cc2f58e5d11a5))) (q (q (w 0x21cc15e83a107e2 0x23ac47688bf13a6 0x23d445388fb06e6 0x2d7c5b449d38862) (w 0x4741a986fb0f1e 0xc84192819b05ae 0x1ebc1a18e571742 0x69c0e581cd0fae)) (q (w 0x23ac2fa843113a6 0x257c45388fb06e6 0x190c478419b911a 0x66e0cd843191ee) (w 0x346a2fac0670185 0xd4a4e9cb69060e 0xe8438486fb175a 0x380419249d98266)))) (q (q (q (w 0x37041f18c24951f 0x38ac1f18bc496bf 0x16546094bad9b82 0x18bc1828d0a97c3) (w 0x2f242e54c01841a 0x2f261f6872e8b97 0x2912609c6550bed 0x1c2453086fb16e2)) (q (w 0x16e45aa4b718742 0x160c4fe85f709fa 0x190c53488f71b82 0x2982612c3a10e1e) (w 0x157c5b84bad975a 0x34c61b58b7191e2 0x390c715852b1715 0x1fec5308d378c46))) (q (q (w 0x23c42af8b7106e2 0x95447a82bd11de 0x18bc6854d6f91e6 0x75402789e49c03) (w 0x382e678819f0346 0x348270ecaa50b4d 0x279c2e988f71a9a 0x309438887150c86)) (q (w 0x2eb2612c88d0742 0x34f43fd83a30652 0x257c612836b06e2 0x234c47882bd0896) (w 0x17942f5887311ea 0x2eb645388ef0bda 0x30961a082210649 0x35e26a6c88d1c42)))))))) (q (q (q (q (q (q (q (w 0x1d5c4b9839f0652 0x188c56984fd1a42 0x22341b58d4d14c2 0x257c2f788d311e2) (w 0x17a447a88eb0336 0x34de4778d369a9b 0x2cca712c5831b81 0x25cc534839f1c7e)) (q (w 0x34841b887570ea2 0x34dc2dc84fd0ff6 0x35342188d051c56 0x84c2f788f511a6) (w 0x23ac5d688a70bd2 0x298269bc19b12be 0x38841a085911b82 0x13f42a54d4d911a))) (q (q (w 0x17643808b5513ce 0x2f4c16b838f06a2 0x3534530836b148a 0x157c5b882bd11ea) (w 0x9544af888d11e2 0x23cc4538d3710e6 0xdac475819b175a 0x17f438a8dc096e3)) (q (w 0x29843118d051772 0x229c44688f11ade 0x257c69b887316e2 0x66e0cd88eb175a) (w 0x1fec3eb8e0b0f5d 0x7140e581cd103a 0x23ac0cd81a70376 0x2dc64c98c108337)))) (q (q (q (w 0x38f25d6c083136d 0x234c69bc46303be 0x64c6f980830f5e 0x2e5a6a6c8ef0266) (w 0x1fec16b8e0b8a16 0x38860998d4d06a6 0x23dc306850b16c5 0x353471083530ff6)) (q (w 0xbd46394d4d8266 0x1ebc1628ab498e7 0x2b24232846711ea 0x1fec0e98e3d0882) (w 0x1c3c72c8a690a16 0x26ea232c37311de 0x12143d78e4f00ea 0x14844ee84f703be))) (q (q (w 0xd5408e81230ff6 0x954477897d0df6 0x19ac24e82fa9c43 0x28741a980e502d6) (w 0x1c2438586fb0d6a 0xbac5bc40e58a16 0x23bc2eb8ac8893b 0x17942af8b6c8d6b)) (q (w 0x23bc7218b8a96db 0x1c545474b798c46 0x7643d74a8f911a 0x47403880790342) (w 0x38d61b98c57151a 0x381e71a8e0718ad 0x20c1aa8a05136d 0x381c71b881d0266))))) (q (q (q (q (w 0x21cc46988f304aa 0xdcc2f485e70bca 0x381e2ba85f6940b 0x1c3c3cd8a69161a) (w 0x38fe2dd8c110e12 0x1ebc721cb8f1591 0x2e143fd8e3f058a 0x234c47983ed0b76)) (q (w 0x23bc2f785ed11e2 0x1192727ca0511ea 0x23cc71f8aad09c6 0x207450e85eb11e2) (w 0x1c2c1b989ff1a9a 0x304438486fb0d76 0x23d47278873057a 0x2b7c0724465940a))) (q (q (w 0x74c072c7d70ff6 0xc4c453855709ae 0x2b7e474864f111a 0x1ebc233c4671591) (w 0x2e1c2bc82a300f2 0xdcc4778adf0882 0x190c608870912fa 0x281447a82bd11e2)) (q (w 0x66c47d88e912be 0x14cc0724adf914e 0x229c4778ac909ae 0x23a4327888d0626) (w 0x234c478864315be 0x27fc6a6881d08ca 0x1c2438586bb0df6 0x393c43982bd1822)))) (q (q (q (w 0x66c4748a0511ea 0x257c45388fb06e6 0x15f43cd8dea81cb 0x9546088b710e12) (w 0x23d447888f3057a 0x17bc2f385eb10e6 0x38d46fe8a8c88cb 0x38845304a0586e6)) (q (w 0x2a141524adf86e6 0xd4437f86e716e3 0xe7c194832105ae 0x20740418adf0e12) (w 0x23cc12a8a051c6e 0x17a42f2887311e2 0x257c1b9819b111a 0x23ec23288d301ca))) (q (q (w 0x303421d4adf914e 0x15e42bf868b088a 0x64c15180cd0436 0x111615e808313be) (w 0x384c5c3c5790545 0x155a606c2bd00f2 0x7646a6c4671c72 0x111440e8c0d0f5e)) (q (w 0x1aec4be8a4914d2 0x2814384870f04a6 0x21cc47882bd1822 0x23bc45f85990bda) (w 0x234c27083731086 0x181c17d444588ca 0x48c58d8353019e 0x14643d781d9103a)))))) (q (q (q (q (q (w 0x11041ec844f0aae 0x17dc27e849b082a 0x29a45568669156a 0x1c3c35d86fb143a) (w 0x22fc60887090e16 0x151c446831311da 0x234c270864f06e6 0x111447985bb08ca)) (q (w 0x229c0cd895f01ca 0xbee56f88f511f6 0x48c4ee81df0ff5 0xb5c27e8353023a) (w 0x298450e8cc7155a 0x23bc384870b0df6 0x1bb416d446591e2 0x2c6c3438353019e))) (q (q (w 0x1f5c3fd8c610246 0x210c47681e103be 0xdcc0cd888d0626 0x146637d86bb114e) (w 0x3842233c4670aad 0x2ab43348c2f0936 0x190c28c878f18c2 0xdcc42188ed08ca)) (q (w 0x111447985bb0c9e 0xb0416188fb114e 0x1f5c15e887311e2 0x257c0728d4d03c2) (w 0xbec16287af11de 0x11160cd8adf11ea 0x353422281d91039 0x23d417d82c50f5e)))) (q (q (q (w 0x66c47780e515be 0x2de421840e592be 0xbee2f482130bda 0x207406c8c7506a9) (w 0x1a4c4dd80710106 0x156c2d3876b0dd6 0x2db41f6825511ee 0x1ad446988f111e6)) (q (w 0x3940cd85e70bca 0x282a06cc8a711d2 0x764442846708da 0x30343d78bad103a) (w 0x1c3c35d897d14d2 0x10c647783a10e12 0x23c42188e5114c1 0x35ba218c5eb11a6))) (q (q (w 0x111647982551a62 0x21cc06c88f50862 0x66c453895f05f6 0x387206cc8e901ca) (w 0x2eb447b86bd0ab6 0x234c4788b6d07da 0x20742f386b504aa 0x393471b88f511e6)) (q (w 0x257c17d8873057a 0x66c45388e901b2 0x78471940d981ca 0x21e43b585a683c3) (w 0x156c5f8865d07d2 0x9541b588f70c5a 0x23cc33c8b550ce6 0x179435a887311e2))))) (q (q (q (q (w 0x147c44688a70bd2 0x1c5471285f685f7 0x2d545348b030b72 0xe84530870f0c46) (w 0x17745474431911a 0x19e4316862f17f2 0x10c41b58e5115da 0x229c2f785ed11e2)) (q (w 0x257c17d88f50a3e 0x11960cd80e501b2 0x19e431685ab17e1 0x147c1b58e5115da) (w 0x147c45388f10862 0x3644af82fb11ea 0x21cc222819b01ca 0x66c45382fb08ca))) (q (q (w 0xbee4af80d901ca 0x1544218c6590ce5 0x2b4c71544458d6a 0x35340ef88f114c2) (w 0xb1415e87af10e6 0xbec159844511ea 0x23bc06c851f12be 0x1f5a06cc0e50336)) (q (w 0x11ac71e40e5838e 0x3943d742fb8a5e 0x69c477846709ae 0x6f426a87d681cb) (w 0x146c28e87fb0776 0x257a222c8ef0a42 0x3960cd80d901ca 0x2fcc232c45d19a9)))) (q (q (q (w 0x37b40b0815d0016 0x67c5bb8bb11c2a 0x383c40e81a7111a 0x11160cd80d9088a) (w 0x14bc68a8e3d12bd 0x71c0de87af0ff6 0x23bc07284450fae 0x36606c81a70336)) (q (w 0x2faa072c25f1b2d 0xa2c0c4419b84ce 0xd9442c8368888b 0x1a14357813688cf) (w 0x11b65cb86bc88d7 0x64a24dc6431279 0x12c44c1451992ca 0x10e2258cb230a96))) (q (q (w 0x1d2c3628a491b6a 0xdfa28dc54f0eae 0x191449d45518c6e 0x140c335455b8c92) (w 0x18be03a89de8b57 0x2ae30786110155 0x1ef2317c2bb0c5d 0x18de54b87ad0896)) (q (w 0x136a35ac07f18b1 0x1bb633084a507c6 0x205238ac0791791 0x20c0ca48439aa2) (w 0x36e2439c0ff10b3 0x188c5c548798022 0x4c008815a910b 0xeec2eb8678914f))))))) (q (q (q (q (q (q (w 0x1a3c2fb48d3978a 0xb34167881091db 0x260e52f892c91ef 0x27761b18a3104e1) (w 0x2a3236fc92d0dbd 0x3632502c2bb00f2 0x16c45ea4a31870e 0xaf45ab45b180b2)) (q (w 0xc7e0f9831e951f 0x244a54bc6430e39 0x2b8c6904ad38c86 0x2b8c5994adf951e) (w 0x1e046904aed9a42 0xfb458f47818896 0x1f0c28187b09667 0x2db669d883096af))) (q (q (w 0x2de6403837d1299 0x2f264038125120d 0x34844f4c9e91345 0x1e9c32587b897ab) (w 0x242c320888e97d7 0x2c3e5878c8497e3 0x143e289850f0e3d 0x1532289c6411015)) (q (w 0x4747114bf989fa 0x4cc2584c0d8e12 0x31d62268c6e8963 0x24fa663c7a71142) (w 0x19243dc4cd58c92 0x34ee32489029a63 0x1fe26a6c38d1b19 0x244a6a8c8d50252)))) (q (q (q (w 0xc926b7c0d90c92 0xe8c10a8d8d8652 0xdcc7294db98546 0x18f43dc4deb8dfa) (w 0x192c4584ded8f82 0xe8414e83549bfb 0x200a14ec7110e02 0x1fca708c7f30c96)) (q (w 0x352441745138a26 0x29842ad88f09c2b 0x298669887ae8ab7 0x61a2fac2cd0be9) (w 0x2c0ad4e1d80ce 0x268c5bc4e218012 0x365c6d74b79873e 0x5544204e238022))) (q (q (w 0x18ec3e04e2582ae 0x340098dd29c67 0x38d618388109ba7 0x57e004800b02bd) (w 0x60a71bc36b0531 0xe3470e4e3f80d2 0x3ce07981829c3b 0x375a726c0f10235)) (q (w 0xe2c0c24e4f8576 0x7dc18f4e5181e2 0x395e28184b0863f 0x37a272cca991289) (w 0x240a18bc3170632 0x253a18cc88f0c96 0x18ec471449b8936 0x397e31e88dc9bd3))))) (q (q (q (q (w 0x24ea730c5030ca5 0xa92731c63b0c7a 0x3412732c1ed03d6 0xc82733c5d3071a) (w 0x19a2734c33b05c6 0x18405f42ff85fe 0x39b631d891a9cd7 0x35434286af0269)) (q (w 0x1abe1f68804826b 0x39be0e281cd0f3d 0x39c646f85bb11c1 0x2cb2739c95d0305) (w 0x4c3a44b2d8276 0x1fe273ac011001a 0x13fc38f4e77838a 0x39ae01c8e6a9cf3))) (q (q (w 0x241211dc23b0f45 0x60a3d1c9470a06 0x2da273dc3910526 0x16e456f4e7d8c46) (w 0x9545a34e7f89fa 0x9543b38b64968f 0x3a0650386668ecf 0x3102143c28710f1)) (q (w 0x371c44e4c418c8e 0x280c2754dc79882 0xfb40928b9e9d07 0x20a46f987ba9d0b) (w 0x6bc6de4df39166 0x235440f87fd0106 0x27e46424e879152 0x2cf44154c858a0a)))) (q (q (q (w 0x1bac36282a30326 0x3a264088e16967b 0x10b2188c3110c29 0x250205ac0b9016a) (w 0x205a05cc8b504aa 0x20c2216c8a50106 0x190c49b4e8b956a 0x1e7c64287b09d1b)) (q (w 0x37ce6f98904990b 0x1f1a747c1cb0fc9 0x1f82748c1bb0396 0x3a22749c7cf0c96) (w 0x39d2744c0131b2a 0x1edc6e94e759252 0x1f140e4879e8f6f 0x14544054dcd9b9a))) (q (q (w 0x253428a88069ba7 0x374e6e989529d2b 0x1f1a74bc0310219 0x1e720e4c1b90392) (w 0x7260e487a1036a 0x23ea474cd3b11d1 0x26b447a4cd599aa 0x1f940df880691eb)) (q (w 0x239c738866c935b 0x64c39f8d2e9a77 0x61c25680f48e7f 0x204452241878302) (w 0xe561f18394895b 0x3704635859309b5 0x12e40168ab089b7 0x31ac59d4593864a)))))) (q (q (q (q (q (w 0x22ec099890c9d33 0x15044c389889d37 0xf9401d49878a9e 0x3a7e1da84de9d3b) (w 0x261c4c4863d0f81 0x261e35d874b0a9e 0x3a86471844d0f7d 0x22e44a98e1f1015)) (q (w 0x336e0418cda9c3f 0x3a8e45d8255128d 0x140c6e98d1f1215 0x126a68fc95309fa) (w 0x37a4472449b9cc6 0x37a632189389ba7 0x190c4714ea59292 0x11346764ea791ba))) (q (q (w 0x190c49f4ced8e96 0x20440068a109d53 0x440068d989d57 0x12e41ee84de9b33) (w 0x33ae67588a89d5b 0x3abe2fd85770871 0x4963fa81251151 0x2924151857f0871)) (q (w 0x3ac63be87730dd6 0xc92759c2bf19ae 0x2c5a6bac3211aea 0x17ac47280830896) (w 0x3ad640581af1296 0x1fc275bc4871205 0x273c1504eb9857e 0x3aee31e8920939f)))) (q (q (q (w 0x23ce49b864911e5 0x2431a815d0349 0x164c19284870456 0x2ab44834ebd9742) (w 0x288609d8a209d7f 0x3b0640186490ff5 0x4ec761c635063d 0x2e84762c19f0346)) (q (w 0x3b2667e81a29d8f 0x3b2e481863d1215 0x121c0a88a5f1bb1 0x30c1f0803a9d9b) (w 0x1e447243e1817a 0x37143df4ecf8f82 0x3b4604d81a49b8b 0x360a704c1d11c11))) (q (q (w 0xb7c6144d83867a 0x2e062968b809853 0x36da6c7c20d1b1d 0x15a42e34db785da) (w 0x18be0db862e8b8f 0x172a0d5c1ab1d09 0x7ec72545cb8ad2 0x346e5328d1a83f7)) (q (w 0x351a4e9ca6513a5 0x18a45c04d478766 0x2d3e0e28b4e9703 0x102a725c0531979) (w 0x29ec24884a1076a 0x54c67c8d4a8817 0x29745de44918332 0x3a16146887899f3))))) (q (q (q (q (w 0x1fc2634c12918d1 0x16a42af4ed38b0a 0x2abc6b38ab08b53 0x13c6bd8ec29acf) (w 0x2452761c19f0346 0x3c7254ed58b76 0x13cc1758d269c97 0x2c6a76bc61909ee)) (q (w 0x38244264b1b81fe 0x13765ba84dc9db3 0x38ba5bac1291019 0x6a4403452f8a5e) (w 0x133c5fa4e2f9056 0x200c0948902899f 0x3b6e17381f697eb 0x1f844018b1b104d))) (q (q (w 0x24fa58dc8f11162 0x38bc3f24edd8c7a 0x24e415f87b89c5f 0x16242c3898c9dbf) (w 0x387e70f891a931b 0x27fc1a98b9916c5 0x2d745604b998df6 0x2ddc0ae4b5d890e)) (q (w 0x121c2794ee1833e 0x3b5c5738b3a9dc7 0x410f4ee5890e 0x7bc363855d0daa) (w 0x15942b48d388003 0xa0417b822f0002 0x26ec5a38355054a 0x1bf455286e704aa)))) (q (q (q (w 0x609986bd0d82 0x2d1a0f7c9bd1051 0x3b4c3d0422f85ae 0x34ba140c82f1042) (w 0x141469082f79402 0x4a469745658252 0x20c0008bac8dab 0x26f62538eac8003)) (q (w 0x280624582eb0c2e 0x30269cc63d0e39 0xa7a0bec0c502fa 0x73467b4ed3857a) (w 0x3ba60e587d09dcf 0x357c5fd82ab1625 0xba41098ce71b16 0x157c6148d5e9dd7))) (q (q (w 0x2cd60a782e9166a 0x2842232c4651af5 0x3bac5084c2985ce 0x354a775c49b05d2) (w 0x1c4446e8eed93ce 0xdcc49b8dfb0bd6 0x24fc49c87e107e2 0x26ac31e88c7123e)) (q (w 0x28ea777ceeb00da 0x69c748846516ee 0x2a446ce4eef9dde 0x140c3858903143a) (w 0x16ec1b98c4b1bf6 0x24fc49c87e1126e 0x17b42af89ab0c7a 0x3bac4af849b1dde)))))))))) (q (q (q (q (q (w 0x69c77381a29523 0x2c960498b249bf7 0x3b9e2818bd70b55 0x3bbe19380e1180d) (w 0x13f424389951561 0x30d449b86531206 0x247c49f83f106e6 0x26d44d5863d118e)) (q (w 0x382438e4ef1857a 0x200c3dc882708ca 0x7140e681bb0c7a 0x126c0368ef1034e) (w 0x121c6ad4ef19dd6 0x18f432985031206 0x3bce4d58373136a 0x3bd63dc8b25104d))) (q (q (w 0x3bde0e681bb0c7a 0x3bc477b8ef31db9 0x2a465488eeb0936 0x2562775c1471855) (w 0x112c21a4a919522 0xd9c1c38e22886b 0x3bce04981e89de3 0x229c1108cd917f5)) (q (w 0xe0c1c38157009e 0xba41338da706d2 0x3bc41318e22914f 0x3bc643e849a9c47) (w 0x7a233dc5b90cf5 0x67c043805118da 0x92c65b4c6d834a 0x8546c689a2996f)))) (q (q (q (w 0x53c0a287ec9b1b 0x52c09e87549def 0x264e4c983a09df3 0xcdc4b689651345) (w 0x18f470a87e11206 0x25cc4d14efb9356 0x153c19b89e89dfb 0x200a4f4c63d0fc2)) (q (w 0x18f445889031c62 0x255403689e9039e 0x258452b83a093d3 0x1d5c3a8897314d2) (w 0x32ec27c84fd0a9a 0x14c4aa863713d2 0x67c0d280870136 0x1a2c2298e7892c3))) (q (q (w 0x27a607c854f0a96 0x1c444f3897f08a2 0x240c19b80fb1346 0x231c48f87e1104e) (w 0x1b477d863d10a6 0x2f1470e497f807e 0xe605f82d10072 0x262404581db00c2)) (q (w 0x3bf265dc9210882 0x153c5ad87570caa 0x32ec46e4e31857a 0x317c4018e310896) (w 0x22c4481806d057a 0x3bc44b0897f0c7a 0x295c4fe4cbb9522 0x237273cc4fd0a56))))) (q (w 0x13e41f4840319b6 0x18f441382bd1cf2 0x1b454889611976 0x3cc1dd49619de2) (w 0xe422f845b178a 0x1cc0610116 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,411078048925814595148352666896638757109794),(28,344405636788765221904144039516309688557707),(30,616559126632667573607080247431),(54,1425454),(55,544755278406032920444406988938),(85,9187573052623585460403),(90,71334740848004539675189385),(92,8855491099955487432747),(105,52174511276858908223245567086349860904),(108,14362820694),(114,68915671624574580175495336),(130,1876150),(140,309519165923789295375412863002),(146,8043618171433854951451),(147,9335174031210079281335),(154,1683603422718953213516427619811334),(172,837756402579759239),(175,981886983952621703),(190,62871116281940435107168392),(195,465519862336850895076083253388),(203,18136064199188363872485390),(205,846779546028187787),(213,34156102417216046910119953),(216,1008885483583037465),(228,711652313672720417),(234,87421443252359),(240,1026944424863801489),(242,10603913246),(247,747786512751789650465547075598),(248,194621209362531),(249,91819019944070),(250,94018043199622),(251,98416089710726),(252,124804368777350),(253,111234457600773039487164461),(255,14905419600110310195234),(256,14362591262),(257,95117554827398),(258,99515601338502),(265,1859759),(270,10846928735012546469894),(271,10847144912192706764806),(276,1661890388665163808),(277,95668787273862),(279,94907281256061970101428255),(285,11678310537),(289,12215107614),(300,163425616307353245215308726278),(301,2150183021712667094620374800023562),(302,747805852612901954708832616486),(311,16926990832643292876972046),(312,1053937981860438154),(313,1053944578930204810),(314,1053944579064422538),(319,7383693401798483610300883088785451),(320,5030592226601097161536539841527838),(323,1026919682966642856),(334,129357276573792385525563407),(360,594274089419844137426158207116),(361,131953275027600),(362,1026944424327389391),(365,11289920813158069854226),(366,11289920815357093109778),(375,837769598330101906),(376,1089973376486105234),(379,13023883251782714515482),(381,75264524628598619060306077),(383,14020088505350335438901),(392,1094498966950027442),(395,23878388113937700028153887),(396,14631223386),(399,828762946549137542),(418,1753270),(432,6936818042713054355603),(457,138551150198940),(458,15638061224),(470,123155906691105),(483,12027664488512367419398),(487,1914091971288039472),(488,8412701700842472407194),(493,15200585535083281694728),(496,435805674616520401644369838214),(499,70427603630808318149271692),(504,2535581007247792759327057645002784),(505,12175328513094859710474),(506,12175328519691929477130),(511,871585958027166108005140537423),(517,599233709255209296722970951818),(534,7600896314764337471503),(536,1139547610761994460),(538,100949475383920686996774982),(546,66497856833793073716871316),(558,101716503879814),(562,6752292045284460093574),(563,9298001285247925452954),(564,1085492868750647441),(565,1825580289944514897476308764278790),(566,710651031360953757292124667930),(568,1085491220019667089),(571,16912924796),(575,12470512451469814947858),(584,4908875494824631283617992176525458),(589,2031858),(590,1094498968963309715),(591,118211795869831),(593,1135041812513841332),(598,626472924476817994559859818664),(600,29319845736439718850330655),(615,8892357587952867737753),(616,136904500150425),(621,5132066197314019215469570044534936),(622,74961702814824861019668632),(630,9335174031210683580598),(647,123314123386407213708361757),(649,136351656935452),(652,1445673074652561422),(653,29319661219454985995280398),(657,1139536064883155144),(658,1026942225773822109),(663,8301994203254759858316),(671,1135030266232520860),(672,1585329197751205905),(673,9298172442926029996188),(680,2515266397298923014271456770277404),(685,1982678),(686,282280554095039643588122443794),(687,1917155),(688,1982691),(690,279806791223248854758038175773),(695,131957033336999),(710,13282196222757367775272),(713,968389382431506615),(714,16108036264),(715,74962293209714411527602344),(724,1941731),(725,14020088509750865256508),(726,102815075917981),(728,130305953980587),(730,4169450606599229530144),(737,8892357587952868188320),(739,277331515939561726010775109666),(740,2515288693821595256373964144181282),(741,307042983687456028022492430370),(743,12322934001327489499150),(749,1085495067303846033),(751,626471413208890032881357258924),(752,1135037413930401964),(753,1135039063399170237),(762,72845455256526777952116878),(767,9335174031210213761239),(768,133603213639863),(782,9298249016208954138736),(783,13724918087124272185396),(784,13724936101522781667380),(787,1121529913046163637),(791,270241818246037521),(792,9335156008563756302517),(793,626472622208523650349258932396),(794,101167351849095),(795,1080977169931051089),(796,1135043461982617780),(809,4612231007314788188192),(823,136355885326525),(829,1139544860908814445),(831,14351864145614343323654),(832,1860046026913169450),(833,14499438098204019736582),(834,14647012050793696149510),(835,14315123789751604543522),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3023169),(840,3514655),(841,3547451),(842,309519165923766794971811274812),(845,3318025),(846,3219725),(848,3186959),(849,3481873),(850,3514641),(853,3449113),(854,3547417),(855,8633778838071021232156),(858,1002758937318736161087940681743),(859,3514653),(860,3547421),(861,3383583),(865,1008924526245576761),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,3187043),(871,3186983),(872,788217906391629963),(873,11031603344631304355874),(874,104576031414278396255363101),(876,3350823),(877,3219763),(879,1089970077414260850),(880,1445681871819423758),(883,3481903),(885,3547439),(886,75264635291046463315312792),(887,14647165200672710262850),(890,1080965627274182828),(891,3383607),(893,3383611),(894,3416379),(897,7933036814230610911367),(899,80273610948675),(905,4169432579003828797472),(906,264946674421302474197661204497),(907,16617114724944771795730637837180223498),(908,80273610948709),(909,711649014735487006),(910,80273610948710),(911,15052993570294320398402),(913,1089951383434608754),(914,262473514573395310948597170186),(916,34156139369251542462447686),(918,3481935),(919,24181431311148993462222862),(923,2892119),(924,3449175),(926,2842945),(927,264946977058585738679398121486),(929,3514715),(931,1139547611231568050),(932,1080944184179867760),(937,1121529913046130866),(938,702641815480746012),(940,1116972981198831736),(941,3383655),(942,8855364996965891448886),(945,37783101309053563100954672),(946,32644945066125572801159182),(947,264948790484262715057731133471),(952,1053922586415644778),(954,133605830336563),(955,13825138766),(956,76473708765672976156090523),(960,34155991763780352463994912),(962,26296350451642499535708185),(963,3449209),(964,436892596644823057),(965,11585118278274758623261),(966,134156727959762),(968,209463475404880),(969,37783211994004011390222362),(971,114857140170669537115316284),(973,3383659),(977,9298212975316300472413),(978,2974049),(987,810742502202146832),(997,684627416971264024),(998,125359158288584),(1015,100617260490887),(1016,4169432588349140631569),(1032,1026919683100868776),(1033,2434178864865468816020628893401122),(1049,100617193595046),(1051,819735405792378934),(1053,837749804301860922),(1054,1441184320109936669),(1056,927821796849270862),(1057,7600878300365559554063),(1058,963869287847886934),(1060,8855274911783164182555),(1062,1008886590141939808),(1063,176478126473248),(1064,7822338331537795268742),(1066,116010759078035),(1068,10551893420373096783894),(1070,8633918497494601515146),(1072,1053958323832209555),(1074,4169450593402606714912),(1076,1135006073687965820),(1078,1121529913046376658),(1080,8965964399367460831366),(1081,86441406191725022686732313),(1083,1562782060006162458),(1084,1026919682631098536),(1085,1585335794820972573),(1086,1094477526070575238),(1087,851282596369686674),(1090,76473745663672971553325268),(1094,14362787926),(1107,5132051337498636936644635561001099),(1129,76473450448206100000374941),(1140,14631485530),(1142,1445717610041507888),(1145,15705227370),(1146,136355549724784),(1147,8892357563211104788625),(1148,16644751542),(1194,95667176218673),(1195,12322934001327489499206),(1196,16107118704),(1197,16644964464),(1198,15302631633),(1199,2031830),(1200,337599988537556310382554578266726943432736),(1201,2031798),(1202,2629919),(1203,1445673074652561430),(1204,8892393620597372199057),(1205,157783945510944),(1206,10551947470165694996502),(1207,10201538584),(1208,16644833376),(1209,3547457),(1210,157783677075488),(1211,8264979067335235330075),(1212,1117015867118985368),(1213,125358755643545),(1214,3383599),(1215,337596333221415131884264561547696686243872),(1216,981886980193509403),(1217,15369650290),(1218,279803768724178316658479456278),(1219,10589548122967930314784),(1220,1080943082252017745),(1221,8855148803293056737310),(1222,18777475348516194467834805788690710562),(1223,1094477525197996179),(1224,15033376864),(1225,2213825487468602114080),(1226,1058466873409683663),(1227,12282380345),(1228,125358554357963),(1229,15704465514),(1230,1139544862318485724),(1231,1026937277300465809),(1232,11585037196439035723823),(1233,1441214006924009504),(1234,8855419025868775497821),(1235,1292559484488859662),(1236,1080949679992578107),(1237,16644522042),(1238,8855139800492855271457),(1239,12282380327),(1240,12482961466),(1241,1585329197751148561),(1242,1753209),(1243,10551947470165694996494),(1244,10551974509357457203214),(1245,11142315338119512449038),(1246,9150688565628375810200),(1247,8412728727934975844506),(1248,1094477525801844870),(1249,123705729622158),(1250,14630723674),(1251,2170465435547780508135207559380998),(1252,1441220604195176496),(1253,1135043461982617785),(1254,109962371203209),(1255,14508844018487257410519054),(1256,10551974489564368805902),(1257,76171514204273408931684519),(1258,139104596893867),(1259,1445688469694529562),(1260,455617246170844980279215652895),(1261,14508844000472858901004302),(1262,8633923006042299809964),(1263,2213825479221526577166),(1264,3121505),(1265,1094478076094898330),(1266,963850593868234838),(1267,3514721),(1268,263407994056807601638607268617857969764590695768735750),(1269,1445708812874547232),(1270,3579082725449796026397),(1271,2213825487468333629454),(1272,1860030631871299598),(1273,3579028681705249832974),(1274,24181431293134594952708110),(1275,136351656951838),(1276,1292586425543950368),(1277,3121473),(1278,436899745416740896),(1279,3383643),(1280,74962366942651357987012755),(1281,2842939),(1282,2914855805465093472273),(1283,3121499),(1284,1134987379708313724),(1285,1139536065151606984),(1286,1139531116141191322),(1287,139103590367388),(1288,100617260744838),(1289,1414228693312036890),(1290,16980418780),(1291,136353267761230),(1292,1657386792527921199),(1293,9335079442422691348680),(1294,3416445),(1295,136901480038553),(1296,932333094467510411),(1297,14315123807345938333762),(1298,16980418748),(1299,136353804435486),(1300,15100985497),(1301,102815075917971),(1302,133606032556210),(1303,16309330098),(1304,1139543211641364653),(1305,842270997189091467),(1306,1589797059895312398),(1307,1589797059895279630),(1308,120409073901710),(1309,100615112966278),(1310,96217939001483),(1311,102816082550923),(1312,113811198828698),(1313,136354475720800),(1314,1139547611231699122),(1315,120407261962387),(1316,3383631),(1317,2892111),(1318,3416411),(1319,24181431311140196295327758),(1320,2292167328366708793777896890294289),(1321,990912328639307915),(1322,138548934582331),(1323,102265051201597),(1324,1089973374874959933),(1325,2066251526631850164238),(1326,133055538421906),(1327,16309330130),(1328,14362476560),(1329,837756402579324955),(1330,16711983288),(1331,102816686727315),(1332,3481969),(1333,1135030266030686301),(1334,9335079442422691332250),(1335,1441182670238515217),(1336,2066251534878657216526),(1337,34156139382775536758947882),(1338,87421711761561),(1339,2974017),(1340,136351858475181),(1341,8634062630277010899082),(1342,4612208486565724749856),(1343,102816753819802),(1344,1445688469694595098),(1345,2213875032012842336282),(1346,12349530151),(1347,2089335797133173826439968242941962),(1348,76473524235186243129000075),(1349,11142315338119445266446),(1350,2213825487468602064910),(1351,13577312604388260962351),(1352,76171477301746722820530273),(1353,173177108299808),(1354,1053944579265749130),(1355,80273610948723),(1356,9150422825756194070571),(1357,1715904447336824858),(1358,113810192195719),(1359,136355885498548),(1360,16107880560),(1361,3481963),(1362,3416427),(1363,1026942225236975816),(1364,131953073455153),(1365,131951059410991),(1366,14020088508102268911676),(1367,118211594535055),(1368,118211594535046),(1369,1094495120404332698),(1370,13577366650333239574576),(1371,1026944424931451080),(1372,118211594215559),(1373,1026942225505468620),(1374,936862535503896711),(1375,134705476894920),(1376,125359426822348),(1377,851282596235452572),(1378,118211594543239),(1379,1013430876397363357),(1380,136904500322508),(1381,12281339943),(1382,136351858401432),(1383,1090000867967975594),(1384,117570471193471488694116358),(1385,15033327712),(1386,720663361889640587),(1387,133603213631654),(1388,1562802403186180128),(1389,1094477526070542490),(1390,123709823721632),(1391,34156139337732942140399648),(1392,1013397337668722827),(1393,3023201),(1394,9335110971468977643707),(1395,133605831188693),(1396,1094498968963555482),(1397,1013412731167121555),(1398,34156139369260889183739936),(1399,14430126281),(1400,1121521666642026703),(1401,8154384215269987958920),(1402,120410617782426),(1403,10551929440923711389721),(1404,1094498968359362743),(1405,1026944424126046361),(1406,87421711761553),(1407,1292566082363932698),(1408,133605831123122),(1409,139104597278893),(1410,8634067138824709456076),(1411,1441220603993653277),(1412,23879015370781403396653070),(1413,4169401060405050687502),(1414,13356005721448725102666),(1415,264946977058585738679398146062),(1416,32342381650910976496230442),(1417,134702725243050),(1418,3579028655864109285398),(1419,3579028655864109285390),(1420,87971601694747),(1421,708166386865487349836331925536),(1422,601707171482019217629267410998),(1423,12765709902292852490266),(1424,190771777732640),(1425,3579082731498653351962),(1426,96217938993297),(1427,1099011914909311159),(1428,13577312604388663763017),(1429,10551785325185745502233),(1430,716158662683533451),(1431,3579028681705518579744),(1432,1121529913046130869),(1433,104576695564622343550132250),(1434,76171477315259724014542987),(1435,837768498281513018),(1436,138554908754100),(1437,9298276039463033012434),(1438,8782877617357913024862267493269518),(1439,228704928890912),(1440,9298280542513306992820),(1441,986403780672577675),(1442,100616656593031),(1443,94904624852840169098043423),(1444,37782916774041237999452192),(1445,8966176069101918019757),(1446,986391134678106271),(1447,68725986754589),(1448,1292583126337929242),(1449,14430126151),(1450,1139547611231781084),(1451,9298140877039728304144),(1452,136901479940249),(1453,4169432588351288246304),(1454,8966176091094701007063),(1455,9335174031211018780849),(1456,1121529911972389045),(1457,12765561280206010277917),(1458,12765561280205473407007),(1459,1058466873409683661),(1460,1121530463741477031),(1461,29319845686895725909377038),(1462,9298140884736309698590),(1463,711647911263723535),(1464,11142662183460473749518),(1465,1558330689396105298),(1466,9297861642867312123931),(1467,10738720907),(1468,96723363809133159824875552),(1469,10551893412126692425745),(1470,11806425144171730042905),(1471,9335151511563212128460),(1472,76473524289237686672859340),(1473,15089999657227509891106),(1474,4612172457219889520669),(1475,11142306355109513519118),(1476,104576695564619044209549341),(1477,9003105606939157643476),(1478,133597307232307),(1479,123708816728209),(1480,1053937981860438159),(1481,2312442300053332916468614301057042),(1482,235851754373152),(1483,1032515441575152628765896966170),(1484,8377239354492949303023205873852442),(1485,24181431311140196295327761),(1486,981886983818403975),(1487,34155069322960886986653713),(1488,133603012305043),(1489,12281389107),(1490,1589839391898402848),(1491,136351656599606),(1492,2213861508018545573910),(1493,1139544860908806301),(1494,86441553765684210439553055),(1495,87971601719431),(1496,123705729687694),(1497,1445724207648178236),(1498,111225787599529900205940815),(1499,626472924366164552817562976456),(1500,1139544862318100653),(1501,4612208486017445126173),(1502,118211594018951),(1503,436899745416740893),(1504,12765628834750780817487),(1505,12766097217358431739983),(1506,1139536064882999453),(1507,1558361475721683018),(1508,8855419025868774957083),(1509,1441205211099496473),(1510,1558361475721682970),(1511,1139544311555875029),(1512,1139544311555596466),(1513,1139544311555612853),(1514,34155733486838174024327200),(1515,209463475404832),(1516,4612208489316651335712),(1517,176478126571552),(1518,1094477526070321287),(1519,1058466873409495179),(1520,9335174029557926109352),(1521,76473192009122789901680778),(1522,9298276040561604878514),(1523,436899745349632029),(1524,1135043461982617789),(1525,12214992912),(1526,96218006151303),(1527,73450176443267473141342355),(1528,136354073067610),(1529,101167351947411),(1530,981870487519322139),(1531,777500098112323837167787278395),(1532,1585388571379499040),(1533,1094477526137757862),(1534,133055739748507),(1535,175934276075552),(1536,9335174029561348661427),(1537,37782916796570231252451357),(1538,1139544862318362829),(1539,1089973376687325330),(1540,175934275977248),(1541,136904500240588),(1542,1445740694684819470),(1543,1441220604195176480),(1544,1441220604195110944),(1545,13577348635934797013040),(1546,1139539913106481325),(1547,102816619479187),(1548,130306826453197),(1549,57128644878783260614418486),(1550,1139531665762648237),(1551,4612122918172737536032),(1552,626472924476876542457211945160),(1553,932347937874485393),(1554,136901480013993),(1555,1139544861915447469),(1556,842273747310370950),(1557,8412701696994047139994),(1558,8265136760399987286172),(1559,15089945614031377539106),(1560,1012731670370424786612371341344),(1561,282280554205729115229634494482),(1562,4612122917622981722144),(1563,4612122917623048831008),(1564,6715331001493094449206),(1565,1360181098931675150),(1566,68725986689053),(1567,819740902477504566),(1568,1491059),(1569,37782510941179011878223904),(1570,14020088505352482938909),(1571,1058448728715903115),(1572,11843372707404541722672),(1573,544988887400284185),(1574,1445681871819456526),(1575,123615100291544634567647238),(1576,1441220603993825312),(1577,14020966716625668972576),(1578,14315123789751940145186),(1579,4611951757196500664346),(1580,122407096840658888262115334),(1581,1026944424931295389),(1582,13429788193594314203180),(1583,436899195593818141),(1584,1441184319908610073),(1585,14905419600110645796898),(1586,819754099772031030),(1587,1139531114798727325),(1588,3579078222949680152605),(1589,16309305557),(1590,76472823074230869007990923),(1591,37782510941179011878215697),(1592,119861130453138),(1593,282280555164973319511150526504),(1594,37782510941178462122401809),(1595,3579082731498653696032),(1596,6899902026121131114550),(1597,3579028681705518268430),(1598,1013430876330262673),(1599,1094478076094660755),(1600,846779546028318867),(1601,94905289007702009469853725),(1602,4421951574413229725848783705735182),(1603,2213875027614258954266),(1604,8966135548799832473746),(1605,986406529719754886),(1606,1094498968963571890),(1607,1094498968963571893),(1608,16616688737389691836617105506075492358),(1609,73450582456316567458594962),(1610,37783101309046964621672465),(1611,981868288160776225),(1612,1441184319573041169),(1613,1135039063399309484),(1614,100617260753031),(1615,1914088672081821738),(1616,8929061901823105974406),(1617,76473561110659443088392348),(1618,42041784876348427154792627861454028955),(1619,927828394320977935),(1620,1950085030084952102),(1621,8744666513181148037259),(1622,9187487473232193486992),(1623,9187564045973885231280),(1624,8670987648569556943002),(1625,8929061901823105974415),(1626,9298276039463032791218),(1627,6973639401789924311054),(1628,11806479189566281744401),(1630,599229175598864247485581377675),(1631,134156727959730),(1632,101715497132174),(1633,564568365914479103447768694928),(1634,828762948495360138),(1635,5111617873819429409602721307607087),(1636,14362927238),(1637,102816753819818),(1638,995415378779332754),(1639,13825917006),(1640,16107618416),(1641,15033876576),(1642,16913186940),(1643,13577312602188029493265),(1644,833262149740863630),(1645,34155733428288629485338655),(1646,1099011912359174291),(1647,8264857502583775559738),(1648,56524108186543937176166553),(1649,833262149002535047),(1650,64986588910333893383782544),(1651,134156727500975),(1652,1121529913046352057),(1653,8265123232005697019962),(1654,13023838208638473871374),(1655,12322906976431257542670),(1656,87971601817747),(1657,8301958174457740894356),(1658,1094492920776646790),(1659,788217355763310608),(1660,8929206034601488801927),(1661,96217939001479),(1662,824246152782291087),(1663,986391685037899935),(1664,62266099893248066233385094),(1665,1974499),(1666,1139547611231781052),(1667,13319008618069786681350),(1668,842274847292006575),(1669,9335151511563211866284),(1670,1139513522210095274),(1671,8633787863964255625246),(1672,6494042137350181625991),(1673,788223404620783751),(1674,1026944424327389329),(1675,9335115476167445512380),(1676,9334975841487306236045),(1677,76171514204273408931692711),(1678,990912328102027403),(1679,76171477279204534488146013),(1680,12987016787981905813536),(1681,13577348635934797389872),(1682,10604142622),(1683,7490215850328657715346),(1684,1139547610761617589),(1685,8892393620597372297385),(1686,8043492043707663343646),(1687,12765628834750780792858),(1688,9664389136),(1689,1139544860908757149),(1690,9187505489283326247058),(1691,9187505493131348123793),(1692,80273610948729),(1693,940910601039015841510602686524),(1694,794833976715789493584905240608),(1695,7305734908138730094727),(1696,134704335896755),(1697,9298212923638247186507),(1698,133606367969458),(1699,15101141145),(1700,10604191774),(1701,842273746303697030),(1702,1139543211641249949),(1703,125909115519128),(1704,8043708243427744768027),(1705,1585329197751590944),(1706,139103523446972),(1707,1026944424931451095),(1708,76473265944722270892425372),(1709,118211594281094),(1710,123159665287320),(1711,9298276039463032750258),(1712,8929061901823173083271),(1713,14362820666),(1714,4612208486565456117789),(1715,65894390214818169057697948),(1716,235851754471456),(1717,9298086833846011830353),(1718,37782916841612276182507549),(1719,123159665131616),(1720,74055635513298410416627854),(1721,118211325509715),(1722,73146875104243433854058664),(1723,309519165923789313519502458912),(1724,1121530463741477047),(1725,828762947488833683),(1726,1121523863249158325),(1727,8265069165717538734161),(1728,123706803478673),(1729,136904768413877),(1730,1116991675178483832),(1731,12765628834200420999194),(1732,13355924648408021327914),(1733,76171477315281164759933111),(1734,11806740428031483240480),(1735,9335169527061702738093),(1736,1026944424931418269),(1737,465521978879489530049099808910),(1738,124806650757288),(1739,8412557571359201657000),(1740,1026919682631073959),(1741,8412526040113757872262),(1742,1099011914909573335),(1743,309519165923789306371401580573),(1744,1012654900665982928595003260938),(1745,990912328102273181),(1746,68915671624569631903293594),(1747,1094478076094898346),(1748,68915671629080378624761991),(1749,8154424767462272884882),(1750,1121521114201645228),(1751,1139513522210095258),(1752,1094495120404078731),(1753,2213861516815712436238),(1754,10551929462364255281166),(1755,9003105611335123452051),(1756,96725208226775977787916302),(1757,927840490828922958),(1758,86446239585456102966550542),(1759,38884340828257813667862648739894386702),(1760,1139547611231748280),(1761,8265123242997524987979),(1762,8929151952371149299727),(1763,1982646),(1764,8633913996085943459883),(1765,1008905284121591904),(1766,702645114417979425),(1767,711654509138894875),(1768,225322920576877649162462814222),(1769,136355683876942),(1770,98967590600806),(1771,264946673646399610962649014289),(1772,1094500068475199642),(1773,12322780866295170981919),(1774,3367548648892260790728930442054176270729756678),(1775,1139544311555645621),(1776,1441214007192444960),(1777,1441184869798633497),(1778,1621361843598065703),(1779,8265069139324829949967),(1780,16107069552),(1781,126039482375448200147853343),(1782,16644177936),(1783,1099011913835569335),(1784,27808651491857247890653210),(1785,5801348568476083368658189708288032),(1786,7895918079570966880271),(1787,960679253586773158480243392546),(1788,1950111968992362521),(1789,788217355762933793),(1790,12482723895),(1791,123315045737123898500644930),(1792,76473745650166568704188588),(1793,788217906391629969),(1794,106390084321065885076029457),(1795,13577312604388663779376),(1796,87421711687819),(1797,1032515441575152628214060523546),(1798,1026944420635943057),(1799,117653515804703),(1800,12215091228),(1801,1657386792259280913),(1802,16644292638),(1803,8966135553199758000274),(1804,7708172341677700124820318760296474),(1805,10671472673),(1806,76472675437228434505547921),(1807,5111781306086415285293226949607455),(1808,981871590655615111),(1809,76472970648196653763477643),(1810,8080601748622762098766),(1811,12765583798204147130397),(1812,11584825526706189361181),(1813,1139547611231649980),(1814,9187564041576979857568),(1815,8855148809893817745441),(1816,4464621025927287398432),(1817,136349106462736),(1818,1103507265045233832),(1819,8707655931444491026493),(1820,1121521666642125019),(1821,1121521666642124957),(1822,9187505493131415257245),(1823,66498483964537087903039633),(1824,199567870754848),(1825,1121521666641600657),(1826,122406174417886809864421391),(1827,950361788171845811),(1828,1139544311153205436),(1829,73148092724462484783751307),(1830,6789217058629136621704),(1831,32342123247850964247633937),(1832,76472675473257231524511897),(1833,8458542304514273450104985848602655),(1834,120407194837145),(1835,37782510941182860168790047),(1836,9150639005139001606187),(1837,104576031414278396255363103),(1838,1445717609303105568),(1839,13825417294),(1840,4612231007314721079328),(1841,1982585),(1842,166029410197518),(1843,9335174031210683146397),(1844,133602945179801),(1845,515043810768819082324989821067),(1846,136354475171936),(1847,85771571437601),(1848,8855491110951476633678),(1849,68916483177718935928864908),(1850,1080962878159519856),(1851,927827291655487521),(1852,626464461110447757257936863264),(1853,5111711970866114490478215791067284),(1854,9335174031211018780839),(1855,71637008782007447731953696),(1856,1562817797959811164),(1857,1418683915904303130),(1858,1067478468093370536),(1859,5801308950768048777652101878333487),(1860,73450656238788712510881960),(1861,911200037070355696843114283038),(1862,15704416362),(1863,1080947480969617441),(1864,86871619936289),(1865,12215058456),(1866,9298239962829606887517),(1867,46528334586882875688620297865438298118),(1868,1135043461848514770),(1869,9298140900131283918875),(1870,92369178402950),(1871,1117015866649149592),(1872,8929151952371149709393),(1873,9298212957725321977899),(1874,16242311280),(1875,16242032718),(1876,16912449651),(1877,8412539555311089189032),(1878,9150593985088197378200),(1879,911224818389405779267588325390),(1880,111527207249060129654824974),(1881,279805884750195533073965260814),(1882,5030631863954619074666616045428762),(1883,1094492921111822426),(1884,4169432588349073522705),(1885,1876089),(1886,40379661600119122774009115155815981212),(1887,940906973449409311594649436220),(1888,14362574876),(1889,101167351988383),(1890,6789226065828525613202),(1891,8965946382770330919069),(1892,824246703410528401),(1893,16644784218),(1894,1094495120403980427),(1895,9150512881256066572303),(1896,113810125045899),(1897,1360149213027319846),(1898,8634085101539662078048),(1899,4929185149084113603470514470502556),(1900,67705712670180088998838368),(1901,842273747645841542),(1902,16912449657),(1903,1080943082251624495),(1904,8043618173639657226386),(1905,1094495670428688586),(1906,41875712506513727092880381938026922140),(1907,4612208489316584226848),(1908,837753100084658209),(1909,8412701696994047139979),(1910,1932106369059119136),(1911,1089987120784138406),(1912,1116995524207427718),(1913,67706302984011993777897615),(1914,788214054274711568),(1915,842258351797813276),(1916,6899798441129537486876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c0dd819f1a91 0x2fba4b0c96101e7 0x26d47318a0105d6 0x317c4014bef8a8e) (w 0x22c415e890317de 0x13dc246849a97df 0x1c745f782bd1cf2 0x25847788a910c7a)) (q (w 0x386a4b0c0f300da 0xa4405a4bef809e 0x2fc1688bc50776 0x76c21f83c90186) (w 0x1104225898911ba 0x25fc4da8e31097e 0x240c62f88030276 0x13c0268057057a))) (q (q (w 0x258431e88b11242 0x2d67788a9100da 0x13cc4da84871cc5 0x15c15e80b51cf2) (w 0x1b477889610c7a 0x37450840b59522 0x258431e871d0523 0x53451d40b5816a)) (q (w 0x69c0d18e1485a3 0x258402780b50376 0x1c7409c880292ff 0x1c9265dc1c50c7a) (w 0x1c9627484e70932 0x6ec4bf8cbb1c29 0xe205ac961016a 0x2d44ac403983b6)))) (q (q (q (w 0x126a4b0ca3d016b 0x25fe133836905d2 0x3ab2350c6a11445 0x11fc08384950212) (w 0x1a2c00387350d4e 0x25b44db801901a2 0x2c8c3ab84790d8a 0x42609985470a96)) (q (w 0x1c2438f8c611861 0x64458a86bb08a6 0x31843108656892b 0x288c4b987870b16) (w 0x19fc3ab874f0efe 0x125407c80fb13d2 0x4224ac133066e 0x387405f858b806e))) (q (q (w 0x1104044806103b6 0x18860c88b15130e 0x1ee46ea81db1c39 0x195419287f10442) (w 0x39a431e83a30652 0x162c05e46579cc6 0x1ee403081db1c3a 0x162e49082b3058a)) (q (w 0x112c22986a10109 0x1c444f3854f0a82 0x1c400c858b0cae 0x247c463803f0536) (w 0x2167318e690c7a 0x1c24044858b0cad 0x2144db86bb130e 0x12543f08e690c42))))) (q (q (q (q (w 0x140428284ff1006 0x240c099810909fa 0x26d401f86630626 0x214c31f863b1cc6) (w 0x18f4490891f118e 0x12564908dd8810b 0x26ac31e8e15010a 0x25844bf89b51cc6)) (q (w 0x1f82042c0b51522 0x14141628c4b1dea 0x200c52b890318be 0x4ec0a889ab0c7a) (w 0x23722c5c18d029e 0x195e22586218bde 0x11e427584330c41 0x17ea219c3bd0972))) (q (q (w 0x10d2310c3a30caa 0x237449b8eb70866 0x64c2f785ed1ab6 0x1d2c3628a4913fe) (w 0x153c4da8e630eae 0x18f44138657023a 0x21604280b50b16 0x38a219c4830c2d)) (q (w 0x122c5d08a01022a 0x151c4af8e6305d6 0x6060ed8180886b 0x21431e84350e39) (w 0x162e0fa8368886b 0x34e406f8d5b12bd 0x21621a8085016a 0x2d60e281bb0fd9)))) (q (q (q (w 0x13da21ac1bb1035 0x6ec41346578a56 0x2123a7c63d0d43 0x2fbc3a7477f81e6) (w 0x71467888028f0f 0x1e1c0d3863d0e3a 0x1c6a3bfc0850efe 0x2d40a0871b8376)) (q (w 0x2143bf874e8f0f 0x17ac472477f92b2 0x279c68f8d210fe3 0x30441f88711128a) (w 0xaf449788cf12a6 0x17ac72c835492b3 0x112c38488e50df6 0x141409489ed0742))) (q (q (w 0x22e444182bd06e2 0x15dc2bc89f492c3 0x11544728eb3130f 0x6943e080710136) (w 0x1d124f4c2bd1c12 0x1d9c274857d1952 0xf2422f843f07d2 0x3d40c484fd178a)) (q (w 0x1f0403880610072 0x2f3c5e98dd71ba2 0x24c42af89451cb2 0x252c44182bd127a) (w 0x4cc24d895f001e 0x27a441785eb1172 0x22e44ac89611016 0xe64a5893d1106)))))) (q (q (q (q (q (w 0x1b04534872d1d5d 0x117e2258bad0106 0x1bec1a982d71421 0xe41b583a10e12) (w 0x20bc099845f11ca 0x220c45c82bd13d2 0x242c4b0880b127a 0x37643bf894b1de2)) (q (w 0x1dfc498895f0936 0x202c0778a008073 0x3764071890b18be 0x257c24d82eb0916) (w 0x3bc445c80390eb2 0x24c42a38883057a 0x25fc01cc77f1296 0x97c110801288bf))) (q (q (w 0x299c4c78ad714fe 0x24c422f87590936 0xe7a22fc0390efe 0x218c08442ff85fe) (w 0x20bc48588b9119e 0xdbc1b6898c92b3 0x25fe53483a10bf6 0x153c3ab875112e6)) (q (w 0x263e2f78038931b 0x1d2c4ff8bcd1561 0x9ac4a249e99a42 0x13ac1f483ed00b6) (w 0x27fc558806108f2 0x153c3c4874b0f82 0x25fc360426b91ca 0x9aa4bfc6bb0e12)))) (q (q (q (w 0x27a4282880b0896 0x20bc4c788e50266 0x22e44af8039147a 0x1dfc485894b08be) (w 0x1f04162897e84d7 0x9ac0388089136e 0x4cc4f4850109fe 0x242c4c788e50896)) (q (w 0x252c49788cf10c6 0x20bc22f88b9127a 0x1dfc01c895f147a 0x24c44af849b1bb2) (w 0x4541a5426b8efe 0xc9c07182210616 0xc2e175848b1742 0x9ac3ac895f0936))) (q (q (w 0x378201cc77f0072 0x229c3a2888312e6 0x2c4c23c8d5f09ce 0xba44988b2715f2) (w 0x2392135cda706d6 0x157c22fc5eb13d2 0x14144af849b04d6 0x5140ab880b1216)) (q (w 0x4743bf894b029e 0x2392135c03900aa 0x202c4b085650bde 0x25144ac88b90276) (w 0x12bc49e890b0c86 0xfc4a5803912be 0x117c189877f04d6 0x252c01c895f023a))))) (q (q (q (q (w 0xa7a22fc77f1216 0x1bec37387091b1a 0x284416b8b470dfe 0x22e44418e59057a) (w 0x1414405813b105e 0x9ac485845f128a 0x1bfe3bf894b0072 0x24bc46788631319)) (q (w 0x3a724acc44b1172 0xf7c06180c103b6 0xe3414c85dd0776 0xacc15882211b0a) (w 0xfb45cf87c112b2 0x2f3c37f85ef11ca 0x24c42af894517a6 0x13c026811d127a))) (q (q (w 0x252c135895f00aa 0x4ec417850109fe 0x126c01c85051016 0x242c22f850312a6) (w 0x25fc5d646ff8efe 0xaf42f588e50896 0x22e449788cf10c6 0x220a4acc82f1216)) (q (w 0x1bfc4ac89618bda 0x1414280880b0276 0x24f4485845f09fe 0x1dfc4a5803904d6) (w 0x1bfe15e8a9288bf 0x3b5c4acc5271575 0x157c24d84871dca 0x3ad44b0497f9262)))) (q (q (q (w 0x5440a3882f12fe 0x1dfc135895f08be 0x1d62135c039023a 0xe43bf826b0522) (w 0x126c10986188523 0x1d6406f80dd0522 0xe63bf803904d6 0x20bc6788e090eb1)) (q (w 0x7340dd880b0f82 0x1dfc01c81a7038a 0x9ae01b80c08073 0xba41b4826710f9) (w 0x30a451d42918936 0xa4614880390bd2 0x194a22fca5d1561 0x1dfe281865386e6))) (q (q (w 0x1ee422682bb0e5d 0x200c0d28e0900e2 0xfb40008c69104e 0x179c55888dd08f2) (w 0x95430280390626 0x257c4d5863d126e 0x17a424d829100da 0xa4601c85e50072)) (q (w 0x258617588550c31 0xa442af849b1476 0x28ea4bfc0390bca 0x25fc24d895f0616) (w 0x2f8a148c9c50522 0x384190430b83ee 0x18f4329893e92ff 0x18f424a46539356))))))) (q (q (q (q (q (q (w 0xa46148849b136a 0xb4224ac5e91421 0xba424a42d182a2 0x3a0a4c6c49b0072) (w 0x2ac41ab83ed08f2 0x28442f382d711ba 0x26ac31e893704aa 0x257c148811d0072)) (q (w 0x17a44c689c500da 0x37c30c498d8072 0x2564772498f81ba 0x7dc02b814709e6) (w 0x32341688af914be 0x26344c7895f090e 0x1794148849b0abe 0x72c3ce40578072))) (q (q (w 0x34bc40d4291839a 0x69c0cf498d9052 0x53c0e28ef893d3 0x299e04a81a293eb) (w 0x1e1e05a81450f0d 0x28ea079c0f300ad 0x1d3c0d38bef08ca 0x39ba548c05701e6)) (q (w 0x37ec09c81a30126 0x15c079874f034e 0x6ec41240579522 0x2a4604381a481e7) (w 0x14667f80510349 0xe2549c3e91611 0x2e8c1a94b138bd2 0x2e863888701073e)))) (q (q (q (w 0x26825d1c1d302b9 0x275c64c4be385ae 0x362c3004bef84aa 0x9942ea8ace9863) (w 0x127c2498ac48bab 0x2c67c4c4b8016 0x32a60a88ed098d3 0x10ca65dc26706d1)) (q (w 0x122c30c44338c52 0xe3c685462985d6 0x347e66c834a99f3 0x32f600781571979) (w 0x28ea69cc3fd09e5 0x69427c848900a6 0x13e26a4c2d11562 0x1b826c2c3fd02ae))) (q (q (w 0x2c12370c9a3057a 0x53c5194d399a72 0x2192519cd4b05d2 0xfdc5604d8d8b72) (w 0x1a0612586809bf7 0xb5265ec4031979 0x116623084591702 0x2b02230c59b053d)) (q (w 0x32522cdc48714be 0x7043ce4e79889e 0xed42428b049d07 0x6f40e3879e9d5f) (w 0x3a0e74187c49d6b 0x3ade3de81c70fc9 0x523b1c2c50ec5 0xd1c5324ed7838e))))) (q (q (q (q (w 0x1d221a3c2110416 0xeea772c14b029e 0x1a3c1ce4ef19252 0x3bee06d80f49deb) (w 0x37c277ec14f15c1 0x3ad47414eff86e6 0x243475187149d07 0x1c564a387c311ce)) (q (w 0x251c4738d2f1219 0x2dd65ba890c9e03 0x221a203c41b080d 0x3afc4824f039bfa) (w 0xfb412a872e9d7f 0x3c042738ebe8e5f 0x1b2a782ca1d149a 0x9e42b58733046a))) (q (q (w 0x126423f8c1118a6 0x35b2399c39f0cd6 0x1fb44158d6d8b76 0x3c1e40f881b1052) (w 0x3c260db81ad0f3d 0x1f8c3ea8d6d0fb1 0x6a678381a91c5e 0x139a6b6c6411289)) (q (w 0x397c4724f0b8266 0x35b66b688989cbf 0x2082786c2551ba1 0x6c60e487db0362) (w 0x72644c864b126d 0x245221ac43511ad 0x7343d64f0f8376 0x35fc3b14f1191ae)))) (q (q (q (w 0x245c48a87b306e6 0x3c4e0e687b08ec7 0x2ab278ac0cf0ab9 0x20841b98b65140e) (w 0x245c47e89151b86 0x3c663a18ba09e2f 0x20a278dc1bb103d 0x1cf46974f0f9e1e)) (q (w 0xfb46e78df08e7b 0x3c7e0d987c49e3b 0x37c20d4c1a91e0e 0xfb4783c12906ea) (w 0x3c8e0e58e929e43 0xccc4a984cb0fd5 0xd3c2d285cb066a 0x27fc3cd83a31e02))) (q (q (w 0x1d2c1b7836d12e6 0x251c2a589fd0eae 0x170440945cb90ce 0x8d442d89270932) (w 0x303c55685ab0cda 0x139461a837318a6 0x27fc3ab897307da 0x152c3a68a1d0e96)) (q (w 0x17061b98ebe8933 0x241c2e0844b0f21 0x3afe3bf84989027 0xdcc1aa80d10e65) (w 0x215c099896d1e16 0x27fc50e8ebf1052 0x1d344b986c50d26 0x1cce2a587570e96)))))) (q (q (q (q (q (w 0x20ac22587911559 0x1ccc78783730376 0x20aa399c5471026 0x20ea3c8c9071cb6) (w 0x67c59681d50272 0x69c77481cd0f52 0x266e4cd89449cb7 0x3c8275fc5e900d9)) (q (w 0xdcc5024f0184aa 0x2e62792c2551e1f 0x303c53e87090c36 0x95478e4f2786ea) (w 0x2eb416b846c9e3b 0x201404181ad1b7e 0xdcc6e78f1d1052 0x378c07e896688db))) (q (q (w 0x36fe325888e92cf 0x14ea509ca13172d 0x28125cbc3af0762 0x2e342724f1d84aa) (w 0xfb412a89a10b4e 0x2e363cd89ff0df6 0x1c245c68c351229 0x1532794c3731822)) (q (w 0x33b6226807919da 0xa443ed81c70f65 0x1f0c15d87148523 0x11da38ac34d1ad6) (w 0x3afa6b5c1d11d92 0x1d143628f2b975a 0x284a796c1331a5e 0x284e384870b0df6)))) (q (q (q (w 0x27e622689f916f5 0x1b2797cf191a5d 0x21dc7854f318106 0xdcc69d48778266) (w 0xd4c3ba866a9a77 0x27fc349878f06e6 0x4cc78587758e8a 0xcdc6074f339c2a)) (q (w 0x3cde3a68d209e6b 0x34ba79cc48b05dd 0x34ba740c5bb1d02 0x394a503caad140e) (w 0x3cee35e8e538dfa 0x1564349822f0c29 0xfb469787670e8a 0x3f44c2422f8266))) (q (q (w 0x343c41541b5836a 0x343e2f6806c8ecf 0x2b645b24f3d857a 0x32740364ad98376) (w 0x3d0631e89529e7f 0x130c72f4f43927e 0x122c770846c9e8b 0x157c2f48b3b00da)) (q (w 0x11b6261834d0bca 0xcdc0de81291e4d 0x3c9e4a587e5100e 0x3b827a3c34d1acd) (w 0x3d1e1a68f470916 0x6a44a28f350fc5 0x3c7e0d68f1e8353 0x6a478f8f3d1821))))) (q (q (q (q (w 0x373c5038a131c2a 0x11b479383731e8e 0x3d1476584c3098a 0x130c2a984a509fa) (w 0x11b675d89308353 0x6a626181a91b22 0x2cfa399c7331e2d 0x246c4178deb0376)) (q (w 0x34ec0e58bd69d77 0x245a69dc8d70faa 0x72c6214ed59daa 0x204e40988fc9e2f) (w 0x281c0e880931631 0x1d8e48b8763122a 0x67c08e877509cd 0x3cca3bac1cf0abe))) (q (q (w 0x11e476587750abe 0x1dd626f855f1676 0x206c21a8deb167d 0x33f40e687b8886b) (w 0x194c31e81a319e2 0x2c664c8834d12c6 0x3b0c4aa83290739 0x33c467e89730bda)) (q (w 0x15244b187570346 0x252c48d844b06e6 0x13f40e785e51632 0x194a4aac4a509be) (w 0x3aec4c8874f069a 0x3b2c27e8e5f12aa 0x2e5c29f84fd0eea 0x2f8a329c1a9094a)))) (q (q (q (w 0x1d5c03686150d26 0x2f642a585e90c36 0x1dd61b981cb0e9f 0x235c3ea88df1a76) (w 0x139450189a092ab 0x184c30a847905ae 0x2e343c7866b0c36 0x280e48a837307da)) (q (w 0x3c8c3148cfd0349 0x1d2c08e854b0522 0xfb45c682551be2 0x1eec0e883e69633) (w 0x3ca415982bb0c06 0xdcc58c87e30396 0x164a58cc55f1406 0x2c640364b3f99d2))) (q (q (w 0x2c662af89550bd2 0x280c1b9876300d9 0x35e41948bca8ec7 0x1d5c3f181c912e6) (w 0x2f642a584990c36 0x3b2224cc3730c9e 0xa447918b8d8c52 0x13f424c8b97834e)) (q (w 0x1d8c2af84cb0c0a 0x109c210853f1632 0x2554252853b0852 0x6a432984cb0abe) (w 0x1dd4409449989fa 0x12643ec88fd120a 0x132c0d484fd12aa 0x235224cc55f0ca6)))))))) (q (q (q (q (q (q (q (w 0x3afa21ac8d7086a 0x2f0441447639406 0x1b43098bad08f2 0x27fc30185e90cb2) (w 0x1d5c3a582b30d8a 0x1d8c748854b183e 0x1d3a3b1c4fd086a 0x23f44828f1b06e6)) (q (w 0x126421a87330ec6 0x181427e84af0abe 0x129429d84270842 0x10d632984cb0352) (w 0xc8412586110b6d 0xa0c44580d30b26 0x19b4194832b0666 0x25cc3498a1d1796))) (q (q (w 0x152c4fe87570e9a 0x23643ea83730396 0x26ba24cc60511ae 0x1c455789ef0c22) (w 0x2244509811d034a 0x244c15e864b1822 0x33f43d9461186e6 0x18a408e8a05034a)) (q (w 0x16dc4488a130496 0xaf4308864b1822 0xdcc48985ed00da 0x1cce6788ec88c23) (w 0x69c148864b1122 0x244c2f289170c22 0x126627e84cb0932 0xc561a8831501a5)))) (q (q (q (w 0xc540f68f3d0b8d 0x314c33682350506 0x25cc3498a1d181e 0x2f643ab874d0ad6) (w 0xdcc2cc854b13fa 0xa443998f228507 0x132c27e8283034e 0x6940b781a2862b)) (q (w 0x181418a84988b8f 0x194c21a840f0a7e 0x6a429d84270836 0xaf44834315894a) (w 0x27f42f685e500da 0x1f6447e81cb06e6 0x132c0d484fd062a 0x245a18ac4350ca6))) (q (q (w 0x284c60885e51e7a 0x1f6c1b981330366 0x132c27e88fd1042 0x13f420782828933) (w 0x18465d68d0e8507 0xc5424c8e910505 0x181432984cb086a 0x6a625281a90a76)) (q (w 0x379402f869d0ebd 0x2354225890680bf 0xc563c889408507 0x208221ac3ed1619) (w 0x3d0a24cc8fd175a 0x2d92329c1a90986 0x3d0a34ec1bb1642 0x1964301474f8352))))) (q (q (q (q (w 0x172c2af82b30c26 0xfb427284790be6 0x27fc48688e7128e 0x1fac0e5854b0e96) (w 0x255a2e5c4fd0996 0x11e42e5894d16a6 0x239c4a383ed09ca 0x1d2c4ff8a49121a)) (q (w 0x132c3f581cb0a96 0x2e1c2fd45cb89fa 0x171c0368071057a 0x1844418475f8bda) (w 0x17944a6844b0ebe 0x1b14375853f121a 0x152c3a88a690eae 0x132c3f588e70396))) (q (q (w 0x1d3c2e5893f09fa 0x129429d840f084e 0x194c49a895d123a 0x2b0c33a41a98352) (w 0x18f440545cb8c06 0x20a2329ca5706e2 0x1d3e6e78d2f175a 0x35b233ac2930ce9)) (q (w 0x27fc5f885130daa 0x290c0e285128dab 0x1d7e1b88ba08a27 0x1d8e09483711be1) (w 0x24543ff8dc304aa 0x235471387f88eeb 0x6b4410479191ae 0x25c205ac0b50ffe)))) (q (q (q (w 0x3cba409ce150376 0x1fb441489f706e2 0xd3432949359b9e 0x255629a89708ca7) (w 0x20aa4d7c3af1859 0x1c4a4fbc81b0896 0xd5a501c9171afe 0x1b143498df304aa)) (q (w 0xd346e784e70e8a 0x290e12a8b109427 0x1d2a588c4c11415 0x144c50b854b0daa) (w 0x3b840d38c768a27 0x397c31483ed08f2 0x1b56681899b1ace 0x20fc6de80450211))) (q (q (w 0x27fc3a7898d09d2 0x1d5c3a583a90d8a 0x2d46e7854b1646 0x1dd428983130daa) (w 0x17a4036860509fa 0x12bc0d48a0f1622 0x1b562f28ecb069a 0x31da3a7c1a912aa)) (q (w 0x25ec1f68479172e 0x266c2368e5f155e 0x14e427e85c71a06 0x11434e47758a6a) (w 0x20fc40d8109136e 0x1b1430284af117a 0x3852022c54b0eae 0x1d5c3628045175a)))))) (q (q (q (q (q (w 0x13f44bd8e910a96 0x1dd4189806d0a72 0x2092022c5e912c6 0x15cc46d8925045e) (w 0x17a40368775008a 0x1b540d484fd0e9e 0x2c42022c5e51d96 0x6a44b8822f941e)) (q (w 0x279c5d046d5869a 0x39dc1b8854b0e9f 0x359a3bacd510ff2 0x1d2c4ff899b1786) (w 0x263659286370a92 0x34bc03e88570211 0xea436289ff1b7a 0x2c8c49a87570e96))) (q (q (w 0x263405a8dcf0a96 0xc4c1a68605095e 0x33f2084c5130eea 0x15640d2879f0c52) (w 0x169c676811d0252 0x15661f68d2f04aa 0x20144a082bd18bd 0x27fc3cd8558900b)) (q (w 0x37c22acc54b0e96 0x1c408e8b0b1352 0x15640d381a3033e 0x152a2acc25507da) (w 0x156405a8dcf05ee 0x1dd4084806d100a 0x11427e86d50a26 0x8bc25289af09be)))) (q (q (q (w 0x202a084c34d0352 0x27b41ce85fb0caa 0x29a42f6806d057a 0x15243ab875112e6) (w 0x256c72f86530896 0x11427e810912e2 0x4261a681a9045e 0x223c19282270109)) (q (w 0x25cc1cf8329065a 0x152c15e875700da 0x241c0e2837117ce 0x42448588fd0ffa) (w 0x6a41a684fd045e 0x6a44aa8085808a 0x27f41a78a348213 0x18dc1488b230a92))) (q (q (w 0x1c467e84791556 0xbde27e85c71576 0x1b2289c46d12f5 0x3c2c70a82f71a7e) (w 0x2aec3a5847913fe 0x280401c844b0a92 0xf744b1895b1cbe 0x13f426f83b307ca)) (q (w 0x1140848513094a 0x6a404285390a6a 0x157c52240459d96 0x1d14349835305ae) (w 0x24543ff81291a5e 0x284a042c4c311ae 0x273405a81e3018e 0x17a403683251d7a))))) (q (q (q (q (w 0xbbc32f8591051e 0x11e424585cb071e 0x291430982d7060a 0x132c1a684fd0abe) (w 0x6a43118ca3098e 0x14f421484270842 0x42602284c3094a 0x39dc177c44b1d1d)) (q (w 0x184a17bc54b0a92 0x157c0e48ccf1786 0x139435787908a27 0x157c309847916c6) (w 0x42417b874b13fe 0x328c1b580850996 0x1142618623094a 0x2e62042c4fd0352))) (q (q (w 0x3af474341098252 0xd342c885e900da 0x223c1948dc10d8a 0x1d5c4b98bcb0656) (w 0x13f43fe81bf0a96 0x1294651836b11fa 0x1f6426181a90c46 0x35e42acc0450996)) (q (w 0x2f2c194832b111e 0x13f42a5875712e6 0x188c2528ca306d6 0x1f643fe81bf0352) (w 0x130c04288fd0996 0x37e43a24085808a 0xca41f6836b09ca 0x24943ef8a2508f2)))) (q (q (q (w 0x240446d8a5f14ca 0x13f40428bc51222 0x131c26584c30352 0x161c1ed4085808a) (w 0x42c38f84490782 0x245c1d0839f185e 0x5ac07480eb0bca 0x6f45cc87090d66)) (q (w 0x1f6c3ff89130252 0x243c461884b11ae 0xdac26586230986 0xaf40e589fc81d3) (w 0x4243e288070217 0xbdc3a585ed00da 0x132c31180e90bca 0x3cf448340e986d6))) (q (q (w 0x6fc1b5855913fa 0x23f426587d90ffa 0x328c29e840f01d2 0x6a40428623094a) (w 0x3a602284c309fa 0x17b41b5810b00d9 0x24443ef8a251de2 0x3a429c8bc50bca)) (q (w 0x130c26584c7010a 0x13f40d484a5008a 0x2c9c1748be4808b 0x26ac2af8963010b) (w 0x1e72074c045094a 0x6f40e087cb1dfa 0x3bdc5708eb48213 0x63408487c50eaa))))))) (q (q (q (q (q (q (w 0x1f1c0de87ec8213 0x68c0468e828217 0x42651581090353 0x26aa085cf1f0215) (w 0x388443e43db808a 0x258c04285b315b6 0x154e2a9853e8893 0x2cd40d18bdd1475)) (q (w 0x17b42248a2b12c6 0x14fc07484bb07b6 0x6b440644498aa6 0x15665198a3a8aa7) (w 0x11222e5c9fb1bc1 0x16a224c53f0986 0xfb4676453f8132 0x22cc03687a91156))) (q (q (w 0x97c4084655914a 0x66c43846af85ca 0x10403981348d67 0x27fc21b84e51a5e) (w 0x11342a6874b1492 0x203c3d0804187da 0xd92039c8291032 0x2cda09ac3670d5e)) (q (w 0x2172167c2cd059e 0x5040fa46af9382 0x1b566d389e300aa 0x22ac0dd8e5b102d) (w 0x192c5c688868eab 0x22c42af865503a2 0x31da32ac4fd0eaa 0x221c59f875588f2)))) (q (q (q (w 0x195440b81bb1bfa 0x22cc1f684c31156 0x112402284fd114a 0x19562f480e90abe) (w 0x334c0e483ed18ed 0x33b419587a68eeb 0x3a4c4b983ed0746 0x334c2a587570392)) (q (w 0x196430182b311ee 0x1dd423c86190c26 0x1b4667855f0c4e 0x10841db85e909fa) (w 0x2b9c261853b084e 0x112409e8a750abe 0x1d4a3bac0e90caa 0x27a43ba479185d2))) (q (q (w 0x3a432a813d0f22 0x1e9a3bac4490abe 0x1b14653807313a2 0x3a4c301875711ee) (w 0x184c26586590a96 0x33b463b84790c32 0x334c2af81c907da 0x11427e806d199e)) (q (w 0x10841db862702c2 0x1954261853b084e 0x157c573844901d2 0x90a039c5e90eea) (w 0x130c0398cd30376 0x19543c8877501d2 0x29d2039c55f01d2 0x1e444474427827a))))) (q (q (q (q (w 0x22a44818ecb0c96 0x1ce022855f00e6 0x1f2a32ac14103f1 0x112c4a047759c12) (w 0x34841cd8ab48ffb 0x1da43cd89e70ee6 0x4f429f439b8896 0x20163618a028a7f)) (q (w 0x27040a081f506c5 0x2df20cdc19b0d66 0x222c3ea81cb17b6 0x1952359c8d711c2) (w 0xfb43fe4655828a 0x24723fec43b0872 0x37844a648719daa 0x2b7c2658ee8926b))) (q (q (w 0x22d4455806d0b76 0x255645288b31176 0x21060a281411081 0x9ba2e5c5cb1559) (w 0x20843ed82bd0106 0x6cc44889170d86 0x692361c8210fb6 0x4f467d498d827a)) (q (w 0x27b6325888693a3 0x171c72d804119ed 0x20e40b084fd031a 0x15ec21a40419146) (w 0x1d2c524879b12ae 0x10440b81bb1a42 0x13f44aa89ed0c52 0x22d445288b307da)))) (q (q (q (w 0x22c426188ab1176 0x27041b440418abe 0x255613381f48b8f 0x14fa4f6c4c301d1) (w 0x28ac2c5426784ce 0x66c133817f1382 0xd9a133c13d13a2 0x199c08e878f0d02)) (q (w 0x14fe2dd83ed1d02 0x27fc669874b07fd 0x9e41d043ff8a26 0x5c6898259075a) (w 0x11c30c88111562 0x11e41d480d50496 0x25cc3cd86950b4a 0x1e643c7836b070a))) (q (q (w 0x186c74086670a7e 0xfb466885bb07fe 0x72423b829b0abe 0x99c2af86270996) (w 0x333c21483b7080e 0x27b42af8ae70a76 0x1cc07480450082 0x1cc2f884fd0892)) (q (w 0x5e44aa836881ab 0x99e1748c9d0daa 0x3542af86290be2 0x112403980e90082) (w 0x18a41334041808a 0x22a448184491b7e 0x17c42af80450082 0x16cc6af404180e6)))))) (q (q (q (q (q (w 0x1ce1b283690702 0x1cc2d981791b4d 0x10422484a5010a 0x12ac6f7407385d2) (w 0x1cc4b140858942 0x11478140d587b6 0x99e0e985ac81d3 0x67a1ffc4c301a9)) (q (w 0x101e09e836702fe 0x67c0d38d2119a5 0x1c415086e913ce 0xaf4203824b131a) (w 0x334409e806d09fa 0x314c1998df6880f 0x287433f8bd515be 0xfbc41a889312e6))) (q (q (w 0x1d3407d80f9074e 0x261466d81b50eae 0x33441218e930a96 0x101c36184771d22) (w 0x1b427e84cb0d66 0x72c1958bd4836b 0x11242f281b487df 0xffc07485ed01aa)) (q (w 0x179402041b58082 0x15e4369825c880f 0x1bac2e28333065e 0x1d5c56f8bd50f02) (w 0x132c2a487d11dd2 0x13f42f6806d057a 0x22c445688390b32 0x101c45288b50896)))) (q (q (q (w 0x35402288bb1156 0x2b6a1ffc3ff0082 0x1e442d98da702f2 0x10406a81b50892) (w 0x6d618c80d587fe 0x9721ffc9011b21 0x1b2437582150dba 0xcbc3ab85c517f6)) (q (w 0x348456f83290666 0x241a203c2bd17aa 0x1f6464b84070bca 0x166427e8073143e) (w 0xba4486884711fe 0x17b443a88d511fa 0x22a40da844907fe 0x10606a8041008a))) (q (q (w 0x1ce3f681c10f41 0x35640381c5122d 0x6d644881bb1029 0x6921ffcd2d1051) (w 0x2d7a203c19f1de6 0x6ac4104449847e 0x1ffc48a89170f66 0x384c5e441ab91fa)) (q (w 0xac40388c8513f2 0x2ffc6e08e7d0b06 0x1d5c3a8897314d2 0x6ac31b82f70486) (w 0x6ae6678449016a 0x31c1f382451b81 0x101c0f184490356 0x108421484cb1022))))) (q (q (q (q (w 0xdac1c38359076e 0x189c6518ca50a7a 0x17a42af8ce7179e 0x130c31180e909fa) (w 0x37020d5c04112c6 0x291440885911a56 0xe1c21085f10abe 0x328c29e86710706)) (q (w 0x188c0748347094a 0x6ac02089630986 0xbde6ca84ac8357 0x6ae4b184cb0355) (w 0x2012255c4c312c5 0x37344fe44ad8522 0x12b655584ad0a27 0x21c0cc808d0b8d))) (q (q (w 0x12b40ccc0c715e6 0x108427e8583048e 0xa444f742478852 0x2aac44889130432) (w 0x68c03885130433 0xdac03681e91556 0x91c6e082450332 0x13f42f284490b66)) (q (w 0x10841b585ed00da 0x3654265853d0852 0x12946518383070e 0x6ac27680e90956) (w 0x6664b180410c46 0x91e2c183e70959 0x2aac65389fd0431 0x91c6e08245018e)))) (q (q (q (w 0x2d40f185e50892 0x10a46ca84cb0332 0xdac1c183870842 0x12ac2528ca30a7a) (w 0x3a427e85ed00da 0x258c0d584ed0c46 0x289460541998082 0x258c0cc85390712)) (q (w 0x2c42074c04101d2 0x2b320cccb270ae6 0x9c40ad860119c2 0x19bc4f18da700aa) (w 0x17a46818629164e 0x278c02a8da682b7 0x32743378a3b0357 0xba42af85f1164e))) (q (q (w 0x56e07483db02b6 0x56c10cc00b19e9 0x9c44bd8acc82b7 0x28940d58c9d0c02) (w 0x14e41c486d51b4e 0x1041ed82e902b6 0x25946f0415b81d2 0x6642b68b10848f)) (q (w 0x66607483db0082 0x21f21f3c3871695 0x39a4190833f001a 0x14f41db85ed09be) (w 0x2141748199135e 0xf6c0ad804107ce 0xa04415408581d2 0x329c55589cf104e))))))))) (q (q (q (q (q (q (q (q (w 0x9401480bd075a 0x92c0368ad70dea 0x4f40b781770c02 0x278c36a8da7023a) (w 0x21429a83890bda 0x56c1ed83e70bca 0x184a042c04101d2 0x1fd40e2855f0eaa)) (q (w 0x22cc1f6862309fa 0x130c45588a51152 0x56e0228041010a 0x56c0b7c5391815) (w 0x1144578041010a 0x22d415e89fc82b7 0x1294651836b0bca 0x1fd411788ab038a))) (q (q (w 0x1b4022862309fa 0x104042815b0bda 0x56c457816e82b7 0x1160208085008a) (w 0x157c1f38dad0641 0x214022812705d2 0x1ca020c04101d2 0x191c4a740459e12)) (q (w 0x2e9c44e40738c82 0x387c417407380e6 0xca416b8a82810b 0x285461040e9864e) (w 0x5be2858f0682b7 0x5ba0bbc02d0649 0x37c20b7c3ed04aa 0x340c5c541998252)))) (q (q (q (w 0x130c311852d0a3e 0x200c1ba88b0845f 0x22cc58787f48503 0x200a1edc8a9114a) (w 0x1f8445888270f0a 0x13b66fa87ae895b 0x2422289c3131b8d 0x13c391452d8a06)) (q (w 0x14ee0d1819f01be 0x156a29fc9731bc5 0x17bc036458b8986 0x171621186788b5b) (w 0x32622e3c6911741 0x126a28cc1230a32 0xb84190458b8b16 0x1906645890885c3))) (q (q (w 0x301c158834101c9 0x2c1138c9d064a 0x18c74e80c081cb 0x39419e83430dbe) (w 0x3964968513113a 0x238a333c0830871 0xb34750466f8bce 0x128c2ec86030bce)) (q (w 0x19ba251c4410cb6 0xccc5c1466f8106 0xbc41838b688d03 0x227419083250bd2) (w 0x388a359c00f0a26 0x17bc22f89d302ae 0xc842f4892d0d66 0xc9411382210ab6))))) (q (q (q (q (w 0x1ace0078513113a 0x1acc0f9897f1ab5 0x22742ad8325044e 0x32474b46b38a26) (w 0xc747778d5a8d87 0x1acc19e82f10016 0x1b262ad8513113a 0x1b4e28983271139)) (q (w 0x13f433c82970311 0xfb4416880915b2 0x112c48481a50aca 0x322c06f80db1286) (w 0x356c2f682af11c6 0x156c2f489490bde 0x1b24369822703e6 0x72c1a0833d0dbe))) (q (q (w 0x227435983430fce 0x22dc2c589190a26 0x25242b2890881b7 0x17bc24a88e31916) (w 0x162c48c8513113a 0x72c2f689430ab6 0xcf436f838d1012 0x22741a187e70682)) (q (w 0x162c48c86b30a26 0x22dc113831d03e6 0x1acc289889d01b6 0x2c6ad855a81b7) (w 0x36c36982f11dde 0x144c44e86b3067a 0xabe69e83a281b7 0xb146c9808f0f7d)))) (q (q (q (w 0x238c22582af0566 0x17a439189490bde 0x36c12f83871902 0xd0419e86df0652) (w 0x1acc1a187e70396 0x162c48c8513113a 0x108c1ef847281b7 0x22403180e50532)) (q (w 0xabc15982c50f7e 0xca42f489490896 0x24641a187e70396 0x1b7c06d82610b16) (w 0x22743598341067a 0x36e2f788e30a26 0x238a157c1230325 0x24643f381cb1aa6))) (q (q (w 0x17a44a485ef0b16 0xdac5e5871113ce 0xd0c3f3832901b6 0x2464289889d0d66) (w 0x17bc75040db8b16 0xb1c0724495815e 0x246422084950f7e 0xd0419e86df0b16)) (q (w 0x396289889d0d66 0x162c48c81cb0a9d 0x227435983430fce 0x364a072c0e50a26) (w 0xe7c15988b706d6 0x1d5c4b983a3181e 0x1f9c0e5832901ca 0x25442c589190686)))))) (q (q (q (q (q (w 0xcf436f826101b6 0x144c44e86b30682 0x20241b5818681cb 0x1f9c0e58b07073e) (w 0x3a84427858b1232 0x13c025809903ce 0x3c0728089013a 0x1f9c0e5833d0652)) (q (w 0x144c44e86b30686 0x36c4a8858b1232 0x396750854e8097 0x24640e580a3011e) (w 0x61e38889e70b16 0x29a130c2c51291 0x290407240a78bde 0xd0c3f381cb014e))) (q (q (w 0x2464289889d0d66 0x39638889e70b16 0x156c2a585030c81 0x162c48c81cb012e) (w 0x61c391871113ce 0xd0c3f380db12a2 0x12c289889d0d66 0x1256535854c812f)) (q (w 0x29409c814d1d42 0x1c8c04b80a701ca 0x72c38889e7030e 0x227435983430fce) (w 0x36c2c589190a26 0xb9c1b040978096 0x17a413087be814f 0x97c0538723011e)))) (q (q (q (w 0xe7c40488b706d6 0x25c1d18b07181e 0xd0419e86df0652 0x1acc1a187e70396) (w 0x162c48c8513113a 0x25e02580db12a2 0xe8c4a48ea11891 0x250c15982c9058e)) (q (w 0x97c2f68d930bde 0xd0419e86df0652 0x1acc1a187e70396 0x36c4a8858b1232) (w 0x29e289889d012e 0x1acc19e82f10da5 0x144c44e8723044e 0x29c14782b081cb))) (q (q (w 0x1c8c11380e504be 0x1acc1a0833d0dbe 0x25c0258513113a 0x322c2968aac8097) (w 0x156c4a48943143a 0x17bc2f485ed0e16 0x162c48c836b1796 0x1acc1a187e70652)) (q (w 0x36c4a88513113a 0x3482053c04b0016 0x24644718c8b0a5a 0x17bc2ad800b0b16) (w 0x1acc1a187e70396 0x36c4a8858b1232 0x279c289889d0096 0x364c45b404b8e22))))) (q (q (q (q (w 0x12c1d18c0f0566 0x72c19485e91292 0x227435983430fce 0x25442c589190a26) (w 0x12e053809701b6 0xd4416b82ab0da5 0xdcc60787090df6 0x12c125825f116e)) (q (w 0x1b7c19480db12a2 0x1f9c0e58341067a 0x144c44e86b30686 0x3692025c58b1232) (w 0x12c24d40978292 0x1d44d381948097 0x36e118829e814f 0x9ec1a7811f0aa1))) (q (q (w 0xa7c55a82fd1bba 0x1bac53483a30742 0x1d442bc858912e6 0x153c58a8b5b0eae) (w 0x1a6c3618e4481cb 0xd9c45b411f80fe 0x16fc70385a2829b 0x8c46484187849e)) (q (w 0xa840668047003a 0x1bac0ca81930546 0xce2118c2fd0d8a 0x19fc37c80f91cc6) (w 0x233449586870d8e 0xa7a130c51310be 0x144c44e827b150a 0x250a164c04b1102)))) (q (q (q (w 0x19bc11843618bca 0x233449583a30742 0x25cc025888110be 0x162c48c854f0eae) (w 0x4441eb80308a5b 0x41c197839f0602 0x1c34b8c550d4e 0x36d400f80490cfe)) (q (w 0x199c21b8193019a 0x179c471808310b2 0x292429682bb056e 0x1d2c4b986c50d5a) (w 0x2334495854f0eae 0x162c48c851310be 0x169200fc04b1102 0xfb462e84ff1c82))) (q (q (w 0x1a2c235876f0e3e 0x195a180c443088e 0x24246c789d50946 0xc0401f813104e2) (w 0xa9410a801d064a 0x17941b389430496 0xddc45b89511012 0x24ac179836d06f2)) (q (w 0x144c44e885f119a 0x7c2f9858b1232 0x1bac08e82b50106 0x22043628859019a) (w 0x10ea180c36b0096 0x37fc2bf854b1496 0x1241528551043e 0x2b4434480470242))))))) (q (q (q (q (q (q (w 0x216406686eb0106 0x126367868d0d8a 0xa94125834f0299 0x318c62a8049003a) (w 0x24ac1cf836b0602 0x20c289885f119a 0x162c48c801f088e 0x1bac08e82b5056e)) (q (w 0x12c44086c510b2 0x11c5b8404991c6 0x398c19c80fb0d12 0x24ac63186c70df2) (w 0x144c44e885f119a 0x12c44082b5056e 0x156a090c329019a 0xcbc4a787e70996))) (q (q (w 0x216402481210662 0x220404186eb0d8a 0x25ea024c8e30096 0xcbc36f87e700d6) (w 0x2272090c92d05e6 0x36a20a6c513064a 0x143c45b880900ce 0x48462a868d15a2)) (q (w 0x9400b80290182 0x24b4194814d0456 0x227442f88cd1256 0xadc2c589190a26) (w 0x156c0258881056a 0x302a090c5910566 0x9401480c100d2 0x156c025892d0456)))) (q (q (q (w 0xbcc32f814c85e7 0xe7c0b28809029b 0x48615985910242 0x24b475585db1815) (w 0x22746c1855b0096 0x175c59c42f38a26 0xbcc1a086611816 0x156c09086031b06)) (q (w 0xacc289889d125a 0x1243ab854b0936 0x238c2238ea10882 0x1262c58919003e) (w 0xacc30185910299 0x19841a082f28243 0x16e4334861b0bfa 0x21ec5c188090242))) (q (q (w 0x217c466892b1bfe 0x220415b8513113a 0x162c48c854b0096 0x5362eb8c0a8243) (w 0xbce2ad892d0c06 0xbcc180c5fd0861 0x13f424d812112a2 0x1c4450e89e70a96)) (q (w 0x3a8422080490e16 0x246400f88e3088e 0xbfa024c2b30b16 0xbce6ff868d1706) (w 0x13f4180812112a1 0x4862c589190a96 0x16e4179814d12a1 0x126c2ad81210c06))))) (q (q (q (q (w 0x2874384874b0a96 0x1240c986bd0d76 0x24b415982b7056a 0x110442f88cd1256) (w 0x12c44080831d42 0x246400f88e3088e 0x47427c40498b16 0x9543b289cf07d2)) (q (w 0x143c27f85511212 0x162c48c868d0e3e 0xe8417e866309fa 0x217c02588810746) (w 0x253a090c92b119a 0xccc19a87e709a2 0x13e4484414d925a 0x169408e83e907da))) (q (q (w 0x534090827b139e 0xe8c1d082310ed6 0x20c42f88cd1256 0x48627e804b1102) (w 0x1c7c28784ff026d 0x4de003868b0d62 0x26ec066801d008e 0x21640c982a30542)) (q (w 0x48438486bb12fa 0x24ac2e685d71286 0x162c48c885f119a 0x16e402588810106) (w 0x74023868a8243 0x64c15182a1019a 0x20c35d897d10b2 0xa346d4822a829b)))) (q (q (q (w 0x22dc1168097064a 0xe8460883291706 0x24240a687090746 0x30f46ff85031012) (w 0x24ac496812112a2 0x144c44e885f119a 0x110c223804b1102 0x162c48c801f11c6)) (q (w 0xa42fa41218092 0xc840ed822b1b2e 0x8b419987e7064a 0x30445c18809116e) (w 0x217c495892d187a 0x162c48c8513113a 0xe8c19483a10096 0xdac33c89511bfe))) (q (q (w 0x2464466892b0742 0xd82179c4fd0b16 0x11c27f846b1376 0x1c7c28780cd003a) (w 0x21640c982a30542 0x1c2435d897d029a 0x2334495812105e6 0x20c750844110be)) (q (w 0x110c223804b1102 0x162c48c801f11c6 0x8c41d1401d8092 0x152c4fe875712e6) (w 0x238c0418049003a 0x246442f88cd1256 0x179c02588810b16 0x7e33c8950803b)))))) (q (q (q (q (q (w 0x2ac200ec01d1059 0x2022023c00b10aa 0x2e8409f89e710f6 0x69455c811d0926) (w 0xdcc6508cb3180e 0x12f42c58919116e 0x156c2f380470936 0x144c44e804b003a)) (q (w 0x4864278a6e8093 0x18d43df8ea10652 0x22042c5891919fa 0x144c44e801d0096) (w 0xc941948b4e85e7 0x68c4c684911012 0x162c48c82f3034a 0xbfe00e8513113a))) (q (q (w 0x352c6c28cfd1985 0x2ac429d845f0e46 0x179c023804905fe 0x144c44e804b0b16) (w 0x24b460584cb003a 0x1262ad849b098e 0x3284391814f18d9 0x144c44e804b0b16)) (q (w 0x11a447b8cae85ff 0x12440f48325064e 0xbcc0d281a3131a 0x22742c58d290bce) (w 0x302c2eb84bd0a26 0x1244a882ff125a 0x742ad849b0996 0x301432e8d7085e7)))) (q (q (q (w 0x301c0d28ab917fa 0x12c17f82f31966 0x132c00e8513113a 0x156c496849b1816) (w 0x11a00ec04912a2 0x12c2ad801d0bce 0x2bf200ec513113a 0x199400f4049827a)) (q (w 0x7e27e836b0b72 0x28da00dc0db0035 0x26cc75c80750af2 0xe8c11883a081b7) (w 0x1a440c8423192e6 0x1a1c13086e915a2 0x24ac12a836f053e 0x252415e885f119a))) (q (q (w 0xbce0258881003a 0x114c08fc11f0321 0x61c2a781ff04c2 0x1aac34889e70ee6) (w 0x1b94374897d154a 0x217c466892b0dc6 0x252415e893b01b6 0x1fc2c58919003a)) (q (w 0xcbc025888100f6 0x37fc2a842ff8666 0x1d5c0c8854b02ca 0x43435486ad0d76) (w 0x114c38f803101ce 0x7fc130869b01ca 0xbfc1648ddd0d1a 0xccc192821505e6))))) (q (q (q (q (w 0xe8c1d08329065e 0x227442f88cd1256 0x1ec03f840f0a26 0x1f9c06d85eb1286) (w 0x744a482bd1276 0x162c48c804b1102 0x156c24d892d1816 0x7fc130811e81cb)) (q (w 0x2334495832f0666 0xaf449d80db10be 0x162c48c801d1292 0x12c440807b00fe) (w 0xc4076811081cf 0x1a2c0ff86990e3e 0x1ec03f8e450d06 0x43c06481908063))) (q (q (w 0x11842fb40c981f2 0x162410b83c70b02 0x32434180310e42 0x61c2a7845301ce) (w 0x1e6c3558a6913ce 0x1c4435d897d0eb6 0x394384870d0e1e 0x1fc03d85eb1286)) (q (w 0x217c466892b01b6 0x252415e858b1232 0x19240258881003a 0x103c3f3842f1276) (w 0x126c2ad892d1816 0xb441fb87028063 0x74440485051212 0x152c2a084410f7e)))) (q (q (q (w 0x2464289889d0a9e 0x156c00e89490b16 0x12446c182f08193 0xc941908bf30ade) (w 0x1d5c4b983a30652 0x20b40d281a30192 0x144c44e80710062 0x220400e8949057a)) (q (w 0x24b460584c70096 0x36e2018c49b0ab6 0x68a06dc9730dd6 0x302c04a81a50192) (w 0x1efc24d855b125a 0xc406d87570a82 0x22740258881057a 0x246400e89490a26))) (q (q (w 0x15e42fb40c98b16 0x1c2415183a1003e 0x64c36086bb0dce 0x220400e8949057a) (w 0x98200fc93b0096 0x276c1bf80fb025e 0x1a3410a87051bfe 0xccc0b283250d96)) (q (w 0xe8c1d08329065e 0x1f9c42f88cd1256 0x1dac0c3854f08a6 0x17ac4a1801f1276) (w 0x1d5c2a580c9105a 0x36c3be858b1232 0x220400e8949057a 0xc4289889d0096)))))))) (q (q (q (q (q (w 0x3e412b813681cb 0x65415089bb01f6 0x39438486bb12fa 0x24ac2f58943003e) (w 0x103c3f3885f119a 0x126c2ad892d1816 0x153c229854b0efa 0xaf401880db0eae)) (q (w 0x144c44e804b1102 0x162c48c801d1292 0x156c26580c9105a 0x1d5c2a7401f8936) (w 0x20b404182310063 0xaf442f88cd1256 0x7c471844b1102 0x12c00e89491232))) (q (q (w 0x124452c40c98b16 0x6940d1832503a2 0xe840388dc50652 0x1d5c4b980db0746) (w 0x112c06480470a9e 0xaf42ad801f11c6 0x144c44e801d1292 0x12c440858b1232)) (q (w 0x4e40ea8722803b 0x20243df8b2d14ea 0x7140e6882d0fce 0x246400e81bb0396) (w 0x2dc0c5401d8b16 0x12e0a78c46803f 0x2c2205bc32b073d 0x112c4f940c98106)))) (q (q (q (w 0x2a3c1b5867a81cb 0x1d444b98a690742 0x112c15e854f0eae 0x3b61be8de081cf) (w 0x2842086c15309f1 0xb9c0f941118fde 0x47e1928321044e 0xc9209bc3410641)) (q (w 0x61e0a586010922 0x31a130c7a50869 0x1022150c28f0526 0x375c41042c98836) (w 0xd5a179c7b3122a 0x290217fc25505ae 0x17ac2af4301823a 0x76468a8556869f))) (q (q (w 0xdde0d9887286c3 0xdfe1f4811d1611 0x26da1e3c4f314da 0x6921ebc13316a2) (w 0x2c0548a1101ba 0x190c6ea40a9801e 0x106e29186768813 0x301a218c6431161)) (q (w 0x6cc4b344618016 0x124616285f888d7 0x2072251c3871839 0x3bf44f2450f9c1e) (w 0x23ac40e8aeb03aa 0x1f5c06c81c5035a 0x12406c4513837a 0x38fa289c5130ff6))))) (q (q (q (w 0x144c287452d8a66 0x67c09e80d88a1f 0x6dc40e4513834e 0x144e28787af0a26) (w 0x1ebc28981c10ff5 0x140c2a5450f8a1e 0x197418683488a27 0x136626c88f88693)) (q (w 0x1a429dc4d111f1 0x15464ba81928a83 0x60a2b2c0b31ce5 0xca45ea458b81de) (w 0xf6e67583da8b7f 0x31322edc3091af9 0x17d615e89a30106 0x282a2fec4550a99))) (q (q (w 0x13a2320c1e109aa 0x83470044e98a0a 0x18644c78daa8cbf 0x37c247466586ca) (w 0x2772250c4a109de 0x8342f28d030622 0x191444642e585ca 0x13a609484e88623)) (q (w 0x19be2798d2709ed 0x3ae075849702d1 0x3a920b4c1ad1079 0x197c4ad44979b4e) (w 0x125c134825f10f2 0x134c2211252 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,411078048925822023393198867443441444667426),(14,1982578),(15,544756790596415182150296567953),(24,237501021814816),(28,1117024661265236065),(30,616559126632667573607080247431),(32,1094496220117393614),(34,86871888756769),(35,968387181864665235),(36,102815008792721),(37,1058448728715944075),(40,8080520683829738029195),(43,1116993321895403617),(47,2434149142818697482735793425457162),(54,1425454),(55,544755278406032920444406988938),(57,16644980918),(66,5111781306086415294320222111416352),(75,68916852234211894783967389),(83,14508844018487257410486289),(84,7600882812768327196816),(85,9187573052623585460403),(90,123155906789409),(91,1441184869798641689),(92,8855491099955487432747),(100,23879015370789649801011226),(105,52174511276858908223245567086349860904),(106,1080987066341130273),(108,14362820694),(109,15975704552955713945614),(114,4169401053257620783118),(115,626471412470475264000325443616),(116,55919571413138104478072858),(117,703175635050066454381190127628),(118,11806479219253095694365),(121,125904685375521),(130,1876150),(132,68008977156269820473442337),(133,86871888822305),(134,990912328102273183),(136,100617260744847),(140,309519165923789295375412863002),(143,842274297670393994),(144,3579028669059322609681),(146,8043618171433854951451),(147,9335174031210079281335),(154,73450656103665879947215002),(155,136901480038569),(166,8377647825138995449960361045000223),(172,837756402579759239),(173,76473745663681218024734920),(175,981886983952621703),(180,1441184320109928477),(183,37782879876059936313434141),(187,109413756493959),(190,62871116281940435107168392),(192,56825306493165181198278796),(195,64986662715332833068703899),(203,18136064199188363872485390),(204,27808651491857247890653213),(205,8965964399368870273158),(212,5903674261699917045793),(213,1094478076094898315),(216,1008893188151312417),(218,1008906382692761633),(228,15704965226),(234,87421443252359),(240,1026944424863801489),(242,10603913246),(247,747786512751789650465547075598),(248,194621209362531),(249,91819019944070),(250,94018043199622),(251,98416089710726),(252,124804368777350),(253,111234457600773039487164461),(255,14905419600110310195234),(256,14362591262),(257,95117554827398),(258,99515601338502),(265,1859759),(268,133605092868243),(270,10846928735012546469894),(271,10847144912192706764806),(276,1661890388665163808),(277,95668787273862),(279,9335174031211086225629),(280,8782530966338077492384473463119886),(285,11678310537),(289,12215107614),(291,1292595219489218592),(300,163425616307353245215308726278),(301,2150183021712667094620374800023562),(302,747805852612901954708832616486),(304,106692315775975040398090319),(307,123707608785053),(308,626470202364397342311608279152),(309,62870636635067122243977356),(311,16926990832643292876972046),(312,1053937981860438154),(313,1053944578930204810),(314,1053944579064422538),(319,7383693401798483610300883088785451),(320,837755300987322429),(321,8855419053355559501905),(323,1026919682966642856),(328,123155504037921),(334,129357276573792385525563407),(336,7674696810111240904840),(343,10551803340134145040398),(356,995415378242396298),(359,8892168412026620747834),(360,986388934379659398),(361,131953275027600),(362,1026944424327389391),(365,11289920813158069854226),(366,11289920815357093109778),(368,101167352160403),(370,1094507213153018030),(375,8855121755855695503393),(376,1089973376486105234),(377,38884462527692584542482336373040078880),(379,76473745663674068514472104),(381,75264524628598619060306077),(383,11585361481450729627674),(384,113811198828571),(389,626468388938715869480406302854),(392,14362787955),(394,7018308004812538888719964559761467),(395,23878388113937700028153887),(396,14631223386),(399,828762946549137542),(418,1753270),(419,136904567079064),(420,134702591033512),(423,1859791),(432,8412728728488221335697),(443,10551929466763308425241),(447,61358704191928136194318350),(457,138551150198940),(458,15638061224),(461,898782251622495135889449672765),(470,123155906691105),(483,344403642784541989143871934271339628847118),(487,1914091971288039472),(488,8412701700842472407194),(491,27506087995559712257204238),(493,38884462676264130927638662805811617806),(496,435805674616520401644369838214),(499,9335147005211651268781),(503,34155733486838173957218329),(504,2535581007247792759327057645002784),(505,12175328513094859710474),(506,12175328519691929477130),(511,8634058098081557733406),(515,8264929562378313613464),(516,98967590600819),(517,599233709255209296722970951818),(525,9335151504965135564988),(531,102815008792729),(534,7600896314764337471503),(536,12483190842),(537,1139544310817661106),(538,109412398870107956041179215),(546,66497856833793073716871316),(548,9335174031211018723497),(556,76473524262212790373720271),(558,101716503879814),(559,8929206034605515358342),(560,1089973376687325319),(562,6752292045284460093574),(563,9298001285247925452954),(564,1085492868750647441),(565,270246216292581401),(566,2031845),(568,1085491220019667089),(571,16912924796),(575,12470512451469814947858),(584,1657386792527724561),(586,871585958248666650676053016608),(587,8855283934927149940848),(588,5801323809674264364125649811922976),(589,2031858),(590,1094498968963309715),(591,118211795869831),(592,121510397894811),(593,1139531665762640045),(597,15101255862),(598,460561452940104994336547504170),(600,29319845736439718850330655),(615,8892357587952867737753),(616,136904500150425),(620,117661234544793),(621,5132066197314019215469570044534936),(622,74961702814824861019668632),(628,12765583798203610259485),(630,7895918111459421577231),(647,14362001441),(649,1585335794821455904),(652,17833426870879088896253966),(653,29319661219454985995280398),(657,1139536064883155144),(658,1026942225773822109),(662,68009641239055374371422353),(663,8301994203254759858316),(669,1026938376476344473),(671,1950091627691499545),(672,68916667744238864759398541),(673,9298172442926029996188),(680,2066251526631850197006),(681,1134992876326101023),(684,8965959893569145815174),(685,1982678),(686,282280554095039643588122443794),(687,1917155),(688,1982691),(690,564563830191873523129261367439),(695,131957033336999),(709,66496823744058005826723980),(710,13282196222757367775272),(713,968389382431506615),(714,16108036264),(715,74962293209714411527602344),(717,1094498419207758028),(724,1941731),(725,14020088509750865256508),(726,1695790),(728,130305953980587),(730,4169450606599229530144),(735,55916988558237004380626976),(736,940906974040123966614305194043),(737,8892357587952868188320),(738,1139531666031222972),(739,10589255290030399946778),(740,2515288693821595256373964144181282),(741,37783101309053561758670880),(743,12322934001327489499150),(746,8929282590301354418349),(749,136904768463029),(751,626471413208890032881357258924),(752,1135037413930401964),(753,1135039063399170237),(762,34155069241904340769439775),(766,12987016787981905428497),(767,9335174031210213761239),(768,133603213639863),(776,86446866482031630240448543),(782,9298249016208954138736),(783,13724918087124272185396),(784,111232981865750740873904160),(787,1121529913046163637),(788,1094498968694874259),(791,270241818246037521),(792,9335156008563756302517),(793,626472622208523650349258932396),(794,101167351849095),(795,1080977169931051089),(796,1135043461982617780),(800,1139536065151049873),(809,136349911326779),(810,1022419930287661190),(811,1139531116342124698),(815,9335174029561348718773),(818,601707171555927807610074914994),(819,12322785372643577421855),(823,66499000698567076326113426),(826,1139544861982433421),(831,14351864145614343323654),(832,123617277192007762168791065),(834,14647012050793696149510),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3023169),(840,3514655),(841,3547451),(842,309519165923766794971811274812),(846,3579082731498116702239),(848,86868264493089),(849,3481873),(850,3514641),(853,3449113),(855,73450877460084016599351430),(858,1002758937318736161087940681743),(859,3514653),(860,3547421),(861,3383583),(866,3547423),(870,3187043),(871,3186983),(872,788217906391629963),(876,3350823),(877,3219763),(880,4169216388078565064718),(883,3481903),(885,3547439),(886,75264635291046463315312792),(887,14647165200672710262850),(890,1080965627274182828),(891,3383607),(893,3383611),(894,3416379),(895,1418696009055592480),(897,7933036814230610911367),(899,80273610948675),(905,4169432579003828797472),(906,5111746641952664380945541043281967),(907,16617114724944771795730637837180223498),(908,80273610948709),(909,5829828728713110102049),(910,80273610948710),(911,15052993570294320398402),(914,470970237928200221631537325737655631298570),(916,34156139369251542462447686),(918,3481935),(919,264946674421302480245042307086),(921,824246703410618513),(923,2892119),(924,3449175),(926,11843291631065303212058),(927,264946977058585738679398121486),(929,3514715),(931,1139547611231568050),(932,1080944184179867760),(935,13024225507760060760090),(937,1121529913046130866),(938,7784962898852928110624),(940,1116972981198831736),(941,3383655),(942,8855364996965891448886),(943,15791237118264925724698),(945,3394610777814538207261),(947,8855491084563197567006),(952,1053922586415644778),(954,48060594291948071934803992),(955,13825138766),(956,76473708765672976156090523),(959,4612231007314721071136),(962,26296350451642499535708185),(963,6899793937529641377825),(964,436892596644823057),(965,11585118278274758623261),(966,134156727959762),(969,37783211994004011390222362),(971,114857140170669537115316284),(973,3383659),(977,9298212975316300472413),(987,810742502202146832),(997,684627416971264024),(998,125359158288584),(1016,136355213410382),(1022,827016490425324027076103684110),(1032,1026919683100868776),(1033,136354475524129),(1049,100617193595046),(1051,819735405792378934),(1053,837749804301860922),(1056,7600900817820719300686),(1057,7600878300365559554063),(1058,963869287847886934),(1060,8855274911783164182555),(1062,1008886590141939808),(1064,7822338331537795268742),(1068,10551893420373096783894),(1070,8633918497494601515146),(1072,1053958323832209555),(1074,4169450593402606714912),(1076,1135006073687965820),(1078,1121529913046376658),(1080,9298240005718076661856),(1083,27808651527886044909617183),(1084,1026919682631098536),(1085,1585335794820972573),(1086,1094477526070575238),(1087,851282596369686674),(1090,76473745663672971553325268),(1094,14362787926),(1107,5132051337498636936644635561001099),(1129,76473450448206100000374941),(1140,14631485530),(1142,1445717610041507888),(1145,15705227370),(1146,136355549724784),(1147,8892357563211104788625),(1148,16644751542),(1178,96723363809115567907266592),(1194,842269349062525062),(1195,12322934001327489499206),(1196,9335079443522807062738),(1197,16644964464),(1198,15302631633),(1199,2031830),(1200,1094498966547316883),(1201,2031798),(1202,2629919),(1204,8892393620597372199057),(1205,157783945510944),(1206,10551947470165694996502),(1207,10201538584),(1208,16644833376),(1209,3547457),(1211,8264979067335235330075),(1212,1117015867118985368),(1213,125358755643545),(1214,3383599),(1216,981886980193509403),(1217,15369650290),(1219,31738103154494604124217358),(1220,1080943082252017745),(1221,8855148803293056737310),(1223,133605830647955),(1224,15033376864),(1225,2213825487468602114080),(1226,1058466873409683663),(1227,12282380345),(1228,125358554357963),(1229,16644915306),(1230,1139544862318485724),(1231,1026937277300465809),(1232,11585037196439035723823),(1233,1441214006924009504),(1234,8855419025868775497821),(1236,1080949679992578107),(1237,16644522042),(1238,8855139800492855271457),(1240,12482961466),(1242,1753209),(1243,10551947470165694996494),(1244,10551974509357457203214),(1245,11142315338119512449038),(1246,9150688565628375810200),(1247,8412728727934975844506),(1248,1094477525801844870),(1249,123705729622158),(1250,14630723674),(1251,2170465435547780508135207559380998),(1252,1441220604195176496),(1253,1135043461982617785),(1254,109962371203209),(1255,14508844018487257410519054),(1256,842269348257308807),(1257,76171514204273408931684519),(1258,139104596893867),(1259,1445688469694529562),(1260,455617246170844980279215652895),(1261,14508844000472858901004302),(1263,2213825479221526577166),(1264,3121505),(1265,1094478076094898330),(1266,963850593868234838),(1267,3514721),(1268,10671570977),(1269,1445708812874547232),(1271,2213825487468333629454),(1272,1860030631871299598),(1274,6899798441129268748321),(1275,8855364983771751915550),(1277,3121473),(1278,436899745416740896),(1279,3383643),(1282,2914855805465093472273),(1283,309519165923766794971609792538),(1284,1134987379708313724),(1286,1139531116141191322),(1288,100617260744838),(1290,16980418780),(1292,1657386792527921199),(1293,9335079442422691348680),(1294,3416445),(1295,136901480038553),(1296,932333094467510411),(1297,14315123807345938333762),(1298,16980418748),(1299,136353804435486),(1300,15100985497),(1301,102815075917971),(1302,133606032556210),(1303,16309330098),(1304,1139543211641364653),(1308,120409073901710),(1309,100615112966278),(1310,96217939001483),(1311,102816082550923),(1313,264948790484262719457119920175),(1314,1139547611231699122),(1315,120407261962387),(1316,3383631),(1318,3416411),(1319,24181431311140196295327758),(1320,2292167328366708793777896890294289),(1321,990912328639307915),(1322,138548934582331),(1323,102265051201597),(1325,2066251526631850164238),(1326,133055538421906),(1328,14362476560),(1329,837756402579324955),(1330,16711983288),(1331,113810192195729),(1332,3481969),(1333,1135030266030686301),(1334,9335079442422691332250),(1335,1441182670238515217),(1336,2066251534878657216526),(1337,34156139382775536758947882),(1338,87421711761561),(1339,2974017),(1340,136351858475181),(1341,8634062630277010899082),(1342,4612208486565724749856),(1343,102816753819802),(1344,1445688469694595098),(1345,2213875032012842336282),(1347,2089335797133173826439968242941962),(1348,76473524235186243129000075),(1349,11142315338119445266446),(1350,2213825487468602064910),(1351,13577312604388260962351),(1352,87421510361227),(1353,61355900246275644908060686),(1354,1053944579265749130),(1355,80273610948723),(1356,9150422825756194070571),(1357,1715904447336824858),(1358,113810192195719),(1359,136355885498548),(1360,16107880560),(1361,3481963),(1362,3416427),(1363,1026942225236975816),(1364,131953073455153),(1365,131951059410991),(1366,14020088508102268911676),(1367,118211594535055),(1368,118211594535046),(1369,1094495120404332698),(1370,13577366650333239574576),(1371,1026944424931451080),(1372,118211594215559),(1374,936862535503896711),(1375,134705476894920),(1376,125359426822348),(1377,851282596235452572),(1378,118211594543239),(1379,1013430876397363357),(1380,136904500322508),(1381,12281339943),(1382,136351858401432),(1383,1090000867967975594),(1384,117570471193471488694116358),(1385,15033327712),(1386,720663361889640587),(1387,133603213631654),(1388,29319845736435871566487583),(1389,1094477526070542490),(1390,123709823721632),(1393,3023201),(1394,9335110971468977643707),(1395,133605831188693),(1396,1094498968963555482),(1398,34156139369260889183739936),(1399,14430126281),(1400,1121521666642026703),(1401,8154384215269987958920),(1402,120410617782426),(1403,10551929440923711389721),(1404,1094498968359362743),(1405,1026944424126046361),(1406,87421711761553),(1407,1292566082363932698),(1408,133605831123122),(1409,139104597278893),(1410,8634067138824709456076),(1411,1441220603993653277),(1412,23879015370781403396653070),(1414,13356005721448725102666),(1417,1116993324646973537),(1419,3579028655864109285390),(1421,708166386865487349836331925536),(1422,601707171482019217629267410998),(1423,12765709902292852490266),(1425,3579082731498653351962),(1426,96217938993297),(1427,1099011914909311159),(1428,13577312604388663763017),(1429,10551785325185745502233),(1431,3579028681705518579744),(1432,1121529913046130869),(1433,104576695564622343550132250),(1436,138554908754100),(1437,9298276039463033012434),(1438,8782877617357913024862267493269518),(1440,9298280542513306992820),(1441,986403780672577675),(1442,100616656593031),(1443,94904624852840169098043423),(1444,37782916774041237999452192),(1445,8966176069101918019757),(1446,986391134678106271),(1447,68725986754589),(1448,1292583126337929242),(1449,14430126151),(1450,1139547611231781084),(1451,9298140877039728304144),(1452,136901479940249),(1453,4169432588351288246304),(1454,8966176091094701007063),(1456,1121529911972389045),(1459,1058466873409683661),(1460,1121530463741477031),(1461,29319845686895725909377038),(1462,9298140884736309698590),(1463,711647911263723535),(1465,1558330689396105298),(1466,9298140883638609731611),(1467,10738720907),(1468,96723363809133159824875552),(1469,10551893412126692425745),(1470,11806425144171730042905),(1471,9335151511563212128460),(1472,76473524289237686672859340),(1473,15089999657227509891106),(1474,4612172457219889520669),(1475,11142306355109513519118),(1476,104576695564619044209549341),(1477,9003105606939157643476),(1479,123708816728209),(1480,1053937981860438159),(1481,2312442300053332916468614301057042),(1482,235851754373152),(1485,24181431311140196295327761),(1486,981886983818403975),(1487,34155069322960886986653713),(1488,15791237118816493502490),(1489,557138910998504083376164716682),(1490,1589839391898402848),(1492,2213861508018545573910),(1493,1139544860908806301),(1494,86441553765684210439553055),(1495,87971601719431),(1496,123705729687694),(1497,1445724207648178236),(1498,111225787599529900205940815),(1499,626472924366164552817562976456),(1500,1139544862318100653),(1501,4612208486017445126173),(1502,118211594018951),(1503,436899745416740893),(1506,1139536064882999453),(1507,1558361475721683018),(1509,1441205211099496473),(1510,1558361475721682970),(1511,1139544311555875029),(1512,1139544311555596466),(1513,1139544311555612853),(1515,209463475404832),(1516,4612208489316651335712),(1518,1094477526070321287),(1519,1058466873409495179),(1520,9335174029557926109352),(1524,1135043461982617789),(1525,12214992912),(1526,96218006151303),(1527,264937304471297597586343673873),(1530,981870487519322139),(1531,777500098112323837167787278395),(1532,1585388571379499040),(1533,1094477526137757862),(1534,133055739748507),(1536,9335174029561348661427),(1537,37782916796570231252451357),(1538,1139544862318362829),(1539,1089973376687325330),(1540,175934275977248),(1541,136904500240588),(1542,1445740694684819470),(1543,1441220604195176480),(1544,1441220604195110944),(1545,13577348635934797013040),(1546,1139539913106481325),(1547,102816619479187),(1548,130306826453197),(1549,57128644878783260614418486),(1553,932347937874485393),(1554,136901480013993),(1555,1139544861915447469),(1556,842273747310370950),(1557,8412701696994047139994),(1560,9298276039463032807607),(1561,282280554205729115229634494482),(1562,4612122917622981722144),(1563,4612122917623048831008),(1564,6715331001493094449206),(1565,1360181098931675150),(1566,68725986689053),(1567,819740902477504566),(1568,1491059),(1569,37782510941179011878223904),(1570,14020088505352482938909),(1573,1089990971021189255),(1575,123615100291544634567647238),(1576,1441220603993825312),(1577,14020966716625668972576),(1578,14315123789751940145186),(1579,4611951757196500664346),(1580,122407096840658888262115334),(1581,1026944424931295389),(1584,1441184319908610073),(1585,14905419600110645796898),(1586,819754099772031030),(1587,1139531114798727325),(1588,1089990971020664967),(1589,16309305557),(1591,37782510941179011878215697),(1592,119861130453138),(1593,282280555164973319511150526504),(1594,37782510941178462122401809),(1595,3579082731498653696032),(1596,6899902026121131114550),(1597,3579028681705518268430),(1598,1013430876330262673),(1599,1094478076094660755),(1600,846779546028318867),(1601,94905289007702009469853725),(1603,2213875027614258954266),(1604,8966135548799832473746),(1605,986406529719754886),(1606,1094498968963571890),(1607,1094498968963571893),(1609,73450582456316567458594962),(1610,37783101309046964621672465),(1612,1441184319573041169),(1613,1135039063399309484),(1614,100617260753031),(1615,1914088672081821738),(1616,8929061901823105974406),(1617,76473561110659443088392348),(1618,42041784876348427154792627861454028955),(1619,927828394320977935),(1620,120410416078987),(1621,8744666513181148037259),(1622,9187487473232193486992),(1624,8670987648569556943002),(1625,8929061901823105974415),(1626,9298276039463032791218),(1627,6973639401789924311054),(1628,11806479189566281744401),(1629,842270998598467723),(1630,8929210537655454359691),(1631,134156727959730),(1632,101715497132174),(1634,828762948495360138),(1635,5111617873819429409602721307607087),(1636,14362927238),(1637,102816753819818),(1638,995415378779332754),(1639,13825917006),(1640,16107618416),(1641,15033876576),(1642,16913186940),(1643,13577312602188029493265),(1644,833262149740863630),(1646,1099011912359174291),(1647,8264857502583775559738),(1648,56524108186543937176166553),(1649,833262149002535047),(1650,64986588910333893383782544),(1651,134156727500975),(1652,1121529913046352057),(1654,29319845682389375690997777),(1655,12322906976431257542670),(1656,87971601817747),(1657,8301958174457740894356),(1660,626471413208890011438665793692),(1661,96217939001479),(1662,824246152782291087),(1663,986391685037899935),(1664,62266099893248066233385094),(1665,1974499),(1666,1139547611231781052),(1667,13319008618069786681350),(1668,842274847292006575),(1669,9335151511563211866284),(1670,1139513522210095274),(1671,1925166),(1672,6494042137350181625991),(1673,788223404620783751),(1674,1026944424327389329),(1675,9335115476167445512380),(1676,9334975841487306236045),(1677,76171514204273408931692711),(1678,990912328102027403),(1679,74960226922158432969752718),(1680,12987016787981905813536),(1681,13577348635934797389872),(1682,10604142622),(1687,12765628834750780792858),(1688,9664389136),(1689,1139544860908757149),(1690,9187505489283326247058),(1691,9187505493131348123793),(1692,8634067138824709456011),(1696,134704335896755),(1697,9298212923638247186507),(1698,133606367969458),(1699,15101141145),(1700,66499000721096071256989830),(1701,842273746303697030),(1702,1139543211641249949),(1703,125909115519128),(1705,1585329197751590944),(1706,139103523446972),(1707,1026944424931451095),(1708,76473265944722270892425372),(1709,118211594281094),(1710,123159665287320),(1711,9298276039463032750258),(1712,8929061901823173083271),(1713,14362820666),(1714,4612208486565456117789),(1716,235851754471456),(1717,9297875171811827785852),(1719,123159665131616),(1720,74055635513298410416627854),(1721,118211325509715),(1722,73146875104243433854058664),(1723,309519165923789313519502458912),(1724,1121530463741477047),(1725,828762947488833683),(1727,8265069165717538734161),(1728,123706803478673),(1731,12765628834200420999194),(1732,13355924648408021327914),(1733,76171477315281164759933111),(1734,8744265641680712368160),(1736,1026944424931418269),(1738,124806650757288),(1739,8412557571359201657000),(1740,1026919682631073959),(1741,8412526040113757872262),(1742,1099011914909573335),(1743,309519165923789306371401580573),(1744,1012654900665982928595003260938),(1745,990912328102273181),(1747,1094478076094898346),(1748,68915671629080378624761991),(1751,1139513522210095258),(1752,1094495120404078731),(1753,2213861516815712436238),(1755,9003105611335123452051),(1757,927840490828922958),(1758,86446239585456102966550542),(1760,1139547611231748280),(1761,8265123242997524987979),(1764,8633913996085943459883),(1765,1008905284121591904),(1768,225322920576877649162462814222),(1769,136355683876942),(1770,98967590600806),(1772,1094500068475199642),(1773,12322780866295170981919),(1775,1139544311555645621),(1776,1441214007192444960),(1778,1621361843598065703),(1779,8265069139324829949967),(1780,16107069552),(1782,16644177936),(1789,8412728727938667241675),(1791,123315045737123898500644930),(1793,788217906391629969),(1794,106390084321065885076029457),(1796,87421711687819),(1797,1032515441575152628214060523546),(1798,1026944420635943057),(1800,12215091228),(1802,16644292638),(1803,8966135553199758000274),(1804,7708172341677700124820318760296474),(1805,10671472673),(1806,76472675437228434505547921),(1808,981871590655615111),(1809,76472970648196653763477643),(1810,8080601748622762098766),(1812,11584825526706189361181),(1813,1139547611231649980),(1814,9187564041576979857568),(1815,8855148809893817745441),(1816,4464621025927287398432),(1817,136349106462736),(1818,1103507265045233832),(1819,8707655931444491026493),(1820,1121521666642125019),(1821,1121521666642124957),(1822,9187505493131415257245),(1825,1121521666641600657),(1826,122406174417886809864421391),(1827,950361788171845811),(1828,1139544311153205436),(1829,73148092724462484783751307),(1830,6789217058629136621704),(1831,32342123247850964247633937),(1832,76472675473257231524511897),(1833,1032515439619671655611281924127),(1834,120407194837145),(1835,37782510941182860168790047),(1836,9150639005139001606187),(1838,1445717609303105568),(1839,16644685902),(1840,4612231007314721079328),(1842,166029410197518),(1843,9335174031210683146397),(1844,133602945179801),(1845,515043810768819082324989821067),(1846,136354475171936),(1847,85771571437601),(1848,8855491110951476633678),(1850,1080962878159519856),(1852,37783101309046414865858577),(1853,5111711970866114490478215791067284),(1854,9335174031211018780839),(1855,71637008782007447731953696),(1856,309520072839559989372977274906),(1857,85772108693537),(1858,1067478468093370536),(1860,73450656238788712510881960),(1861,911200037070355696843114283038),(1862,15704416362),(1863,1080947480969617441),(1864,86871619936289),(1865,12215058456),(1866,9298239962829606887517),(1868,1135043461848514770),(1869,9298140900131283918875),(1870,92369178402950),(1871,1117015866649149592),(1873,9298212957725321977899),(1874,16242311280),(1875,16242032718),(1876,16912449651),(1878,9150593985088197378200),(1879,8966171583096624423118),(1880,111527207249060129654824974),(1881,279805884750195533073965260814),(1883,1080947483117223969),(1887,1974318),(1888,14362574876),(1889,101167351988383),(1890,6789226065828525613202),(1891,8965946382770330919069),(1892,824246703410528401),(1893,16644784218),(1894,1094495120403980427),(1895,9150512881256066572303),(1896,113810125045899),(1897,1360149213027319846),(1899,5387097863744825597977),(1900,67705712670180088998838368),(1901,842273747645841542),(1902,16912449657),(1903,1080943082251624495),(1905,1094495670428688586),(1906,8855279415932480438384),(1907,4612208489316584226848),(1909,8412701696994047139979),(1910,1932106369059119136),(1911,1089987120784138406),(1914,202863922315312),(1916,6899798441129537486876),(1917,954879131560116373),(1919,37782326473734976247775258),(1920,309517351981630540618521763869),(1921,12483739706),(1922,69291121041790809157195973726378098714),(1925,12765561280206010277919),(1926,264946673646399610962649014286),(1927,37781846714259027175669777),(1928,1008919575892967457),(1929,981863890114265121),(1930,282280554095039643588122443799),(1931,37782510941179011878223897),(1932,12802864578875546140698),(1934,32341680530503392922173457),(1936,309517351981630540618521722909),(1937,100065759469601),(1938,37782879822005744863281169),(1941,86447087842960514755067935),(1942,596719441095838764395118460959),(1944,95662813470735),(1947,15348200029416728420384),(1948,73450176591902205642440883),(1949,710651029405472784137509625887),(1951,100617260425262),(1952,138555109113959),(1953,16913465468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee1c183871ce9 0xc82134c22104d2 0x24a46cb8e750612 0x323455046838442) (w 0x25045c489071d4a 0x17bc2f6821311c2 0xca4583870913fe 0x3b9441581ad0642)) (q (w 0x9a44a6822706b6 0x1a1e3418385100e 0xa243438adb1d49 0x278c75246838d06) (w 0x5143a446878d06 0x97c24b46978282 0x15424b46998d06 0x252c30e8d64892f))) (q (q (w 0xc3419e8e2f19ba 0x201c4a683290676 0x554483850b023e 0x1a6473a84970e92) (w 0x1a0c134894d0442 0x1a1c34b88071dca 0x2b5c7524269844e 0xcfc73a426984d2)) (q (w 0x6b440544978676 0x4cc45a461d8c7e 0xdf43ff4683920e 0xeac2d088c88d0f) (w 0x190c00e4697874e 0x1a3e3478a8e8d33 0x3c0aa886114f5 0x1a3e3478de08d37)))) (q (q (q (w 0x273a137c32b04dd 0x7742ab46a980ea 0x4f41b346ad8a6a 0x2ec00f46b18712) (w 0xb144b58b7a803f 0x1f6c0d988208177 0x27ec2d546b39d22 0x14c425146c38742)) (q (w 0x1b1e14d85f08947 0x2442364cb6d1041 0x35fc48b40f381e6 0x51453546cb8c6e) (w 0x18bc3dc46d382ae 0x18c1f0462f904e 0x16445a040638012 0x274c19243e18682))) (q (q (w 0xba4408834107c2 0xd0c6a743e185be 0xbcc47e459194ca 0x235c78087fe8dab) (w 0x22ac47e8915123a 0x76476446df94d6 0x326064806c8dcb 0x21e221cc44f0871)) (q (w 0xfca382c23914fe 0x19a42ce84b5077e 0x141c284861f0e3e 0x1423e8f0b09d6) (w 0x1a342ae87270f06 0x3044630823504f2 0x287439c8709181e 0x1af435f86bb149a))))) (q (q (q (q (w 0x191432680ff15ee 0xfce1b981330c7e 0xd541f98a1f0fc1 0x214c257834512be) (w 0xdcc099891f118e 0x1be21f9c2d70c92 0xbd419c82db0db6 0x303c6088101046a)) (q (w 0x1a44384896d15ee 0x19341f987010df6 0x406099863f0c8a 0x1a4457b84d70fc1) (w 0x4cc08083530e02 0x12bc4af8e571226 0x1924413864906e6 0x40632488e9127e))) (q (q (w 0xce66ba83951b81 0x16aa1cac1230d51 0x28741a98f0b0c12 0x4cc35e86fd149a) (w 0x1021f9c503136e 0x19e44f1866509de 0x2c0457c83870bb2 0x197430a447d85d2)) (q (w 0xb94681847d1abe 0x179c2f482e90642 0x36ec09b8e5e88fb 0x179c2f482e508fa) (w 0x2a741d6413785d2 0xb456b447d834e 0x1c146ca8a2c8a13 0x8e41748adb0512)))) (q (q (q (w 0xc8419389e30612 0x84c43e460985d2 0x187e0058609131e 0x2f407c81170fa9) (w 0x206c65381ad0322 0x10c36e81530d0a 0x382c769825d11aa 0x239c3fc86bb12fa)) (q (w 0xa4c14787090e16 0xe7413b83e7070a 0xaf41b58d951b66 0x20fc4708da71996) (w 0x16642f585b3117a 0x157c11d8111002e 0xd34109806d08ba 0x8e41948215026e))) (q (q (w 0x47417483270642 0x30f43cf40178c12 0x792021c7b30f86 0x2aac276804300ea) (w 0xe1c32e8c308087 0x18541868573001a 0xba419383210472 0x20ac745882883cb)) (q (w 0x10c59e89cf0efa 0xb541a181b11556 0x10fc6188441133e 0x52427881530cf2) (w 0x2c0408e8e170942 0xba430a857315f2 0x369c1258bdd0a12 0x19e429c8e208087)))))) (q (q (q (q (q (w 0xd2c6af897b19c2 0x17c402184870cba 0x7946d38b4b1d0a 0x854304861f001a) (w 0x15cc57c83270472 0xba41908615061a 0x2eec40d404380da 0x4dc021887c8363)) (q (w 0x6c44734043802e 0x1fe41c3814f11aa 0x7cc6cd88411c4a 0xaac11385ef1b4e) (w 0x186c2b9830d0086 0x5c57c861508f2 0xc9c19086090472 0x156c00bc61f05d2))) (q (q (w 0x4de1fb843e8087 0x6c61d8862d0835 0x33ea0f2c0a10349 0xd04192425d82a6) (w 0xcc0f1441b844a 0x1f0222ec0c30182 0x157c64644a180ee 0x13c615e80b889db)) (q (w 0x247229cc6570169 0x53c77c45f18376 0x199631186128c5b 0x2e02172c5e905c9) (w 0x2c61446a9876a 0x1b7609c8afc8db7 0x2b1a37cc00b1915 0x77c29647058a6a)))) (q (q (q (w 0x6c61dc81b08a5b 0x3c82386ca531a71 0xebc4bd47218a16 0x9be0d9826e8e47) (w 0x345a031c20700c5 0x91474e4739944a 0x11960058464848b 0x96a084c1a70211)) (q (w 0x6b428c425b83da 0x1460a780508a33 0x1c923b2c44f1d65 0x2544e147258ad6) (w 0x15e32780568ed7 0x3b0a391c3b30e45 0x55c7254187830e 0x1d9603c87648edf))) (q (q (w 0x1d415d896b0325 0x1e0e0ee89be8f03 0x1032053c2bb014d 0xe0c6ca4791883a) (w 0x55c65d47a5870e 0xb2c07882868f5f 0x76e0ed80bd0316 0x15c449680410ce5)) (q (w 0x16ec60142878ae6 0x2da23ebc44b0f7f 0x3c7446e47e79a82 0xaec3d947ed8f72) (w 0x279c384854f0742 0x24123f7c7010df6 0x251c3dd891518de 0xaec61b47fb9342))))) (q (q (q (q (w 0x22ac45d87a91152 0x26c23f7c7ef0ff6 0x18ba3fdc0d90202 0x1c72402c7e101fe) (w 0xaec39748098c92 0x1a8635089128e5f 0x20761b98f3b1371 0x1ec2416ce7b0309)) (q (w 0x20f63d487c31886 0x64a41fc1331b0d 0x20ca092cdbd024a 0xfb41eb4237846e) (w 0x21066a1890c9067 0x38ac5aa82951021 0xcb44a5484f948a 0x9942af432d9136))) (q (q (w 0x129e253863890ab 0x18e635e8aa51b11 0x217e715829516a9 0x18de3d986371079) (w 0x1fa2137c26f0fb5 0x9bc44847e992de 0x20f66f3882084df 0x2382430c50311cd)) (q (w 0x22ea439c82b0106 0x21d652a87f506fa 0x2352315c62b1a65 0x7445d7486190c2) (w 0x22761b98b489103 0x152245bc4031dd5 0x1eca177c54b05de 0x233673787ff0382)))) (q (q (q (w 0x1a32471c44b1169 0x111c6ff490985ea 0x26f248cc54b0a9e 0xfec4bd8c0b1582) (w 0xd4c16b8c8d0abe 0x3b8c27b8bf7023a 0x3762495c4871242 0x185c16b8353023a)) (q (w 0x24ac27e866b0c36 0x287437e8921090e 0x1574002825a9257 0x6ac1388da6800b) (w 0x9c61c4810a84b7 0x25cc5348c130739 0x2afa1cec7990f2a 0x2b023cac53515ba))) (q (q (w 0x122c6a2492d971e 0x130c70a493b85d6 0x1a6448149438402 0x254632280d89293) (w 0x17e205dc1b70175 0x113c24845f99dea 0x259e32e83248923 0xa4e149828b1b4d)) (q (w 0x1aec4b5c74b0a95 0x32c17c8b9292df 0x5ac1cf83a104fa 0x32e35c897302da) (w 0x1f020b5cab30081 0x1e720b6c91b039a 0x32c0de88cd09ae 0x2fac0b087b50626))))))) (q (q (q (q (q (q (w 0x1e2c33586071bda 0x1d144ff86930f1e 0x142c39081291a5e 0x105c2d040cb86fa) (w 0x58c058427d8822 0x115435289e70bfa 0x13dc1bf84f282c7 0xdc44eb816885f3)) (q (w 0xdfe29b8e4882d3 0x10463e281c50fb5 0xe3a285c1bd0ffd 0x2f4c42f8e2b024e) (w 0x16862438bbc8a6f 0x1bb2303c4d5156d 0x1a9631184d11592 0x24e235cc5eb126d))) (q (q (w 0x17ac49b85e70b96 0x248471c4721927e 0x69c54e86b28f17 0x1f1609984ea8f6b) (w 0x25d615d80750461 0xc924bfc15303c9 0xdf44014985957a 0x10bc021498d927e)) (q (w 0x214c48f89748087 0x209c4d3c7b9118e 0x26ce0ec8a9c935f 0xe42179c2f31155) (w 0xdac3f742a18542 0x109421184f30532 0xeec23e82d30842 0x110421e83df133e)))) (q (q (q (w 0x9d453285e700da 0x2a721c8c0090bd6 0xa643fd8393039e 0x10c004827505a6) (w 0xa640ea87fa8533 0x107c20e83f70086 0x69c05f847c8533 0x94014841f0532)) (q (w 0x18941c889850bd6 0xce45328d991a36 0x179c5b48d41060e 0x2d64112832105ae) (w 0x13441a185ef0086 0x24fa012c34314ca 0x247c48988b107e2 0x23cc3248299918e))) (q (q (w 0x1c4a169c0d91542 0x69c3fd43078652 0x261426987cd0aae 0x1894311857305aa) (w 0x17ac3c642d58cba 0x1334005848f05aa 0x303c4b2896c85ab 0xe460058d608673)) (q (w 0x79216ac2d50ab5 0x2416a8a9d1746 0x2aa216ac4c30016 0x2fbc45843938bde) (w 0x1ee452b85ef00da 0xe4c3248ec111e6 0x74c2f5811d0bce 0x36454e81e51366))))) (q (q (q (q (w 0x1f821c9c4c30086 0x3fc760811d0f06 0x1d40538395139e 0x29e3248921036e) (w 0x78469b8a570959 0xaf43c580a70f72 0x24842f7806d04aa 0x80455088f31162)) (q (w 0x17ac1c980d90c92 0x179c261804305aa 0x39f46b88660814f 0x209c19480a1064a) (w 0x1d5c4b989a70746 0x2aa45ad854f0b06 0x179c4c489390536 0x24fc4b98cb885ab))) (q (q (w 0x22c42a782d50eae 0xb562f389890f72 0x153c4bf89af0ead 0x2b1424f80170926) (w 0x10bc4c482d50086 0x5a16ac5e70016 0x35043304393885e 0xe5619283210ade)) (q (w 0x1d5c4b983a30652 0xa6c2f38aa90a9e 0xe4c06c8ac5098e 0x109616a86990c92) (w 0x32fa21ec5e70729 0x197418ec31d0bd6 0xe4c050843d007a 0x10f62638ac5079a)))) (q (q (q (w 0x60c037842b16a9 0xf40388125105a 0x279c2a584fd063a 0x3d438487110d76) (w 0xca419e865d0746 0x179c554800b0012 0x132c0f3849f079a 0x121c21e815f014e)) (q (w 0x262c1ca8393158a 0x2b142638425087a 0x192434c839301b2 0xf616a829b0bce) (w 0x2484605899f026d 0xf3424f8c4b0d32 0x1be2ad803d0122 0x13f442f85eb05a5))) (q (q (w 0x1c446ea89e70a96 0x2a8406c89a30c92 0xcf42f380a70086 0x246194806f0682) (w 0x1c0c38884411729 0xedc494840d1346 0xacc71b41258012 0x22ea09bc3a3073e)) (q (w 0xdac4d088a90a26 0x1e8c440815f0312 0x1bec4f3854b14d6 0x217c09b87090e22) (w 0x1854553841d05ae 0x302c4cf806b0e06 0x157c13a8125001a 0x197424380f50bd6)))))) (q (q (q (q (q (w 0x2b1424f8017098e 0xcf41a0806f0122 0x2421783290686 0xa6c2f380a70016) (w 0x1f9c190403d807a 0x1ae2f38ac5064a 0x19e2037c03d14c9 0x302c2ee83870a4e)) (q (w 0xc846258da913a6 0x179c0218601064a 0x2f4c376884e8087 0x156c169862309b6) (w 0x1bc021806b004a 0x29c01e85eb0abe 0x29dc2d2403d8bce 0x21c41948255181e))) (q (q (w 0x2d5403588ab123a 0xfdc20e8a5d002e 0x1c0c48a83e90f9a 0x179c005899f0bd6) (w 0x302c263849f158a 0x17bc036803d1222 0xbca021c0a7085e 0x297447e8393087a)) (q (w 0xf448b82bd0016 0x17bc03685e7014e 0x1a62021c043158a 0x244c2f58043090e) (w 0x29c2f7806d007a 0x19244754043958a 0x29c01e89130086 0x9201ec5ef00da)))) (q (q (q (w 0x29c01e87b50996 0xf619d8e4c804b 0xe340c582970cf9 0x19dc581838e8087) (w 0x385c06f860880d7 0x42a037c2e915f2 0x1872048c0b5098a 0x2d4048850f09ae)) (q (w 0x26403640a78216 0xdac0d58874824b 0x60e31d880a82bf 0x155a0f3ce5d1345) (w 0xc4c4b1427595f6 0xb5639e8b06852f 0x22340df84cb1d25 0x6fe18989630c9a))) (q (q (w 0xbce49084c70a49 0x6fc18ec4c31225 0x258c326888d0c96 0x24ac3a643938626) (w 0x152c20ec281072b 0x130c2ff8913127e 0xd3417988030726 0x13f44b1864b1242)) (q (w 0x74189864d111a 0x179c02042f38c8e 0x74326888d05e6 0x31da179c3130c8e) (w 0xc6428183ed1e46 0x179c46e8479090e 0x12f40ad893f0996 0x131c1798647003a))))) (q (q (q (q (w 0x192c4b1864d111a 0xbce18985e50392 0xbcc1c9c2191911 0x74326888d1a06) (w 0x179c189834d0c8e 0x1096791891285e7 0x223426182f31225 0x192c18989630c9a)) (q (w 0x2de1b980b685e7 0x152221ec75712e6 0x3b8c27e8529083a 0x302c2ff83fb127e) (w 0x192c46e844b1242 0xe4c2af82f319a2 0x741a68963090e 0xc4c326888d0c8e))) (q (q (w 0x21ea1c9c64b1226 0x200c14081bf072a 0xfdc49f8ee30a4a 0xe4c2638c0b0bfe) (w 0x22344908963069a 0x191c00e83130c9a 0x2234261864b1226 0x6fe18989630c9a)) (q (w 0x25cc26580b71d25 0xc6428185490eae 0xbcc668844b037e 0x258c261891311ba) (w 0x192c189864d111a 0x192c2618424816f 0x193444689630996 0x176c79c42818626)))) (q (q (q (w 0x157c2c186650c2a 0x188c2dc85d10b6a 0x2dc23b8b551c56 0x130c60589130502) (w 0x193444688dd0082 0x33441a68647003a 0x2484189896305e6 0x21fa05bc1bf0c96)) (q (w 0x188c33286150916 0x2dc1a6834f05e7 0x19344468647003a 0x328a05bc31312c6) (w 0x12f405b8e2b178a 0x2484326888d098e 0x7431181bf0c96 0x151c18989630c8e))) (q (q (w 0x258c326888d063a 0x3a4a05bc3130c96 0x132c140854b087a 0x223426189130a06) (w 0x6fc18c89630c9a 0x192c05b893f0626 0x6fe15e85ac816f 0x1dc2140c2f31c55)) (q (w 0x1d2438c870707e2 0x32543d942f39412 0x32c3cf431d8d96 0x74c67840cb8f62) (w 0xe560ec8e028727 0xfb45cf85e91295 0x6dc45c890b0266 0x23943e08adb1566)))))))) (q (q (q (q (q (q (q (w 0x2740298089009e 0x157c4a286290eb2 0x2743ac4089905e 0x2244a7441d9276) (w 0x26410c87588113 0x2264a7841d0112 0x11e448581b71065 0x20bc3e088b911ca)) (q (w 0x2f740518aaf0b42 0x1c4044809f011e 0xbe2044c945129e 0x242c2bb8525090e) (w 0x146452887131016 0x1dc0db808f889e 0x204439182c70f82 0xac466c82b30696))) (q (q (w 0xca4181882f1262 0x6dc162808e8147 0x23e417893100ee 0x7840ed81a70109) (w 0xcc57980bd0cf2 0x12fc1dd808f0f82 0xa341458acd0e46 0x28c54a82730512)) (q (w 0x17bc47285e91296 0x2b5c16b83291172 0x241138c9d064a 0x20fc48540859262) (w 0x323406b88e5011f 0xbd411a855d0bde 0xe7c1288a9905ae 0x1c241aa83530742)))) (q (q (q (w 0x1af435d86fd149a 0x157c189894f125e 0x28e4a2834d105e 0x1d0c23c8487011d) (w 0x1b40428ba11562 0x20bc49e88e50106 0x252a047c071128a 0x17bc4418de10bce)) (q (w 0x35e1a986fb0e12 0x1bec1aa85ef1531 0x41c16d8c610e12 0x33c00386a70de2) (w 0xc4c25788cf10c6 0x1d6406b803f069a 0x252a003c0190c0a 0x39642f383550dfe))) (q (q (w 0x24ec00380851106 0x64c0c88071011e 0x20bc49e86050146 0x1e24d8945069a) (w 0x246c472892d0941 0xdc44058b130bde 0x195c59d40199262 0x202c485848715d2)) (q (w 0x23e08e81230266 0x19e43e085b90921 0x252c5348535125a 0x17a4360891b11ca) (w 0x640c98b130bde 0x202c1b5882f1262 0x661b9895306e2 0x6404282ad0111))))) (q (q (q (q (w 0x23c003893d0c0a 0x177a003c82f0abe 0x34543ca852f00ce 0x6629a8557171e) (w 0x19e6a38ab7099d 0x368a042ce391c59 0x196c5dc40898a56 0x482047c5d90c06)) (q (w 0x3b2051c1cb066e 0x13f45b540d792e6 0x3b627d84f707d2 0xfa43a58bf909e5) (w 0x4740c98a4f0d76 0x105c2e440ed81da 0x4862d88678820f 0xf3a0edc13b0da1))) (q (q (w 0xa2e334870f0ca2 0x1fa2146c35b0cf1 0xe7414542ad8986 0x140c77f428b8742) (w 0x13fc2808a2285b7 0x2ebc678877485f3 0xa443ed8e910822 0x323400e439d834e)) (q (w 0x1046729801c879f 0x105e3d380771115 0x180a20ecaaf0349 0x15cc71a44258bc2) (w 0x11f628f84f6887b 0x72247caff055d 0x1d1c00e44918c32 0x12b60208b548943)))) (q (q (q (w 0x289a10cc2190039 0x3b02267c4d70122 0x42c26781ad098a 0x135c08541ad816a) (w 0x1e840d9879c899f 0x71c0db87c689a3 0xdcc1a944d189a2 0xe046ca452f8266)) (q (w 0x6be0d787be8adf 0x22c449c81190d71 0x120450d893f1686 0x46620183b11242) (w 0x179c08c84bb1225 0x148c5db893c8233 0x22c40d7893f0c7e 0x5440ab8913104e))) (q (q (w 0x10fc1e8844108c6 0x23c42f583d3126e 0x24841d883b50232 0x24e4201808b0012) (w 0x4662f7806d0bce 0x267c21f80091991 0x100c49088030232 0x7208cc8dd0116)) (q (w 0x181417841af890e 0xb8e171801c85e3 0x72231c6150039 0x185c00e44878c26) (w 0x16d64e0801c8b63 0x72249c6050925 0x120c00e45c98c46 0x1216242801c8907)))))) (q (q (q (q (q (w 0x72246c48d0039 0x183c00e448b8916 0xba6174801c8bbb 0x72176c2ed0039) (w 0x2acc00e42eb85d6 0x158630285608bbf 0x722f0c605153d 0x2cec00e460f95f2)) (q (w 0x18565aa801c8c27 0x7230bcad70039 0x1aa400e461996c2 0x188e5e7801c8c3b) (w 0x72312cae70039 0x17fc00e463f9602 0x19465c5801c8bff 0x72300c6010039))) (q (q (w 0x31ac00e465b8ea6 0x1a66649801c8cd3 0x72353c6051941 0x181460346a9991e) (w 0x49e093801c8d73 0x72313c6270039 0x181465946d1994a 0x1bc658e801c8ddb)) (q (w 0x2ff237fcce90039 0x181468d47198c0a 0x1d1e63f801c8e7b 0x723a9ccb50039) (w 0x339c00e4775948a 0x1e366c5801c8f07 0x723cacd5f0039 0x2a2400e479d9b3a)))) (q (q (q (w 0x1ed6593801c8f3f 0x723f3cda70039 0x341400e47e997f6 0x20ce3028d708fdf) (w 0x2ce242fcbd10039 0x181431948638c0a 0x1de630287788c67 0x7243fcdc10039)) (q (w 0x2d2c00e48839b62 0x23c66ec801c911b 0x72490cddf0039 0x1814567492b9b6e) (w 0x253e715801c9263 0x724b2cbd30039 0x39a400e497f9662 0x156e302855a930b))) (q (q (w 0x3a9a24dc6050935 0x18146e949a78c0a 0x26ce763801c935f 0x724dccb5d0039) (w 0x3b3400e44db89b6 0x1dbe302876e937b 0x7243ec87d0039 0x18a400e496192c2)) (q (w 0x127624e801c8c53 0x72219c4330039 0x1814634459b8b36 0x270e3028eee9383) (w 0x117a4e9c6051895 0x229c00e445f8c0a 0x275e3028cbc914f 0x722eac6050ba9))))) (q (q (q (q (w 0x1814039498f931e 0x106020801c80e7 0x720cdc19b0039 0x3b8c00e49dd9d5e) (w 0x6ae0d5801c93db 0x7209ac1350039 0xf9c00e49f39cce 0x15662ac801c87cf)) (q (w 0x72055c0ab0039 0x112400e46af8d5e 0x118630284608893 0x102a4fccadb0039) (w 0x3a2400e440b8c0a 0x2216442801c93f7 0x72332c6650039 0x56c00e422f845e))) (q (q (w 0x278e4f1801c82b7 0x72172c2e50039 0x181452e4017802e 0x280e705801c9403) (w 0x72304c6090039 0x187c00e44ed89da 0x282e5ee801c8c3f 0x72507ca2f0039)) (q (w 0x21b400e45098a12 0xbde17b801c90db 0x720b5c16b0039 0x213c00e462b8c56) (w 0x96e12d801c909f 0x724a4c6051291 0xa4c00e493b9276 0x207640e801c8527)))) (q (q (q (w 0x72140c2810039 0xdfc00e415f82be 0x1a96352801c86ff 0xe42003c0070039) (w 0x3a6400e43918c0a 0x116622c801c8c0b 0x7229bc5370039 0x168400e406f80de)) (q (w 0x76256801c8b43 0x22d20f0c60703c1 0x2b4c4c744ad9352 0x23aa303c213034a) (w 0x244c32486430432 0xc62052c607014a 0xe1c1b146079646 0x1b4414385dd1b32))) (q (q (w 0xaac2f782131242 0x29ac30346d18906 0x4744e88cd30da2 0x89c04f81a3034e) (w 0x2ae450084790446 0x12ac67d81530016 0x33646724223844e 0xc9464e830306be)) (q (w 0x76411189d119f6 0x12ae255809f0346 0x27c0d189d11959 0xf9401746078956) (w 0xbe75684df096e 0x181c4b1849b0c2d 0xd7c68f46078446 0x258c1928c9d0606))))))) (q (q (q (q (q (q (w 0x181c592822319f6 0x197412446d1813e 0x3a02124cd0b0cb2 0x333c23b87830c36) (w 0x310418c8cd10392 0x17bc2f685e914d6 0x3401a82488cb3 0x97c1ae86590cbe)) (q (w 0x17b42f4811d054e 0x16542ed800c806b 0xac41b18d13058e 0x33ec0a989d1006a) (w 0xd1c25582230bd2 0x181c59286d1013e 0x346848660806b 0x344c1638595087a))) (q (q (w 0xd1c01a835f0562 0x2c9411185e919f6 0xd6368809f0c0e 0xd7c15882c70811) (w 0x185c64e841b067a 0x181c3688035064a 0xd604f8cfb0446 0xd8c1cb85c9052d)) (q (w 0x4f42ac846318f2 0x8140fb895503f2 0x52c0a780350406 0x54c2f7845e840b) (w 0x81601a814b040a 0x3da111c1af14f5 0x44c254817b061e 0xbb43a3848b01c6)))) (q (q (q (w 0x191c38e80f79456 0x44e10280350c96 0x3da0bdca3b106d 0xda207bc2051882) (w 0x3dc1738c170552 0xd4089817b034a 0xd61028a3d040a 0x3de16582c70021)) (q (w 0x7ca089c13b1479 0x18c2102ccfb147a 0x84433c86770bae 0xa9e23c883e8493) (w 0x2f82173c55f12fd 0x72c1ce430f8412 0x3b621aecdcb068f 0x112c597443d975e))) (q (q (w 0x12ae1d78e9e8953 0xc422acc6410f4d 0x26fa039c0730986 0x11ca2edc1d3027e) (w 0x2c141dd84bb0bca 0x27b41ef81af0832 0x11ce0de87f28833 0x1f3c0e588910a6a)) (q (w 0x7042ac88908c0f 0x181c0e0c895038a 0x2f1426484d88ab3 0x18f444b44d9912a) (w 0x156426c87f28c63 0x19040da44d98c0e 0x162c41b4559912a 0x2cc043808d1872))))) (q (q (q (q (w 0x35522c5c19d0167 0x5ce44a858b02e6 0xe34632823f0235 0x2f40b9818b0716) (w 0x5d46aa41738166 0x22540598173033a 0x19dc11f83488167 0x6740b881750236)) (q (w 0x2ce05980c5017e 0x2340b8cc39033d 0x394463240b38166 0xcc01b8c391c3a) (w 0x13640d385590166 0xdc0e087f2806f 0xdc23987ce806f 0x5ce318889e8167))) (q (q (w 0x22540e588911c86 0xde05980370f9e 0x71c4488a290f9d 0xde01b87a7039a) (w 0x714059ca291121 0x5d63f981bd0f9e 0x6720e0c1a70235 0x75461c4473834e)) (q (w 0x225470681b508e6 0x23441b41d582ea 0x28a40da4087810e 0x7540e080ef010e) (w 0x11a437a41c182ea 0x8620eac0bd017e 0x2c940ea8087012a 0x1a431d8a79036a)))) (q (q (q (w 0x12fc265897b113e 0x5d40d38895098a 0xc2415044738382 0x4e40ce81810aca) (w 0x16c20c0c1150092 0x272c06f819d81ba 0x6d4721852d00e6 0xdc0d388950302)) (q (w 0xed40e0811502ea 0x8fc1848c64806f 0x14cc53c80c70316 0x69c44a8e431a2a) (w 0x7a039c3b502ea 0x2fc0ea895d051e 0x6d45928087017a 0x22541da803700e6))) (q (q (w 0x70408a8175034e 0x150423988950a76 0x7e2398175112a 0x5d40d381710369) (w 0x5d200fc01f0066 0x7e00f88951c1a 0x7c3d381cd0165 0xce16b85b0803f)) (q (w 0x22544968e4311f1 0x71c3d3403782ea 0xde00f87cf006e 0x2242039c479090d) (w 0x7c3e780370396 0xde2618344803f 0x11bc4b4408792c6 0x1fd40e288aa8167)))))) (q (q (q (q (q (w 0x2ce2c780b2818f 0x83c0598bc51a99 0x4a448541718bb2 0x17ac02041759016) (w 0x6d61f280be8303 0x7061ce81cb0a15 0x23b20eac47d0a71 0x23c211fcde1057a)) (q (w 0x258a150c699131e 0x2bd444a83099816 0x23dc06043e5835e 0x112c226889b0f4e) (w 0xa3457a446f912a 0x2b04309851d1832 0x19a41e781af0986 0x11ce0d784b8851b))) (q (q (w 0x9c20b81e3017d 0x64c03884b9158a 0x54c35d8815003e 0x10a4265854b0e96) (w 0x55c2a286f10842 0x184c1f2811d0292 0x225415081af003e 0x256431284fd0a8e)) (q (w 0xa840d7828d1122 0x11bc59743e5912a 0xeec4458891083e 0x9c334828d1332) (w 0x1bc42d083cb079a 0x11cc1f48157077a 0xa841f289ed09ee 0x225400f83cf0d52)))) (q (q (q (w 0xfec18443e5835e 0x27b41f288950abe 0xd4c30d80328613 0x7c443837517b2) (w 0x84c43540339142 0x7c1de80e51086 0xcc0a984b91116 0x1f343f9816b023a)) (q (w 0xf940d785250a46 0x354c3ab869309fa 0x22541848d571122 0x5ca019c01f1116) (w 0x340c44d8033098e 0xce1f2834f07ca 0x29a45da85bb0f2d 0x5ae3a68a1d0ea2))) (q (q (w 0x2d5a0b9c65d0bc1 0x7344264309839a 0x38244284015802a 0x192426188ee869f) (w 0x21121bacdd508da 0x8441ba43e58c9a 0x22521bac20f0416 0x8443da879d07ca)) (q (w 0x83c2b9820b0ada 0x844107820b0812 0x83c105840887cb 0x1ed408244098422) (w 0x105e2b9856d0812 0x8445078e471305 0xca45e587de8843 0x1bec53283430e12))))) (q (q (q (q (w 0x108416b89a108da 0xdcc1ba8911141e 0x24946ea8643115e 0x105c2f4806d0bca) (w 0x83c108820b10d2 0x19442f38286882f 0x19cc512838f0a56 0x15b4108834d0812)) (q (w 0x15c41dc820f0ae6 0xf9429e4429882e 0x22bc5128389142a 0xdd41dc83b70852) (w 0x3b440bd43e5882e 0x21dc2368825004a 0xa1c0c0892504aa 0x5e429589010ca2))) (q (q (w 0x289427e836b071e 0x15b4108806d0ce6 0x15c41dc820f0ae6 0x11e450782eb115e) (w 0x5e621083131306 0xe3c29582870ca1 0x8442f78673144a 0xee410785730ada)) (q (w 0x1eda0bcc1790ae2 0x734079835d164a 0x244410782110416 0x13f4690418186ea) (w 0x5e62048178850f 0x1e743ef8f171201 0x11b422585910996 0x15b421085eb11b6)))) (q (q (q (w 0x22bc1ba89110ae6 0x1b415e817910d2 0x24a410782110416 0xd762f6840907ca) (w 0x140c0c08bd71559 0x1924477879d1202 0x24442b9856d1baa 0xdcc1f2892906ea)) (q (w 0x844105817910d2 0xd7449288af041e 0x2ebc1a741818812 0x3cc40087b719e2) (w 0xfc40d381c5039a 0xd74492818100da 0xecc457817910d2 0x23142b183b9076e))) (q (q (w 0x244410782110416 0x3ce1f2892906ea 0x15cc2b684090f69 0x1904079c10501e6) (w 0x5e638d884c820b 0x10fa0c0c3ad0116 0x2d42105c08b133e 0x257a107c96d0266)) (q (w 0x3cc1054211804a 0xd3e55483a08417 0x1c821aec0b71e05 0x12d21bac06d0c92) (w 0x38121d9c54f0e6e 0xede22a8ab515c6 0x72418c8beb08ee 0x1021dcccd319a2))))))))) (q (q (q (q (q (q (q (q (w 0x3cc1dd43e58926 0x1026079897a8777 0x2b0220bc0f30a45 0x3cc564442181e6) (w 0x4e07980128853 0x32008c0f30021 0x3cc605400d81e6 0x11be07985c288db)) (q (w 0x2572239c0f30bfd 0x3cc292447d81e6 0x12fe0798af08927 0xf4226cc0f31789) (w 0x3cc40843d181e6 0x14760798a1a8a17 0x3452291c0f314d9 0x3cc69a452581e6))) (q (q (w 0x14ce0798d968a5b 0x36a229cc0f30f3d 0x3cc478453b81e6 0x15060798e3a8a7b) (w 0x21e22acc0f31c79 0x3cc4dc456381e6 0x15b60798c2a8acb 0x37ea2b8c0f31c45)) (q (w 0x3cc09a457381e6 0x162e07988f6826b 0x36422c8c0f3156d 0x3cc62d45c381e6) (w 0x11a607984688bff 0x27ea1e3c0f3078d 0x3cc1b0460781e6 0x25e079809686c3)))) (q (q (q (w 0xf82309c0f3133d 0x3cc6cc43e181e6 0xbde07982f68c63 0x234a320c0f3109d) (w 0x3cc721464d81e6 0x1a6607988b68cb3 0x1a92368c0f31259 0x3cc13a46a581e6)) (q (w 0x19e079806684eb 0x116200cc0f30031 0x3cc042445981e6 0x1bd60798e2c810b) (w 0x229a0f0c0f303c1 0x3cc17d471b81e6 0x3de07980f685f7 0x10622edc0f30bb5))) (q (q (w 0x3cc150441981e6 0xa36079828c8543 0xe7a079c0f31aad 0x14ec19247219706) (w 0x14b2106c20d067a 0x33221fcc40307f2 0x25d43ab44b7896e 0x232427c84fd0bfa)) (q (w 0x6e60dc892310ae 0x14b61d483a70f89 0x14b427583011031 0x231a180c3a9074e) (w 0x1964461453b8c96 0x6b40db81bb0f56 0xc4c1ae45fd9032 0x9541b88c8686bb))))) (q (q (q (q (w 0x51c0d688a30fee 0x232408e815102ae 0x192426188be8e6f 0x1d1e463863d119e) (w 0x231a3a8c63d119d 0x121443647838c7a 0x22fc32488c68f2f 0x1f4c0e584a88f3f)) (q (w 0x230c1d383a50996 0x1ede465879f0e8e 0x1edc3e2c783119d 0x1f362f588bc8f6f) (w 0xaf439b47d38f6e 0x100c2ef85ef10de 0x1f4c49d8ac50e0e 0x1e7c0d787b7117a))) (q (q (w 0x1cde29d88891196 0x17a443747b78bce 0xe9408e8b090106 0x20640dd8737074e) (w 0x22f429e87471186 0x346458247b78f6e 0x110406085e5082e 0x2d3c597858b11a2)) (q (w 0xc0c08b81c503d2 0x22f419381a30652 0x9c01581770fee 0x4fc1e683dd005a) (w 0x14f425c82d102a6 0xe9c1d281af0f6e 0x1d1c461853b1112 0x11b20bbc79f0e6e)))) (q (q (q (w 0x1021eec5c9180a 0x18f446783dd0bce 0x1cde3cf88c702ee 0x290c45182e90cb5) (w 0x179c68188c9117a 0xeac2f4886f0bca 0x140c29d88890752 0x1e0c46781771182)) (q (w 0x196e461873711a2 0x1d4432d84c30f3d 0xd1c597465b918e 0x130c46183478896) (w 0x232c1d383a5143e 0x222400b82e90cb6 0x4744f147378a76 0x157c037475186d6))) (q (q (w 0x14ec44481770e6e 0x14ec30088888e6f 0x130c5a788c28f07 0x22341c288d10fee) (w 0x1e7c39b863107ce 0x1e0c19e83410652 0xba4193853b1112 0x1cde3e2853b1112)) (q (w 0x26c40c85fd07ad 0x23041d483a700e2 0x22f439b88a302ee 0x4740d288188f07) (w 0x1da43a184eb0a5a 0x95438385a70f06 0xe9c3e688c91276 0x1cdc45183a90756)))))) (q (q (q (q (q (w 0x943cf81771182 0x169e45e853b1112 0x69c3a1875f0fed 0x68c1808113023a) (w 0x230439b88a3147a 0x14ec44488bd02ee 0x16e43f788d08603 0xe9c4648697161a)) (q (w 0x17b432d88cb0756 0x1d0c5518ba106d6 0x17f429681330e82 0x1cdc45183011032) (w 0x169c43781771182 0x24ea180c53b1112 0x27418043ab8bda 0x169c43783ab0e0e))) (q (q (w 0x22f429d8889004a 0x230a180c7c50f3e 0x1d0439689570e8e 0x23041d383a50a5a) (w 0xc0439b88a302ee 0x32621d5c65b1196 0x1eac3a282c512e6 0x74c0ec84eb0fee)) (q (w 0xe9c0d281a3023a 0x228c32d88cb0752 0x20640bb88c10e6e 0x4740d2453b8756) (w 0x255c3958a4d09d6 0xe9c1d2853b1186 0xc040bb88c10752 0xeac40c865b1196)))) (q (q (q (w 0x4740e9819e8757 0xea427581290fee 0x1cac526852d1032 0xc041d580710876) (w 0x5dc46083a7074a 0xd1a29dc7371146 0x1fdc29d88c314ea 0x14b408e81291032)) (q (w 0x10ec3958a4d09d6 0x228c18083ab00e2 0x230432d88cb0e6e 0xea41d383a502ee) (w 0xc0632188c682ef 0x5da1a3c3711c51 0x106c2b141778602 0x15145824301841a))) (q (q (w 0x1f40988192874b 0x5dc07c8da08263 0xea62b78134874f 0x321d5c04107b9) (w 0x89430b43dd8836 0x50451d443b801a 0xe041c2843b028a 0xb1c68841418fce)) (q (w 0xd9c2f185b68877 0x9b420285e51962 0x14ee24083ba8a5b 0x8622b7c08d0349) (w 0xf2624584b90792 0x13422d3c4010bbd 0x1acc08585b78da2 0x17f60e887328bc7))))) (q (q (q (q (w 0x642252c4a51d59 0x66c343465b95fe 0x196a0cdc36b123a 0x19a444246978266) (w 0x2c36e8d008e0f 0x20c209cc139001e 0x1b746b5472b8366 0x1cde2818b228e67)) (q (w 0x5dc0ca86b50321 0x190428f8884832b 0x8341ee46b58c3a 0x1d7e1c383668e8f) (w 0x279238bc1770e2d 0x16d437883cf093a 0xf3c31481f68de3 0x192c37880d90066))) (q (q (w 0x3432378c6490c86 0x25323b4c00d0a66 0xf9c48b89070e6e 0x4742618479035e) (w 0x83430484b907ba 0xf766f48cd10a12 0x14260aa81570e91 0x2c39bc29b1421)) (q (w 0x1274109806d01ba 0x1e0e66889390c86 0xf261e484010a39 0x1e0c5508de90a79) (w 0xe7c11a80d28803 0x1e0e4b986930742 0x17fa177c2ef122d 0x26b42a544d589aa)))) (q (q (q (w 0x74470145ff934a 0x140c4f58c0e8f3f 0x1ede4f385128f57 0x33443e2c5eb1275) (w 0x245a3e6caa11bd2 0x37a410c45ff8bfe 0xd2a3e6caa10f9a 0x256a3e9c77510be)) (q (w 0x135413a47df8986 0x14c42ab41dd83ba 0x9fc6c442758842 0x4c41d3427f87da) (w 0x130c55044d58322 0x5dc4e3453192b6 0x1a160bb86848feb 0x1a2a344c1770d11))) (q (q (w 0x5dc377468b82ee 0x1fde0bb8a228ddf 0x19fa38fc1770e3d 0x5dc62c467f82ee) (w 0x20460bb8c4e9003 0x2a1a12cc17704b1 0x5dc1f8481982ee 0x20960bb8e4487e3)) (q (w 0x8c2421c17715a1 0x5dc0a6423182ee 0x21160bb8918829b 0x33420bbc17705f1) (w 0xca4330823d0fd2 0x152c3ab8973073e 0xdac1c4867b134a 0x5c668423d8b92))))))) (q (q (q (q (q (q (w 0x13845508041085e 0x13844a6823d129e 0x157c1ee887c847b 0x1d442d542f999a2) (w 0x1ed423c861b09ce 0xbe466885030c1e 0x1d3450e874b13fe 0x8f6550823d0a26)) (q (w 0x8f611e826919a1 0x152a0a0c14113f1 0x1aac3a5810f02ce 0x11ac59586bf0d76) (w 0x43e0dd832b01fa 0xb1c16586a91ce9 0x21cc22e855f00da 0x1ef41e3841f07f6))) (q (q (w 0x1e2429384190a3a 0x2d3c47083bd129a 0x10241968ac50972 0x43c3f287230996) (w 0x14f408e8149100e 0x168448b818d0376 0x6bc55c86171136 0x43c51c882a821f)) (q (w 0x27e4668410f8b42 0x142420087491106 0x15942af410f821e 0x43e087828d02cf) (w 0x3a3c0dd84271055 0x256a06ac91701aa 0x245c0878907047a 0x36206ac7df01aa)))) (q (q (q (w 0xc340b9410f869a 0x29e0c680a682e7 0x33320ddc9f50f0d 0xbec37a423d87ca) (w 0x406080810e851b 0x24da087c1c302c5 0x3b7c52b87b917de 0x22c440181190bd6)) (q (w 0x1b40a3811d085e 0x46606c86490bde 0x179c0d7842f002e 0xdc43c08d3082c7) (w 0x36476089b10246 0x1b40e1c1ad0402 0x6043098e6a858f 0x1a6429083ad0d66))) (q (q (w 0x3c00481a7035a 0x17bc169806c8303 0x6042f385df0bd6 0x121427c852b1952) (w 0x10bc00b840309f6 0xb4e22a87a88597 0x10bc00b809d058d 0x32ac33a805a813b)) (q (w 0x35041718cf913aa 0x242f585ef1422 0x100c27d842f002e 0x22c04e405b8bce) (w 0xebc165854500b6 0x13e427d84850bbe 0x245202dcca90806 0x172c0f787bb0372))))) (q (q (q (q (w 0x1c2405c8ea312fa 0x22c554834f151a 0x100c27c84fd00e2 0xf4c21f408b80da) (w 0x17bc43a85eb0116 0x16c29c83d10d32 0x177c21780170012 0x13ec24281810bce)) (q (w 0x16e654840309f2 0x36427e85ef06e9 0x60421780170bbe 0x57c27d84851952) (w 0x13e402d851f0a42 0x166c08c405b8806 0x179c1d7842f002e 0xe44b8408b80b6))) (q (q (w 0x157c04585450cca 0xebc1d885eb0bce 0x3c0a3866f0012 0x10bc00b805b02c6) (w 0x172c459408b9952 0x24d204ec8b51176 0x1bec384878f0cd6 0x186c16b809d06a6)) (q (w 0x179c03684870922 0x4742f585ef0abe 0x3c33784fd035a 0x22c28e88751952) (w 0x10bc00b81630806 0x1a9a02dc05b028e 0x22e02d800f0012 0x172c75441198bde)))) (q (q (q (w 0xeb47468de900da 0x98c1f0849a82bf 0x57e0af836b06ce 0x13f40af84b70415) (w 0x32a42f380091422 0x3cc2b0852d0902 0x55c20184f91686 0x17bc02d811913ae)) (q (w 0x2834236849a8233 0x46402d89d702ae 0x310402dc5ef0116 0x228464a87a68117) (w 0x46644d8899110e 0x24743ff8c451155 0x16c1a2415f90e2 0x22e201808b0bbe))) (q (q (w 0x58e62082a10689 0x16c2f581818abe 0x36202dc08b02ae 0x6bc27b408b8c92) (w 0x1cac26287ea8373 0x1a320f7c8310be2 0x1c7c4b982c318c2 0x15dc1e087570e26)) (q (w 0x31dc2548d5309fe 0x130c48e81cb0896 0x219c49985e9129a 0x210449f863d12a6) (w 0x6bc2078277121a 0x11b43f5850b08f2 0x254c1a183410dfe 0xc94194893f0c7a)))))) (q (q (q (q (q (w 0x327411382e30abe 0x11dc2f788e71176 0x3a6c58442638bda 0x261c2fd42779082) (w 0x215443442c79d62 0xd0c19d833f0f2a 0x6b43f581410c02 0x6ce174818d0366)) (q (w 0x11040ec84951239 0x27ba165c0c1017a 0xb2c3e182bb00f2 0x185c036823b042a) (w 0x9450588e70bda 0x12c5a6814b1412 0xb2e0a089f905d2 0x64c2f68f31002d))) (q (q (w 0x1aec4f382cb1062 0x4741cf87090e22 0x22344fc836b051e 0x1ed2165c29304ca) (w 0x21a4165855f0cba 0xca47a18341067a 0x2ec448e42cb8c02 0x6f40e28a0b0fd6)) (q (w 0x53c0a5880d1412 0x6cc4188609027a 0x192447d41b38596 0x53c09d88748597) (w 0x26604c81a285f3 0x13ac23c8d5b0595 0x69c4208ba10e86 0x17b42f7809911ce)))) (q (q (q (w 0x243445d811d0012 0x24fc17c814f02a2 0x22ec05b88a08133 0x19a04cc099029e) (w 0x130c4a9406783ae 0x75e49f863d0202 0x20c40db81b31176 0x9e461941b79142)) (q (w 0x1b441654279846a 0x24fc45d81d70aa6 0x6dc3e181b31062 0x2dd45f741b78626) (w 0xaec45d880d10ea 0x74c1468f4083af 0xfb447341d783ae 0x203443a876b0332))) (q (q (w 0x1f0c238873309fa 0x1b475181b703ae 0x24fc2f289470bd2 0x66648681b31176) (w 0x1ca0dbc7c50431 0x25cc60440738c36 0x153c2c187570cc2 0x112c07641d796b6)) (q (w 0xbee2dd8aec8597 0x354a196c1d30345 0x1364124434f8e96 0x114c0bb42498716) (w 0xdd6681879482ef 0xc0e18683030b61 0x10f21d8c2ad0fb5 0x2b5442643c799e2))))) (q (q (q (q (w 0x2ebc1a68a2b19be 0xf4e1fe856c87a3 0xf760d78c190811 0x1ee20cec48b0339) (w 0x27fc3a58549089a 0x3c4c18484e70c7a 0x132c0b6899108f2 0x3c440cf811d177a)) (q (w 0x233472a81a70142 0xa5c00f416d811a 0x120c11e8042852f 0x118408a800d0bba) (w 0xc945a28327177a 0x3954213816d052e 0x23400584c5119a 0x69c26580a10052))) (q (q (w 0x62c215867c8053 0xe2c26c811b0692 0x23340b680f1007a 0x8242648409098a) (w 0x8c04681a70052 0xa650084b88047 0x244a01ec35d003d 0x68a021c7b9039a)) (q (w 0x126a011c1a70046 0x69c5d7408d8986 0x130c0e38dec81e3 0x8c0788291055a) (w 0x3c60d385568047 0x131408ac4cb1025 0x8e01185e30046 0x1aca08dc4bb0a49)))) (q (q (q (w 0x50c27a4115822a 0x34740bc416d8912 0x5b605a802302da 0x5b40c5c5290811) (w 0x7ba0b6c0b50d66 0x2d4244814303aa 0x7561fe8408839b 0x1acc01181cd02f2)) (q (w 0x75435941cd82da 0x614182882c83ab 0x3bc24480e30316 0x8c0d381d502f2) (w 0x38e33180b50d66 0x38c0a3814302f1 0x8c05a816d039a 0x38c2db84c501c7))) (q (q (w 0x42c0f0804481df 0xa82022c0e301de 0xb440fc801f0c8e 0x291c01189e902a2) (w 0x202a022c045034e 0x704265863b038a 0x57446680950432 0x38e0d381a3008a)) (q (w 0x2542658e6d0431 0x1140ae80e31c36 0x69c0cf81c1119a 0x7c05b80c681c7) (w 0x2334071800f1d92 0x17f401e400f834e 0x30c120803a807b 0xf4007403b817e)))))))) (q (q (q (q (q (q (q (w 0x2fe57783ba807b 0x28ea021c64b0085 0x30e01181a719e2 0x10e0618043003d) (w 0x69c061c13b033d 0x3e01e800f0086 0x3b5a01ec1c70f51 0x33c426282ad0186)) (q (w 0x3a0a021c023034e 0x10e0078043098a 0x30e0d380410aad 0x3c42e181bd0305) (w 0x131415680c30986 0x3c022811b0ed6 0x1b44048400f8086 0x13142684043801e))) (q (q (w 0x42021c00f0086 0x452022c38d0716 0x1b2007c00f0086 0x13142f140438562) (w 0x3c1338091822a 0x30c26281088187 0x67a061c00f0122 0x69c46683d10376)) (q (w 0x30c00780910046 0xa440e583c68047 0x30c0118427073a 0x3e0d3800f0122) (w 0x2ebc41d80b7106d 0x17f40e88cf11c12 0x174430a40238092 0xee0da803a8093)))) (q (q (q (w 0x1b2048c80118c5 0x55c2b840c384be 0x38e5d28512818f 0x3be1d483850269) (w 0x23f2078c16b1aa5 0x315c48e410992ee 0x10043a441158212 0x22643eb889a8237)) (q (w 0x4d644588870fe6 0x1e0a0a1c6490d41 0x13c4151416b856a 0xef4584416d854a) (w 0x22ac59988b282f3 0x6164f3829c8307 0xef44ff82a70971 0x62e6a984a90e96))) (q (q (w 0x6d6197868d1089 0x154408787110745 0x2a2a087c077058a 0x6ee47289450106) (w 0x51c27b83d30a75 0x7360da8c0e838b 0x19bc15784fd12dd 0x3b42258401100e)) (q (w 0x216a076c18d0106 0x22e20e8c1eb1da6 0x15cc4f641bb8376 0x77463e84d083ab) (w 0x14143b141dd834e 0x17ec142810683d7 0xcc419a83991a46 0x1f743e487e10b0a))))) (q (q (q (q (w 0x62083c3370fca 0xe7a00cc7b903be 0x2b7426e41ef9766 0x41436881df0a4a) (w 0x4cc76542418a6a 0x257a142c9ab04bf 0x254c405852b0372 0x298a091c123023a)) (q (w 0x18f40d7893f0cae 0x26ac091811d136a 0x48e24d818d050a 0x39640dd857d1b11) (w 0x2a9437385e51336 0x23945d686bd0d82 0x179c036890b127a 0x20c16341bb8bd2))) (q (q (w 0x23944a58285857a 0x1b42f68006852f 0x6342258297053b 0xa5e472894b127a) (w 0x1c2436886531bc1 0x2eb452886bb0f82 0x23944a5893d057a 0x63414b891b053a)) (q (w 0x1c0c3c88678853b 0x321c3e0836b0c26 0x17ac4a28e591c9e 0x2c8c03684fd057a) (w 0x2b1423c84830bde 0x252c48580390012 0x242c2f5829c8543 0x77c40542a78376)))) (q (q (q (w 0x321c13a87c106e2 0x251472c84591c9e 0x17bc03682bd054e 0x242c14e82a11236) (w 0x258c4af81bb1296 0x26ac091849b12a6 0x266c00089028377 0xc4c2f2863d1cbe)) (q (w 0x1ee214ec5e900da 0xa8648987e1020a 0x126c4b185e70539 0x112c3568912853b) (w 0x188432981070882 0x18f415e8de11346 0x1c2472f8d0f12b6 0x166436086bb14d2))) (q (q (w 0xa9e0418d0e820f 0x41e08381931cbe 0xf5c584847916a5 0x354c48942ad87da) (w 0xd1c40186d1060b 0x20fc23c849105ae 0x1aec37e8a4d0e96 0xfb40c543098d7a)) (q (w 0x20fc075847e8317 0x94435b874300ba 0x5a45d0840f0d3e 0x194c21087350d0a) (w 0xcdc26a80f91006 0x62c48982a10482 0x1f404083090322 0xfb45cf87b9055a)))))) (q (q (q (q (q (w 0x397c4cd88531206 0x188c257863d12b6 0x6ec14e81070abe 0x257c24d81231356) (w 0x95464f405d92c6 0x7c4275899b0e82 0x1c0c36683e90bd6 0x11044c484530fee)) (q (w 0x2c8c71884ff0a02 0x2b142f7847900da 0x247c4ad89b500ae 0x77c32940eb8c7a) (w 0x95413a87b9190e 0x17ac4cd84591c9e 0x244c2f7806d057a 0x18f44ad890301d6))) (q (q (w 0x6ec14e849b136a 0x258c02e81231356 0x11fc345873480bb 0x6ec02e8edc81d7) (w 0x266c17f83ce80bb 0x1af437e85e50abe 0x257c72f80830326 0xf3a0b4c5e900da)) (q (w 0x16c0d78ac503ee 0x179c0b4418b893a 0x41c14b891a82d3 0x273a083c95f0aca) (w 0x1b472c82bd0106 0x12e20ddc18d000e 0x14ac4f683e902f2 0x1af437e83471006)))) (q (q (q (w 0xf3c16b81af0326 0xf7475641798abe 0xdac29580190cf2 0x6bc1a383531006) (w 0x157c1e782d70c46 0x5645c783048033 0x279c29e8ab1017e 0x1dc3dc80190e02)) (q (w 0x188c0dd863d02f2 0x63472f81070abe 0x257c0d7816912b6 0x157c1e481f88033) (w 0x6402d8ac50316 0x7da00cc95f035e 0x3d0a083c4910e1a 0x48c24d89ab0032))) (q (q (w 0x27b200cc96300ba 0x12e424983bd1526 0x15c29e815915de 0x3afa02ec1af031a) (w 0xb0c00241238106 0x30446f082f50582 0x1aec37e87090a5e 0xce44b6865b0d7a)) (q (w 0x1842002c13306e6 0x4cc00c83730b8e 0x9e20b4c8b91216 0xd546078c11019e) (w 0x1aec37e87090a5e 0x5e609983730d7a 0x5a64b181690fe1 0x6ee4d581331389))))) (q (q (q (q (w 0x77e1b98e611321 0x20c4ad82470325 0x26ac1b985e51a1e 0x5a600c81690376) (w 0x5a60b485eb1cbd 0x256c5d685e711c9 0x315c32d82bd02f2 0x242c0038a9900da)) (q (w 0xdcc189818d125e 0x1b4440140079336 0x16ec05d8b850f72 0x403685e912b6) (w 0x240c1b9831307da 0x6fc14540bb8c7a 0x397c2f3895b0b76 0x18f448181df0176))) (q (q (w 0x97c1b9899b000e 0x126c0b480191356 0x14f2003c96312be 0x126c4af80bb823a) (w 0xfa40644169800e 0xef42af89ed0bda 0x12e430281590926 0x10bc29e8ab115de)) (q (w 0x3260d7818d0cc6 0x13f40ddc61b17b1 0x1d642d38995033a 0x16c0c58ac50abe) (w 0x6bc1b980c911ca 0xb5c0b383ce8193 0x164a0b3c6fd06a6 0x754472419d885e)))) (q (q (q (w 0x303c19480f3033a 0x32448d81670e16 0x172064c1af06e6 0x181472f855f054e) (w 0x1760d78057158a 0x303c19b84c50761 0x17448981670e16 0x3241b986630c7a)) (q (w 0x126c4d5816912be 0x1e4b180070032 0x257a00cc96f0325 0x1e003805d801e) (w 0x326473808304ed 0x5a63758e650461 0x1c2a0cec8e31149 0x27842e041bf8822))) (q (q (w 0x182c13f41d58a9a 0x77e5268aa5107e 0x1db40ef86bd1e55 0x247c79684ff0dde) (w 0x111c2f986431d1a 0x48c52741df8886 0x77c0998e8d07da 0x198c2f28431134e)) (q (w 0x7c619e82e083bf 0xdcc1f98123134d 0x48e0ef84311d52 0x26740efc55f0e0d) (w 0x3644d884b109fa 0x5f212fc5c90756 0x2ac455784b9004e 0x3d403484790312))))))) (q (q (q (q (w 0x864265846d18ee 0x10b41ed873f023a 0xb3c1f685e900da 0x1ea42f282e71166) (w 0x140c4528441089a 0x1fec25e80411176 0x2420bec18d04be 0x199c1188193078a)) (q (w 0x20e4456818d085a 0x314c75f86c5114a 0x1d344b98a49143a 0x5f42a687570e96) (w 0x97c45d85031162 0x2eb42bd86388123 0x17a40368ea30192 0x32649f88e7128e))) (q (q (w 0x144a0bec25f0bca 0x97e1b984110e9a 0xd5413ac7b70e01 0x24412f817c84ef) (w 0x2524048c0070246 0x5f61d588e88247 0x211c0da84cb0fb1 0x2044422425f91fe)) (q (w 0x25f40c98a8b0436 0x97c60787090d76 0xadc15a87830eae 0x1b40418255151a) (w 0x211c48183130bd2 0x24341b988d511fe 0x179448288a902fa 0x1fec04880070246)))) (w 0x634048812302fa 0x91800e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,297137347494770285183347638311),(2,170160127251583925510346505020022592888854),(3,16644522015),(6,98967590600839),(7,1761313),(8,98967590600843),(9,98967590600851),(10,8264798949741574537249),(11,102816619053134),(12,3579082699059637731342),(13,411078048925822023393198867443441444667426),(14,76473745632143375913828466),(15,12214255649),(17,10671595665),(18,136903090692231),(20,981902929555505267),(23,614085967264501841669525717127),(24,237501021814816),(25,986406528108871734),(26,118210050777247),(27,16711950518),(28,1117024661265236065),(29,62870046262691171625173126),(30,837748699420696601),(32,995415378846400626),(33,792727004046802990),(34,1139514620849135755),(35,968387181864665235),(36,9335174026811630264434),(37,1058448728715944075),(40,986391685037809803),(43,100614307520609),(45,14698537099),(46,2031649),(47,2434149142818697482735793425457162),(49,53199119357152700186869899),(51,1085491219952558233),(53,9335151500564874297500),(54,1425454),(55,8338910223695779127410),(57,124252666609747),(66,1121528813467689120),(67,1843382),(68,1139531115805499549),(69,14362820711),(70,15101255795),(71,626472924402940925382088851629),(72,4888615377511710487860243239010335),(75,8080516178031825715357),(76,9297947230505981272188),(78,5111761502068100979982040536834080),(81,4464548958985185861649),(82,1008902534469935200),(83,10469253151),(84,7600882812768327196816),(85,9187537010630480781426),(89,9187564045973415370897),(90,123155906789409),(91,483383),(92,8855491099955487432747),(93,120410952581147),(95,118211728785612),(97,102815948431406),(99,9335038892432046751883),(100,343044673596302643139914593927634104877087),(101,539789010548616072404778049552),(105,52174511276858908223245567086349860904),(106,1080982120619196528),(107,15975443379911454359581),(108,14362820694),(109,15975704552955713945614),(113,4612122917622981787680),(114,4169401053257620783118),(115,626471412470475264000325443616),(116,55919571413138104478072858),(117,282276323961615239049438642182),(118,326707464120252114610011304481604677926943),(119,68613440133636077340803186),(120,5050775591026824264560340260847648),(121,123709890978007),(123,810745251450986635),(128,9298140915526728638496),(130,139103321661585),(131,579424250811919991410277793906),(132,8265123232001669980187),(133,86871888822305),(134,990912328102273183),(135,279803768244459379704197259281),(136,100617260744847),(137,96217939026059),(138,41875225666774143691723367617107591199),(140,5111761502068101385352187964997664),(141,1080984316354281584),(143,842274297670393994),(144,9335043406478376927403),(146,87420772114478),(147,9335174021861613166706),(152,10551947481160811274251),(154,39881586467482248629499642078407606304),(155,96722773211589328304013344),(156,927837191421534355),(160,842273747042017394),(161,123155906224161),(166,1022662088029581465168818470943),(172,837756402579759239),(173,76473745654662473360932978),(175,7707939643711617854771332781965404),(177,124259512303798),(179,1032510002922002713037804888090),(180,130869909538296972857040910),(181,71946777714159531832676183560560132128),(182,91282754872004453815599118),(183,37782879876059936313434141),(184,9335174030107010637969),(185,16443187315),(186,9150566931048664883227),(187,117269973917192983598030929),(188,47688589932264868859357303582451032087),(189,80273610948662),(192,128657558814902),(193,7018293146508572174869041974296602),(194,106689917456018088499822607),(195,7932942225992777457819),(197,8338914727846504489074),(202,1002817873374779577945752330262),(203,18136064199188363872485390),(204,76171218979794941218095218),(205,623989486545600564960034553917),(206,8855364999164914704442),(212,5903674261699917045793),(213,846779546564911218),(214,10604478497),(215,120410953375858),(216,1139547609620979900),(217,1135009922716500082),(218,479138343840596640478122039811007288967193),(219,118209782112370),(220,990912328974418034),(221,9039467599403590058016),(223,794795288359371641648386105375),(224,123155772538913),(225,7896044219950267760687),(226,8117553798961519894667),(228,15704965226),(230,3925366737142264389427441299863147660848660505),(232,1360219032015683619),(234,39881586497174370317364903431702536224),(235,75264634791078725962563616),(237,788217906391654539),(238,8302025738897377697825),(239,9335174026261740306546),(240,123709756219537),(242,113810125045895),(243,4169401053256681381920),(245,3579078218551633723421),(247,4612208495361817772064),(248,136901480063123),(249,91819019944070),(250,94018043199622),(251,98416089710726),(252,124804368777350),(253,111234457600773039487164461),(255,14905419600110310195234),(256,14362591262),(257,95117554827398),(258,788221754682327186),(261,7822351843439678726283),(262,1121499123834855559),(263,27506087995559712257204246),(264,117661637206151),(265,1859759),(268,118211325616242),(270,10846928735012546469894),(271,10847144912192706764806),(273,70730241089747271422132338),(276,1661890388665163808),(277,95668787273862),(279,9335174030110500823154),(280,1072086298937728802744458010638),(283,12282372265),(285,11678310537),(286,8154442781860782784658),(287,4169450606596746240032),(288,9335169517713907490961),(289,12215107614),(290,101715027239046),(291,1292595219489218592),(292,1139543210299138205),(300,17531121683048928624328710),(301,70729097265501268822294642),(302,986391134476689543),(304,106692315775975040398090319),(305,76170259573439080132739186),(307,123707608785053),(308,1080966727188471920),(309,62870636635067122243977356),(311,67706561197861987200262158),(312,9334903784441547784225),(313,1053944578930204810),(314,1418702608608747552),(315,309514329630048393313460158490),(318,1630361895557537869),(320,626472923849592661209804882034),(321,8855419053355559501905),(322,4169428075405744922655),(323,12987503185538090393632),(326,1121528813467205789),(328,123155504037921),(329,842273747243212914),(332,623989486508427838791505797152),(336,1139466787260399632),(343,10551803340134145040398),(355,34155954793723862473629710),(356,995415378242396298),(357,542281209981927381692559122446),(360,986388934379659398),(361,6862837375895211745338),(362,2535566147433517388745280015540250),(365,37782510941175713343291418),(366,11289920815357093109778),(369,100617462112370),(370,132503701987442),(371,1121524962358108274),(372,102816619585650),(373,100617327632498),(374,102816350888050),(375,106394327572132634890567759),(376,837768498751094899),(377,41875550224929795667250472380984057888),(379,9335173996571838972018),(380,1134994527674785853),(381,309519165923820841466545692704),(384,9187320822454533054599),(385,115461137539186),(387,6825804271210400710688),(389,626468388938715869480406302854),(391,1139547611030020277),(392,14362787955),(394,7018308004812538888719964559761467),(395,23878388113937700028153887),(396,14631223386),(398,39881383643373516288566959917022797856),(399,828762946549137542),(406,123705729720462),(412,37782289436121743336136726),(418,1753270),(423,1855545175393820704),(430,1523767),(432,1013430876665798801),(442,9298276038360434098290),(443,10551929466763308425241),(447,1139527816330846322),(456,837770147750010995),(457,123705729720467),(458,1013406134097363089),(461,898782251622495135889449672765),(462,123155503128600),(466,5111746643766533032005462230925468),(467,15089589791725851959306),(469,76473745654661374050680946),(470,123155906691105),(473,29319661228462737555980310),(475,309519165923789312967666040849),(476,5111761502069503500052271492104224),(477,14228750536),(487,1017933926738837618),(499,9335110950026084720754),(503,34155733486838173957218329),(504,309519165923802827065821356064),(506,12175328519691929477130),(508,9187428922041809649803),(511,8634058098081557733406),(515,8264929562378313613464),(517,579422134970316159343226077299),(520,1032479775902164654429017956383),(523,139103053766856),(525,136901479964807),(526,968389382431301786),(528,15101255884),(530,623994626214584615929455706284),(532,16711950540),(534,7600896314764337471503),(536,12483190842),(537,1139528917520367730),(538,109412398870107956041179215),(540,12322933991431280402446),(541,6457139642003507781767),(546,66497856833793073716871316),(548,9335174029557523357810),(559,8043748803316745814131),(561,134155586650226),(562,824254400059138195),(563,9298001285247925452954),(564,132505379938449),(566,16711868620),(567,1085491220020125856),(569,1139547609620996210),(571,16912924796),(574,1810641),(577,118211795902578),(579,134155586912370),(582,120410684416114),(583,148570637919755583192276615182),(584,124258908258418),(585,121510733349021),(587,8855270421928506237040),(588,5801323809674264364125649811922976),(589,2031731),(590,1017933924591100018),(591,118211795869831),(592,1139547609016713330),(593,1139534414541709485),(594,9150593988386933588120),(595,138555110105268),(597,136354475909272),(598,1080966175620202557),(600,29319845736439718850330655),(603,14161600646),(607,136904298864847),(615,1121520012877856801),(616,86871620321313),(620,139103053611165),(621,5132066192176010650078611258933362),(628,12765583798203610259485),(630,1053962723757801586),(647,14362001441),(649,1585335794821455904),(652,2176931990524217401358),(653,29319661219454985995280398),(654,1139531116342493384),(657,1139531116342476954),(663,11585118278274758623263),(664,16107970672),(665,842273747646120104),(667,76473745587108477003858034),(670,120410952908914),(671,1950091627691499545),(672,136904298963101),(673,9298172442926029996188),(680,2066251526631850197006),(684,1121520016233332893),(685,1753203),(686,282280554095039643588122443794),(687,1917155),(688,1859699),(689,98967590625448),(690,1058469622188793970),(695,87421510361223),(709,1085466478256726161),(710,13282196222757367775272),(712,123709890977992),(713,968389382431506615),(714,16108036264),(715,74962293209714411527602344),(720,986406525491798130),(724,1941731),(726,1695790),(728,134154512908402),(730,842271545871089778),(735,55916988558237004380626976),(738,1139531666031222972),(740,139104933027954),(741,37783101309053561758670880),(743,12322934001327489499150),(746,8670893063630325391475),(749,123709756268701),(750,134704335839346),(751,986406529451376754),(752,136355884990579),(762,34155069241904340769439775),(764,4169450593402606780464),(766,100615985537169),(767,106394327572168921727565936),(768,102816686727282),(770,1135043460707532914),(771,8043744285425212391538),(772,102816619380850),(775,1017928977057505394),(778,1139547610761887858),(779,102816619479154),(780,1121511768218574962),(782,9335133493865563725938),(783,102816619323506),(785,1139534964968824946),(786,124259646742642),(787,1121520564580032626),(788,1017931725567844466),(789,1139531664151781490),(790,842260551895662620),(791,5829819701717679595542),(792,98967590600871),(793,626472622134709627167352127603),(794,101167351849095),(795,41875550200192758055287337251053502480),(799,124259109585010),(800,76473745587108476802629746),(806,9335137985368885264541),(808,9003029041347177382002),(809,136349911326779),(810,1022419930287661190),(812,136904298438801),(813,18136064199188913963876374),(815,9335174029561348718773),(818,1139547610090717298),(820,15168348274),(831,1751918947952836614),(832,123617277192007762168791065),(833,8855419042361449373723),(835,1008892086827352125),(836,1823976541990764550),(838,15089887040847405711394),(839,34156139337725794039750688),(840,3514655),(841,3547451),(842,309519165923766794971811274812),(843,27505276271257128777539606),(845,8634062628076712738963),(846,3579082731498116702239),(849,3481873),(850,76473745564587181741637746),(851,6863013049819072610419),(852,1017933926738862194),(855,70729060313450380912541810),(856,1139513521471742109),(857,123155906756641),(858,42041886280971223102890197797936889970),(860,837770147146121331),(861,3383583),(865,37783211944481457986469920),(866,3547423),(867,131957100494895),(868,9298167939323516395550),(869,1080987069696835665),(871,3186983),(873,9298167922280885215325),(874,38884462676249622268006569637300264992),(876,3350823),(877,102816619544723),(878,87421711704209),(879,5111746643766496111482519551737903),(880,4169216388078565064718),(882,1013410532143808657),(883,3481903),(886,6863013049819072684147),(888,1017933921571094631),(891,3383607),(892,120410953334931),(893,3383611),(894,3416379),(895,1121520566123569266),(898,1139534414742806685),(899,9335174021863693795442),(902,1053963273782313099),(905,4169432579003828797472),(906,5111746641952664380945541043281967),(907,2028456387322359838346022978994186),(908,121510196109427),(909,626454183912765950797248815218),(910,80273610948710),(911,1837523629186318408),(912,1012731670813146644380595273760),(914,57491484122092335728539755907505143818),(916,34156139369251542462447686),(918,3481935),(919,264946674421302480244974952462),(923,100617260417071),(924,1139540462124204220),(926,76171514195235423082831987),(929,3514715),(931,1121499123834781831),(932,1080944184179867760),(935,13024225507760060760090),(937,9298276030114432434290),(938,7784962898852928110624),(940,1116972981198831736),(941,3383655),(942,8855364996965891448886),(943,1139513521673158810),(946,4169432591649756012561),(947,8855491084563197567006),(948,76471457997162163891142791),(949,123708950962321),(951,8080637777418975797363),(952,1053922586415644778),(954,1139547610090455154),(955,13825138766),(956,76473708626048742719709299),(959,4612231007314721071136),(960,2213820975621899239441),(961,8782565638935489725668479102959648),(962,26296350451642499535708185),(965,1121520017106231398),(966,76171477238698530483658866),(969,37783211994004011390222362),(971,1121520566727778418),(973,3383659),(974,1099002568590942322),(975,788217356501598353),(977,9298212975316300472413),(978,1139535512979595432),(981,37782510941179011878289440),(983,986391134678147211),(986,1099002566443196530),(987,1932112966128984096),(991,309519165923789306921090285597),(994,968387731620257906),(997,684627416971264024),(998,16107331696),(1001,76472896852210410891444338),(1011,846779546565165170),(1012,842274297670320242),(1014,510074821463145431833873080352),(1015,1139547610761625714),(1018,264949393471234821048244518918),(1019,1747451636638908488),(1021,9298140915528608497696),(1022,827016490425324027076103684110),(1024,14942272545964605792262),(1026,391234996908447230999887470623),(1028,80273610948695),(1032,15089702383366206349318),(1036,255045873156951779398740230154),(1038,37783138157505163081015310),(1042,14942074387581001416719),(1049,74053569468954404325539955),(1053,837749804301860922),(1054,8265069173412978876431),(1055,104576031409769848825667615),(1056,9298212975317508284491),(1057,14351832620417824284678),(1058,123323420671525002857275424),(1060,8855274911783164182555),(1062,1008886590141939808),(1068,10551893420373096783894),(1070,8633918497494601515146),(1072,9298140911124588765262),(1073,138554908246131),(1074,4169450593402606714912),(1080,9298240005718076661856),(1081,8855364983772758269967),(1082,138550948626493),(1085,1585335794820972573),(1086,842273747310264434),(1087,1139547610493157490),(1088,87421711687815),(1090,76473745587107379573063794),(1102,4612172457768638611488),(1126,123155772473377),(1140,14631485530),(1145,15705227370),(1146,136355549724784),(1148,16644751542),(1156,123616354661143794283773986),(1173,9003065053099081228402),(1176,1062978718233084019),(1181,1053960522586808434),(1185,15100788766),(1188,14630674522),(1191,1139547609687883890),(1192,14362820723),(1194,842269349062525062),(1197,16644964464),(1199,2031830),(1200,1017914132777820274),(1201,2031798),(1202,1139534962821079154),(1203,136905640829094),(1205,226505905635360),(1206,10551947470165694996502),(1208,16644833376),(1209,3547457),(1212,1117015867118985368),(1214,3383599),(1215,1121520564311597170),(1216,981886980193509403),(1218,100617461899378),(1220,1080943082252017745),(1221,8855148803293056737310),(1222,138548934918205),(1223,124255217016946),(1225,2213825487468602114080),(1227,12282380345),(1229,16644915306),(1232,11585037196439035723823),(1233,1441214006924009504),(1235,13825368142),(1237,16644522042),(1239,136353267212366),(1240,12482961466),(1241,6789226065828525613170),(1243,10551947470165694996494),(1245,11142315338119512449038),(1246,986406526565572722),(1248,981902925864427635),(1249,950361788238839923),(1252,1441220604195176496),(1254,109962371203209),(1257,981902930159394931),(1260,455617246170844980279215652895),(1261,14508844000472858901004302),(1262,8634067138824910782578),(1263,2213825479221526577166),(1265,846779546565034098),(1266,963850593868234838),(1267,3514721),(1268,10671570977),(1270,990912328974811250),(1271,2213825487468333629454),(1272,1860030631871299598),(1273,9335174026808475754610),(1275,8855364983771751915550),(1276,842273747041992818),(1278,436899745416740896),(1279,3383643),(1280,119860928594035),(1281,1032495794575179479080858001434),(1282,2914855805465093472273),(1283,309519165923766794971609792538),(1285,842273745229897842),(1292,1657386792527921199),(1294,3416445),(1295,136901480038553),(1296,932333094467510411),(1304,1139543211641364653),(1308,120409073901710),(1309,100615112966278),(1310,96217939001483),(1311,102816082550923),(1316,3383631),(1318,3416411),(1323,102265051201597),(1325,2066251526631850164238),(1328,14362476560),(1329,837756402579324955),(1331,113810192195729),(1332,3481969),(1333,1135030266030686301),(1335,1441182670238515217),(1336,2066251534878657216526),(1337,34156139382775536758947882),(1338,87421711761561),(1341,8634062630277010899082),(1342,4612208486565724749856),(1344,1445688469694595098),(1345,2213875032012842336282),(1349,11142315338119445266446),(1350,2213825487468602064910),(1351,13577312604388260962351),(1352,87421510361227),(1355,80273610948723),(1357,1715904447336824858),(1358,113810192195719),(1360,16107880560),(1362,3416427),(1365,131951059410991),(1366,14020088508102268911676),(1367,118211594535055),(1368,118211594535046),(1370,13577366650333239574576),(1372,118211594215559),(1374,936862535503896711),(1377,851282596235452572),(1381,12281339943),(1382,136351858401432),(1385,15033327712),(1388,29319845736435871566487583),(1390,123709823721632),(1394,9335110971468977643707),(1401,8154384215269987958920),(1402,120410617782426),(1411,1441220603993653277),(1412,23879015370781403396653070),(1414,13356005721448725102666),(1419,3579028655864109285390),(1421,708166386865487349836331925536),(1423,12765709902292852490266),(1425,3579082731498653351962),(1426,96217938993297),(1428,13577312604388663763017),(1442,100616656593031),(1443,94904624852840169098043423),(1446,986391134678106271),(1452,136901479940249),(1453,4169432588351288246304),(1459,1058466873409683661),(1462,9298140884736309698590),(1463,711647911263723535),(1465,1558330689396105298),(1467,10738720907),(1468,96723363809133159824875552),(1470,11806425144171730042905),(1471,9335151511563212128460),(1474,4612172457219889520669),(1475,11142306355109513519118),(1479,123708816728209),(1480,1053937981860438159),(1485,24181431311140196295327761),(1486,981886983818403975),(1488,15791237118816493502490),(1492,2213861508018545573910),(1493,1139544860908806301),(1494,86441553765684210439553055),(1495,87971601719431),(1496,123705729687694),(1503,436899745416740893),(1507,1558361475721683018),(1510,1558361475721682970),(1519,1058466873409495179),(1524,1135043461982617789),(1526,96218006151303),(1530,981870487519322139),(1536,9335174029561348661427),(1537,37782916796570231252451357),(1538,1139544862318362829),(1540,175934275977248),(1542,1445740694684819470),(1543,1441220604195176480),(1544,1441220604195110944),(1546,1139539913106481325),(1549,57128644878783260614418486),(1553,932347937874485393),(1554,136901480013993),(1555,1139544861915447469),(1562,4612122917622981722144),(1565,1360181098931675150),(1567,819740902477504566),(1568,1491059),(1569,37782510941179011878223904),(1576,1441220603993825312),(1578,14315123789751940145186),(1579,4611951757196500664346),(1587,1139531114798727325),(1592,119861130453138),(1593,282280555164973319511150526504),(1594,37782510941178462122401809),(1595,3579082731498653696032),(1597,3579028681705518268430),(1600,846779546028318867),(1601,94905289007702009469853725),(1603,2213875027614258954266),(1610,37783101309046964621672465),(1613,1135039063399309484),(1617,76473561110659443088392348),(1619,927828394320977935),(1627,6973639401789924311054),(1628,11806479189566281744401),(1632,101715497132174),(1634,828762948495360138),(1635,5111617873819429409602721307607087),(1638,995415378779332754),(1639,13825917006),(1640,16107618416),(1641,15033876576),(1642,16913186940),(1643,13577312602188029493265),(1644,833262149740863630),(1649,833262149002535047),(1654,29319845682389375690997777),(1655,12322906976431257542670),(1656,87971601817747),(1657,8301958174457740894356),(1661,96217939001479),(1662,824246152782291087),(1663,986391685037899935),(1665,1974499),(1667,13319008618069786681350),(1671,1925166),(1680,12987016787981905813536),(1682,10604142622),(1696,134704335896755),(1700,66499000721096071256989830),(1701,842273746303697030),(1702,1139543211641249949),(1705,1585329197751590944),(1708,76473265944722270892425372),(1710,123159665287320),(1713,14362820666),(1716,235851754471456),(1719,123159665131616),(1721,118211325509715),(1723,309519165923789313519502458912),(1724,1121530463741477047),(1725,828762947488833683),(1728,123706803478673),(1734,8744265641680712368160),(1738,124806650757288),(1743,309519165923789306371401580573),(1751,1139513522210095258),(1761,8265123242997524987979),(1764,8633913996085943459883),(1765,1008905284121591904),(1768,225322920576877649162462814222),(1770,98967590600806),(1773,12322780866295170981919),(1776,1441214007192444960),(1778,1621361843598065703),(1780,16107069552),(1782,16644177936),(1794,106390084321065885076029457),(1796,87421711687819),(1800,12215091228),(1802,16644292638),(1804,7708172341677700124820318760296474),(1816,4464621025927287398432),(1817,136349106462736),(1827,950361788171845811),(1831,32342123247850964247633937),(1835,37782510941182860168790047),(1838,1445717609303105568),(1839,16644685902),(1842,166029410197518),(1846,136354475171936),(1848,8855491110951476633678),(1852,37783101309046414865858577),(1855,71637008782007447731953696),(1857,85772108693537),(1862,15704416362),(1865,12215058456),(1866,9298239962829606887517),(1869,9298140900131283918875),(1873,9298212957725321977899),(1883,1080947483117223969),(1887,1974318),(1888,14362574876),(1889,101167351988383),(1890,6789226065828525613202),(1892,824246703410528401),(1895,9150512881256066572303),(1896,113810125045899),(1897,1360149213027319846),(1901,842273747645841542),(1907,4612208489316584226848),(1910,1932106369059119136),(1917,954879131560116373),(1921,12483739706),(1922,69291121041790809157195973726378098714),(1925,12765561280206010277919),(1926,264946673646399610962649014286),(1927,37781846714259027175669777),(1930,282280554095039643588122443799),(1932,12802864578875546140698),(1934,32341680530503392922173457),(1938,37782879822005744863281169),(1947,15348200029416728420384),(1951,100617260425262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb435d834f1bd1 0x5f63a78d208247 0x269c21881231a1d 0x27fc6b9883e8437) (w 0x37a4746825f869e 0xfb42818ad884f3 0x269c13c843084ff 0x48c4d342798722)) (q (w 0x86c218827900da 0x48e4a4855b0122 0x63421682bd058d 0x343c10dc8b5114a) (w 0x11b213cc8b1033a 0xd3c4a680498092 0x2eb404186bb103a 0xdcc0df8c108517))) (q (q (w 0x238415e804911ce 0x1042f6806d0516 0xa2e72b8cd4837f 0x17b403680e71541) (w 0x12c427e828b0b92 0x9e40df80d90eee 0x39e0918091000e 0x9820dfcc250c81)) (q (w 0x140c17d854d0aea 0x36402081bf1176 0x22cc10d864900da 0x22c445288b5033a) (w 0x97a0cec55f12fe 0x97e4a3894d04c6 0x4cc0c68f190629 0x97c1b9850302fa)))) (q (q (q (w 0x4cc2af897f037e 0x24da0bec041033a 0x5b43fe857f0002 0x20c36086e70e5a) (w 0xc4c0be806d175a 0xbd478a4001833a 0x1a4c607896d0a5e 0xb0c16089730d8a)) (q (w 0x39c4556889d0f32 0x2364473886106e6 0x21fa0bec8df11c2 0xd04036823f0b06) (w 0x19040df85b906d6 0x23840be801d129e 0x25fc18980410002 0xa2a000c19d0abe))) (q (q (w 0x67400080d90e0e 0x24400380e70abe 0xa1468740018246 0x240c14188d5120e) (w 0x1d6c2cf8580803b 0x1ca43be87730f06 0x161c1e08b29043a 0x210c34487f70dae)) (q (w 0x219416082c3050a 0x392073c12b025e 0x2e82072c081078a 0x394073817d9dda) (w 0x7542dd85110a1a 0x1040df890d06e6 0xa1403688a90626 0x23fc14188d5120e))))) (q (q (q (q (w 0x25fc4828903108e 0x23a4003801d0abe 0x604881230002 0x140bc84991a1d) (w 0x3640208049123a 0x179448b86430c92 0xc4c003818d0b32 0x235c48789131156)) (q (w 0x1a5a002c00111fa 0x1b424c825502f2 0xeac48e83730bd2 0x243c4558313031a) (w 0x22c48a88fd11ae 0x31ca00ec913000e 0x1bf44ec852f0586 0x83c35e832904a2))) (q (q (w 0xc4c4b683390cb6 0x344075409186e6 0x4c43a18081107e 0x2440bc8ba1136e) (w 0x24741b98a070a0e 0x243c4258313037e 0xaf47864091895e 0x242072c18d107a)) (q (w 0x370c47e88d70082 0x394036808b12fe 0x2454569801d122e 0x23f408480050abe) (w 0x1c00088ab1226 0x1852002cc410003 0x104479b401d8b9a 0x334423b83730a06)))) (q (q (q (w 0xd140208049199e 0x142f283191e06 0x1a72048c001000e 0x333c06483ed0a06) (w 0x1041408f030392 0x32618c83450abe 0x333c23b875d04fd 0x10414080b70392)) (q (w 0xd140648f030abe 0x1c04880050632 0x60008cd30002 0x62002c4c7082d) (w 0x190c00cc18d14c6 0x1932048c4fd0a56 0x2de1b58a570362 0x1c741a082250645))) (q (q (w 0x5c40e282f11baa 0x298c24740c98492 0x28143dc80c91006 0x190c041818d016e) (w 0x1b42f28e8d04aa 0x1be404884c70bd2 0x17a403680830862 0x200a048c55b000e)) (q (w 0x30205bc0190a2a 0x11a437686b90476 0x1ee415983bb00d2 0xdcc05b8a05151a) (w 0x190c746893f04aa 0x131c25e85e50df2 0x1c2f4806d0106 0x24600080910862)))))) (q (q (q (q (q (w 0x32648f8845127d 0x62048c0910ab5 0x71200cc4fd0a56 0x298c58b40e5898e) (w 0x131c00c818d038a 0xe4438e8de90896 0x131c24940e78c86 0x24fc05b80e501d7)) (q (w 0x190c1c8871d01ce 0x298c3a740b78df2 0x13f42958d2114ae 0x11411082b081cf) (w 0x18427c818900b2 0x120477d81e3028e 0x443868a1f00c6 0xc3c07382f101ee))) (q (q (w 0xe4438e85ed1bd2 0x392008cc250c86 0x1efc6bb880309fa 0x1ee4008893f06e6) (w 0x3a3405b807100ee 0x6341c8871d0bda 0x437c8431000e 0x2446f4844b0c86)) (q (w 0x4bc20983f48023 0x26ec2e787271a42 0x29240a687570326 0xd3c0b486bb12fa) (w 0x440368083057a 0x190c6f4891f10a6 0x4048843109c2 0x1992008c9a70ab6)))) (q (q (q (w 0x1bfc2c940458426 0x17b4031c55f00c3 0x192406c8091835e 0x1a05bc0071162) (w 0x24600080110122 0x108c6ae844904d5 0x157c5bf86410856 0xc3c2f680e70ce6)) (q (w 0x1e4a072c5e90b92 0x13dc16b861b023a 0xeca073c491090e 0x1f4095818f0e2e) (w 0x1444073847902fa 0x16ec6bb84fd0a1a 0xdcc2f6855f126e 0x1dc3dc80e519aa))) (q (q (w 0x247c429851b00e2 0x36455086490896 0x17a40c680b70122 0x1f600380010022) (w 0x41c048cab912cd 0x1aec3a5854b09fa 0x1e7429e811d0326 0xb2c45a85e50abe)) (q (w 0x22c404581af0432 0xdcc75140b78106 0x124416b835306ae 0x6bc23985e50abe) (w 0x27b41f48dda81cb 0x11b425c8529077a 0x1bf439680e501da 0x4740c986bd0d82))))) (q (q (q (q (w 0x2dc04181af0a7a 0x19041a0887e81cb 0x14dc0ad838b0b1e 0x6433b855f13ba) (w 0x121a00cc5c90bca 0xdcc27e8d030376 0xd4c48480c881db 0x1bf43a5824d046a)) (q (w 0x1aec0cb8ba913be 0x2c240c984b30d7a 0x13cc27b83e9023a 0x20c429891f01da) (w 0x12d2076c3730c92 0x32440883c30206 0xad43c1873b0eae 0x179449b8255151a))) (q (q (w 0x19240418853123e 0xadc484410386e6 0xe841cf80c9049a 0x1c243a5835306aa) (w 0x64c35e86bb0dfa 0xdcc07684790206 0x112c550801919aa 0x192428d891f10a6)) (q (w 0x36405b80830626 0x1c03e806d01ca 0x237a00cc0010022 0x1bf41aa82550bca) (w 0x13b203ec8a50d7a 0x27b406083fb0b16 0x564013852900d2 0x1c455884b9017e)))) (q (q (q (w 0x1eb4234807d0326 0xdcc29e811d0f02 0x17a4239806d11ce 0x186425e88a5031a) (w 0x2a6c3354069835e 0x39c30d82d709fa 0x157c738879d0922 0x1f623988e7035e)) (q (w 0xb5c55880910b61 0x378438486fb06a6 0x2ec03e85ed00da 0x238423988e706e6) (w 0x229400381af00d2 0x4400c88dd0116 0x6656980118002 0x2452034c4730115))) (q (q (w 0x1bf41aa82550bca 0x14f408e81930d7a 0x24741b9818d107a 0x244c2f4806d00d2) (w 0x22ac00380010032 0x44489808b0022 0x7bc194859280d3 0x157c438879d0c36)) (q (w 0x24741b981af0bda 0x378203ec8ab08e6 0x1b441e853d181a 0x11cc48e837300fa) (w 0x22c48b88ab031a 0x4400c891300d2 0x58a008c001000e 0x6600880010ac2))))))) (q (q (q (q (q (q (w 0xa0a034c0330689 0x11d203ec54f0a26 0x24fa048c55715ba 0x1e45c340b79c0a) (w 0x199205dc765057e 0x1b2064c7751c8e 0x89c03640e58442 0x27e04f806c81db)) (q (w 0x1b2049c09300d9 0xa6c05641038552 0x41e155806c815b 0x1b2084c29b0455) (w 0xa6c35341238426 0x4be14d86ec8257 0x1b20a3cce300d9 0x3314036415999b2))) (q (q (w 0x58e6c0806c82b7 0x24aa0b4cc8100d9 0xa6c5c841718536 0x5f614d887c82f3) (w 0x1b6a0c6c29b12c1 0xa6c23241978536 0x6c651e806c833b 0x1b20ddc29b0615)) (q (w 0xa6c11d41c5947e 0x7be203806c83ab 0x1aba107c29b10b9 0xa6c08842138536) (w 0x11e14d80468223 0x2a208fc11f00d9 0x9a403640a98536 0x88614d869a843b)))) (q (q (q (w 0x1b2113c7af00d9 0x2c94036422b84ba 0x8ee14d825a846b 0x1b20edc1db00d9) (w 0x33ec0364249872a 0x96e38d806c84a3 0x1b212ec95500d9 0x3dc0364205840a)) (q (w 0x296052806c81ef 0x1b201ac03500d9 0x3bc03641138226 0x97e21d806c81df) (w 0x4e20cdc19b00d9 0x1e7c03641398536 0x26604c806c84c3 0x1b2131c26300d9))) (q (q (w 0x3094036426997da 0x6fe0df806c84d7 0x1b2022c04500d9 0x3c287406d8722) (w 0x9fe03c82c684f3 0x1ee2141c04108dd 0x11cc02042858046 0x2e3c08540498092)) (q (w 0x135c085c42909a2 0x7762a081dc8517 0xa5e0e984bf0ab1 0x18c200ec22f0039) (w 0xfdc28e422f8472 0x74214dc46d075e 0x300406441d183da 0xa1c30a40c98eea))))) (q (q (q (q (w 0x1a3c38885b913ce 0x39fc3f741ed9bc2 0x7b60f6836b129e 0x206a130c13f04c1) (w 0xa1e410882b03da 0xa763e181c70fd5 0x14d438285c50121 0xf601e87d08123)) (q (w 0xa32153c4730755 0x26c413c42a983a6 0x1eec0e387e28557 0xab60038e14838f) (w 0x226c3d384550231 0x191413c411986ba 0xafe261855a8563 0xb062b788811739))) (q (q (w 0x69439b80dd0255 0xb0e175873681bb 0x47409d8653190d 0x9543e2817b1da2) (w 0x256c4d5895f057a 0x266c24d82ad06ba 0xb2e2d685eb12c6 0x25e4017840d1579)) (q (w 0x5740e781d30956 0x2a744af849f0316 0x2400580a103ca 0x157c156849b0596) (w 0xbe02e89630bd6 0xa444268e090ffd 0xbe2f3802e8143 0x23320b5c16b0ead)))) (q (q (q (w 0x3220c5c1a714ce 0x2284017855f1882 0x17ac44c83f106ba 0x226c00f8893110e) (w 0x22420e7c5ad06ba 0x179c1ae81cf010e 0xa6c244871c839f 0x16c012855b0c86)) (q (w 0x24fa14dc1cf005e 0x190c14c42cb87e2 0x17ac2d6829b1d1a 0x73c01780250236) (w 0x5dc2a7411b80b6 0x3e4306867f1646 0x1bec4f3896d168e 0x5de38487110d76))) (q (q (w 0x209437e82d9168d 0xccc00d81ff0dc6 0xdb41b781771346 0x1f84643807f00f6) (w 0x244c48189811ba2 0x9542658853123e 0x3a342ad8643057a 0x17ac017835d1bd2)) (q (w 0x349408d84310b5a 0x1274378871c8037 0xbc0e7802500b6 0x6c2f5855f00f7) (w 0x209415c81fe8237 0x5de40c8a8b053e 0xfe40eb820b05a5 0x17243328669096e)))))) (q (q (q (q (q (w 0x24ec41d88b50abe 0x94458864901b2 0x15f45394299805e 0xa6e15e8ed30af2) (w 0xa7e2fb8d690ef5 0x27fc0ca80d109cd 0x1fc40088250d76 0x25ac4be816d00ff)) (q (w 0xa7c2bc858903fe 0x140c04e837b06f2 0xaf414c88bb0b76 0x22d445888ab1152) (w 0x16b441c88ad1166 0x1eec22a81d681a3 0x37420b6c02f122a 0x115421f87b100e2))) (q (q (w 0xbc2d681d70882 0x1b542d6816d04aa 0x7dc25b83f90416 0x19943ba866905d6) (w 0x157c01780250b92 0x17ac00d811b01a2 0x5b62d682bd039e 0x114c22889ff0e49)) (q (w 0xfc09987090d86 0x241460883731886 0x24544a387710f46 0x13fc23d8f0a8533) (w 0x114c35e871f149a 0x1fac07c8b5b0322 0x15e410b868d16b2 0x3b4c0bb85bd042a)))) (q (q (q (w 0x24cc433803f0536 0x4220bbc2bd04aa 0xca4191855d045a 0x25b44d182d7019e) (w 0x1bf4348870906ae 0x5dc37186e912fa 0x2434643836d06de 0x941ae8e9b1266)) (q (w 0x16b412a82bd005e 0x15ac36188fe819f 0xbcc06783f106e6 0x16b415e802f004a) (w 0x247c16540cf9276 0xa6412a8115019e 0xaf40b687fb1276 0xbc01285ad085e))) (q (q (w 0x17ac00d811b01a2 0xfe410540cf839e 0x943328669096e 0x25341b98276822b) (w 0x1f343de8749022a 0x250448386831c9e 0x34406789170172 0x73c01285ad0236)) (q (w 0x6c2f5855f005e 0x4544c581d68173 0x17243ba82eb03ee 0x20a41f882bd1062) (w 0x205c411882b1042 0x942af801b0172 0x16b42f5802f039e 0xbac24684a08037))))) (q (q (q (q (w 0x7e40fb84628173 0x1724012805b0172 0x33e179884c8173 0x6c068c2bf005d) (w 0x5b6261802e8237 0x18742af84c30ca1 0x75e05c81778b92 0x17ac2af811b00f5)) (q (w 0x75c0b687fa80f7 0x73c2f5801b0236 0x1c1a00dc07b005e 0x50c13c407b8172) (w 0x29c0ee801b0173 0x802053c01b005e 0x179c053801b001e 0x36c4c480308037))) (q (q (w 0xaf406e8071012a 0x16b43218de91226 0xbc62080250036 0xfc406488a0812b) (w 0x224c448889b1132 0xbc2d6835d110e 0x29e2f5855f012a 0x454265813b03d1)) (q (w 0x6340bd8ed116ee 0x6c2d6835d00f6 0x27203dc02f004a 0x69445482f90a06) (w 0x22ec41d809b00b6 0x9400d85ad1156 0x157c053807b005e 0x57a04ec0950bd6)))) (q (q (q (w 0x279c37d878f0a96 0xb5c5d08a6b06a6 0x1cdc08e813b05f2 0x16c00d809b034a) (w 0x157c03d809d019e 0x29c01285eb012a 0x9416185ad005e 0xbc2d68095014e)) (q (w 0x256068807b8bce 0x26e017803700f5 0xf6420a85170005 0x219444e89931006) (w 0x95414b82bd047e 0x335445885bb06e6 0x3644798aa10c92 0x17ac04d81d70986))) (q (q (w 0x193c2d6835d012a 0x179c03d801b005e 0x288453380148007 0x69c54e818b19e2) (w 0x1dac26b8e82802b 0xbc00d8015052e 0x6440a40038006 0x349200ac00306ba)) (q (w 0x5600a80030022 0xd7440a80690001 0x3974608401b8006 0xab41438831005f) (w 0x206c4158821057a 0x5400d8011102e 0x4203dc0031a1e 0x25600a801b0006)))))))) (q (q (q (q (q (q (q (w 0x1e74020409b9c2a 0x48c1878201037e 0x157c073409d8b92 0x1b241008373035e) (w 0x1d9c1b98d7709fa 0x20a404d809d1062 0x205c40d882b1042 0x6c001807b012a)) (q (w 0xa1c417401b802a 0x112c1f88e311062 0x206c41588211052 0x6c04a88171046) (w 0x56001807b002a 0x228408c80230269 0x6e00a800306ba 0x37c0d2807118f5))) (q (q (w 0x2ac4481845f07da 0x1be4168820480f7 0x190c03d8e8c812b 0x69404986cb134e) (w 0x270c04a845f01be 0x1b40018d0f1562 0x1ee4a88c41002a 0x1b435c809508bd)) (q (w 0xd7444880a50006 0x1b600a807b12a2 0xa8c6a98a570309 0xa408e897d027e) (w 0xb40d2834f042a 0x4bc4d388b10d72 0x190c00180470256 0x14c0bd407b857a)))) (q (q (q (w 0x105c29184f90912 0x29ac43a89fc812b 0x1ec036409b857a 0x1b64a880151882) (w 0x1c467e8aab01b5 0x2b4c0368de880f7 0x1242af828080db 0xc1ae80330082)) (q (w 0x1b44b18d0f0036 0xd2c13981588037 0xb8c0a3809d959a 0x27c6878f3f02b6) (w 0x27e0db80390012 0x343c187855f037d 0x164c09186fe814b 0x2dcc0d840a7835e))) (q (q (w 0x3265588a3b08f2 0x944687811d0305 0x34843a589ff0192 0x229445d88a90a06) (w 0x2352067c1b70006 0x1d0c4f380c91a42 0xbe408e8a6b1742 0xc51d81b10226)) (q (w 0xdcc1948a8281a3 0x98c0ad811d05ae 0x34400482511e7e 0x29c02080a5019e) (w 0x6c04f8003036e 0xd1400dc01500da 0x34600d895e819f 0x190429584ef03dd))))) (q (q (q (q (w 0x17246bc83430682 0x157c23180e118e2 0x343c2e4830f008a 0x3b0413087b881bb) (w 0x16ec2258c03192a 0x23cc66a88b111ba 0x37406c80030c92 0x1b400d80cf01a2)) (q (w 0x35da06fcd0f002a 0x22c446e83730a06 0x19244798cd511d2 0x3640018d0f01be) (w 0x6c06780d101ba 0x228200dc01500da 0x223c4b18c4303da 0x222c3ae8033057a))) (q (q (w 0x33e001835d110e 0x164c19481e71cbd 0x17f45ce40d1835e 0xb1c0388ecf034a) (w 0x397c2258e31127a 0x33c01c82bd01a2 0xc00d801500da 0x21d427e89fc81a3)) (q (w 0x2fc09f855f16ce 0x6bc29e85930dfe 0x37600184bd08e6 0x239a06fc0490d8d) (w 0xc45288d51886 0x1d5c05b890281c3 0x38403c80db058e 0x26c2fe86cb0c6e)))) (q (q (q (w 0x34415e80dd01be 0x6c0368015019e 0x2de4af809b8006 0x22c2067c0030eed) (w 0x7b43248cd5005e 0x36405b82bd019e 0x6e00d806d0136 0x226c036809f11e9)) (q (w 0xbe00a835d0036 0x56c4ff80090191 0x1eac2a683290e96 0x3c64274409b8a06) (w 0x17f40d28807023a 0xdcc04d86cb0126 0x241c05283ed129a 0x23843e680a70082))) (q (q (w 0x226c00a88b51542 0xc017806d06ba 0xbe00d8d0f1282 0x2d9a049c01b12b5) (w 0xacc555802715e6 0x12e45588aaf017e 0x5401781af01ba 0x12f41ae801b1136)) (q (w 0x9e001809300da 0xc3658aab1885 0x26e017801b116a 0x2e8455887431799) (w 0x201c0d28129173a 0x140c04d85fd19fa 0x25341b987cd120e 0x226c00a809301be)))))) (q (q (q (q (q (w 0xc036802f06ba 0x18a017c01b116a 0xc01781af004e 0xd7400d889b00da) (w 0x54454840278126 0x6c0138aa0805f 0xc72013cd6f0037 0x370c5c287ff0bfa)) (q (w 0x2474687891510e2 0x245c02088fd014a 0x22ac4b88027014e 0x6c44880150006) (w 0x25c2013c06d06ba 0x6bc5ce40638036 0xb5c19387371572 0x33f40d2811d06a6))) (q (q (w 0x1bec05d87b30bfa 0xdcc608870912fa 0x22ac06f8047123a 0x224400a800311ae) (w 0xaf4489806d06ba 0x18c00d8917004e 0x6c489864901b2 0x5200dc08d002b)) (q (w 0x78458d40278986 0x6c2ad40638cb2 0x1b615f80148037 0x14da049c35d00d1) (w 0x29c045409b8a3e 0xc00d8093055a 0x298c52b8ba08127 0x22c403186590d22)))) (q (q (q (w 0x209c003835d112e 0x18541b58d8c80c7 0x200c49f8521129e 0x1dc2278519192a) (w 0x24dc03187b9058a 0x237400380a71a1e 0x24c44b88271162 0x5400d800306ba)) (q (w 0x1de0538aa080c7 0x18c44d882b000e 0x18e00d800306ba 0x22a049c61d1109) (w 0x402045c2ad004e 0x9c687855f0126 0x22c41388b1000e 0x1e00d801500c6))) (q (q (w 0x15944de83030139 0x6bc2628593155e 0x257c001835d0066 0x18e003801b002a) (w 0x23740b18e790f71 0x26c3248cd51162 0x29c2ed80d911e6 0x1dc0918d0f0006)) (q (w 0x540318d0f0302 0x18e003801b0006 0xe4c0ed82691475 0x574128407783a6) (w 0x3943e9408b9476 0x1ac6a083270642 0x39e4065409d92ca 0x27c04e8098813f))))) (q (q (q (q (w 0x4940d88ab11762 0x157c4cd808b0012 0x6dc0b180771a1e 0x257c4ad89ab0082) (w 0x5400189631cbe 0x26603180070036 0xde04c80370029 0x14dc04986290479)) (q (w 0x343c2af80450c3a 0x2f44e68042808b 0x8d402680550a86 0x156092824903b2) (w 0x1c03180770115 0x362045c015006e 0x22c4049c6490986 0x15607b8054813b))) (q (q (w 0x192446e809f1541 0x130c06c88f319aa 0x2742af897f00aa 0x1c03b8003008a) (w 0x18c04c80371a1e 0x237202ac0150036 0x33540b18649013e 0x86429880d911e6)) (q (w 0x11404e80550116 0x18c003800300ee 0x26400d80371a1e 0x190c0344007802a) (w 0x5201bc35d112e 0xafc24d4045810e 0x1ea4227821a80ab 0x22d440b88a51162)))) (q (q (q (w 0x2012031c0070006 0x135c06c836b0c92 0x19642908473129e 0x12cc4f8408b855a) (w 0xdcc608862f0e12 0x22c49f40998c92 0x1ee422780990402 0x364550864911ba)) (q (w 0x2aac65380630986 0x1c00d82ad0cb2 0xab2031c0150006 0x2c6a04cc015013a) (w 0x3b043248371048e 0x27e15684c301b2 0x212415781670d79 0x21cc25688071542))) (q (q (w 0x6c00380150006 0x70a00dc09900c6 0x6c261809f03c2 0x18c00a8007055a) (w 0x130c100401b8132 0x54156801b00c7 0x3fc04189de8037 0xaf4150837111ba)) (q (w 0x2a840808ec10c92 0x2bc261865901b2 0x1c00a85470006 0x27e00d82ad0132) (w 0x1ee433b836b0f01 0x192409985c90a6a 0xab406c88e90202 0x9e01382ac814b))))))) (q (q (q (q (q (q (w 0x27c01380a50385 0x1c00a806d0132 0xab403182ad0036 0x1594363401b802a) (w 0x117c01686b8804f 0x18e00180470052 0xd4c77d836b19e5 0x1c2437d8421098a)) (q (w 0xb5c17184830746 0x4445578329023a 0x74c1968ec3033e 0x257c4d58003002a) (w 0xaf400d80450936 0x1f02036c00712b6 0x27ba04cc63d0176 0x2fd403c83531596))) (q (q (w 0x25f437d80990f72 0x1b43298de10e12 0x6dc01382bd0dca 0x257c72f895b1356) (w 0x1c00180150936 0x3b22013c0450036 0x6c00381d9033a 0x9fa022c015008a)) (q (w 0x229445887a9089e 0x18c2ad406d8006 0xefc1f5805e80c7 0x10e421b8cd70162) (w 0x94c5248a690d46 0x27bc384870f049a 0x113c03c8de1140a 0xdcc048893e80bf)))) (q (q (q (w 0x130c06c805f06d6 0x5840e985db1206 0x1c555806d0c9e 0x24c46e80450f72) (w 0xc00a801b004e 0x37941198d068037 0x10e466b83d50042 0x1c243878a4914d2)) (q (w 0x6c52b8de113de 0x1e4555864f06ba 0x24c46e80450f72 0x1c0018015004e) (w 0x5401380931272 0xdac4a78874800f 0x134c2c88360802b 0x174003401b899a))) (q (q (w 0x9e15880068043 0x133a022c0b9000d 0x1c01080450cb2 0xeb426b84d0808b) (w 0x11602280070042 0x68c6bd804f063d 0x28202fc343033e 0x7040b086dd0396)) (q (w 0x69c5d7805f073a 0x56c09789b280bf 0x29d409d83430346 0x17c466829119e2) (w 0x17e1ae801f034e 0x68c027819d02b9 0x7c00d8163033e 0x11402f865906ba))))) (q (q (q (q (w 0x13e00381a70042 0x17e2036c3931d89 0xa740e383730b76 0x3c2af86b50556) (w 0xd0419485590882 0x1dc555806d067a 0x69c26b8eb7004e 0x7c010804500be)) (q (w 0x246027835d000e 0xa741b98a811391 0x68c08e811105ae 0x2aac30389f3033e) (w 0x3c013809100ee 0xca42ed84d7007a 0x13c036833d0682 0x840d3804500be))) (q (q (w 0x3a0c1ae8007003e 0x11402f804f09ae 0x3afc003c0070042 0x400c8068803f) (w 0x6001835d0022 0x24da008c2ad09ae 0x130c15640198bca 0x9e2ad80218002)) (q (w 0x22c3dc8cb919a9 0x22c401382ad0cb2 0x1f841bb86bb0e12 0xc000864911ba) (w 0x8406c8011003e 0x1e1412a8018807b 0x1e2c01e8ec1002a 0x22c40138007055a)))) (q (q (q (w 0x7c00086490fc2 0x46008802101b2 0x443fd801d03bd 0x1c0008021004e) (w 0x132c3e34001855a 0x562f280068023 0x1c2415a82b70399 0x1c0437d8c5713ce)) (q (w 0xb5c29e8351023a 0x157c41483cf04aa 0x206c411880f002a 0x20c41b9801f0022) (w 0x209c4108643054e 0x205c15680070006 0xad44fe40198002 0x38c19980d306e6))) (q (q (w 0x9d42f2882904aa 0xdcc00c881f16da 0x208432182a71062 0x209c0018823102e) (w 0x41ae801f0022 0xab42618007055a 0x50a000c0010402 0x69c13c81ad051a)) (q (w 0x600382ad0002 0x18a008c0571099 0x4e409781a5027e 0x4001801f1882) (w 0x760b988328033 0x30144f3887b127d 0x474236801d1742 0x4bc55c81a509de)))))) (q (q (q (q (q (w 0x200c489812b0d72 0x18c02388b114ae 0x1c001855b0c86 0x310424d801f0032) (w 0xac424d82bf0002 0x4fc29e895e8033 0x3a200ec0010032 0x164c5588ab9023a)) (q (w 0x257c32981af0a7a 0x64001801d1356 0x28c3f0401d92c6 0x343dc8b45089a) (w 0x1cba006c0570c7a 0x1f04767890b089a 0x3afc6a6899b001a 0x397c00385e50c56))) (q (q (w 0x644af80411356 0x1dfc481400d8006 0x242a010c63d127e 0x843e0895318ea) (w 0x26ac0018e5f001a 0x400e801f0046 0x177439b400d92c6 0xb046f640279562)) (q (w 0x9540358a05004e 0x3afc681899b12ca 0x10472f80070bca 0x34329800312be) (w 0x400e89ab12e2 0x2e82013c9630032 0x254c48581750f6e 0x3432980270042)))) (q (q (q (w 0x258c00e89ab12e2 0x175c5668d58801b 0x3cc2108593094e 0x19c0d7879d0d52) (w 0x17942af80030bb6 0x7600080070032 0xe3c56182070b2d 0x1c4b285d70cf2)) (q (w 0x32c78e801e8043 0x130432980210332 0xa0c0e985550842 0x6dc372801d0082) (w 0x266c72f89ab12be 0x258c00685e50abe 0x6400080070006 0x21ec0b58bbe801b))) (q (q (w 0xfb42818cec803b 0x22a445988bb0f52 0x1ecc79289148043 0x7aa013c8d7123a) (w 0x203448688411d46 0x3602e800c807b 0x1c1538023198d 0x221c00680190002)) (q (w 0x223c44880031116 0xd1400f835d006e 0x7ac6e48ebe808b 0x223c00a889907da) (w 0x224402287f3006e 0xc4458887000e 0x18200ac08706ba 0xd0426d4037835e))))) (q (q (q (q (w 0x1164bf852b0c82 0x13e4408e091011 0x11466a8f0f0f71 0x127409f8a75009e) (w 0xbda022c8dd006e 0x163c1a086030bb2 0x149c20b858b0d4a 0x11a44bf85370eea)) (q (w 0x145400e404f8f2e 0x28143dc804f19aa 0x9540228ec114ae 0x22c448f88dd1226) (w 0xdc06c88f30c92 0xc1ae8ebf1a06 0x1c00c80150bca 0x76006800100be))) (q (q (w 0x179415380230041 0x34000801d00be 0x22944558019000e 0x1992022cd630006) (w 0x1894442404f98e2 0xa9c2e4806b1a06 0x642f282e70006 0x15e00a8007001a)) (q (w 0x13a022c045003d 0x1c00182a71a06 0x30d2027c00d0032 0x17c46a87ad0576) (w 0x7c09c804f0e2a 0x3400085e5003a 0x1860228003000e 0x47416b81110349)))) (q (q (q (w 0xfb413a82db1342 0xdcc50287bb0f62 0x241463a87ba80c7 0x184031c06304aa) (w 0x11402f85e50e2a 0x740018139009e 0x7c00a80010046 0x8c0138007001a)) (q (w 0x3402f80070bca 0x7c09c804f008a 0x9e00e80010006 0x69423c811d1645) (w 0x841608cfd1562 0x29ac02f88a51152 0x9c00e80570dbe 0x640db80030bca))) (q (q (w 0x3400f80150002 0x9d46414021800e 0x1fe447388d511be 0x9140ea8324808b) (w 0x694026858b0182 0x33f42348a3b0e6e 0x11401e80630582 0x12f40db84cb0042)) (q (w 0x7c36f82e700be 0x9c00e80570006 0x5400680010bca 0x22c2010c0070032) (w 0x3b0432488dd02de 0x36447488f319aa 0x1c2f280030042 0x7c00e802700ae))))))))) (q (q (q (q (q (q (q (q (w 0x86006809d003b 0x8404987ed11e5 0x340c04d803710ea 0x1794042801b034e) (w 0x5400f801d0552 0xc003800d0002 0x5bc401401b8032 0x24c46e8903126e)) (q (w 0x179400181990042 0x15c00c801f002a 0x400e82a90036 0xd34000c007001a) (w 0x1e16f80008007 0x2006c3830001 0x99400040158702 0x6e13680008033))) (q (q (w 0x200ec5b50001 0x554000401f82ae 0x9e0a480008043 0x201bc1530001) (w 0xd7c000403d829e 0x1361ad8000808b 0x2027c1450001 0x52c0004057827a)) (q (w 0x1861b1800080bf 0x2031c3670001 0xe24000406786ca 0x1ae1b4800080d3) (w 0x2036c00305b9 0x30c000407785d2 0x22e1768000810b 0x2048c3590001)))) (q (q (q (w 0xe140004093870e 0x26e30780008133 0x204ec6170001 0x1804000409f97be) (w 0x28e57280008143 0x2052cc150001 0x49c00040a79836 0x2c63138000815f)) (q (w 0x2001c00304b1 0x319c00040b799fe 0x2f63c680008177 0x205fc5330001) (w 0x1ed400040c19a96 0x3263f380008187 0x2065c7e90001 0x5a400040cf9b5e))) (q (q (w 0x34e0b8800081a3 0x206cc76f0001 0x65c00040dd82fa 0x3860dd800081bf) (w 0x2071c1c50001 0x18b400040e78baa 0x3ce32a800081d3 0x207bc1ab0001)) (q (w 0x83c00040ff88ce 0x44e10980008203 0x208ac9f90001 0x12c0004119823e) (w 0x25e04b80008097 0x2086c10d0001 0x1ac4000411b830e 0x48e10e8000823f))))) (q (q (q (q (w 0x2092c9e30001 0xb9400041278442 0x4ae25180008253 0x200bc0170001) (w 0x1e94000412f844e 0x4d611580008267 0x209cc6090001 0x187c000413b8da6)) (q (w 0x4fe5058000827b 0x20a1c23b0001 0xa4c000414584e2 0x5265d58000828f) (w 0x20a5ca310001 0xf9c000406f80de 0x54612d8000829f 0x20a9cb4d0001))) (q (q (w 0x974000405180a2 0x55e611800082ab 0x201ac0350001 0x834000415984ce) (w 0x57676d800082b7 0x20afc3010001 0x1d1c00040ef81de 0x5060a0800082c3)) (q (w 0x20b1ca390001 0x66c00040898112 0x5a63af800082cf 0x20b5c7690001) (w 0x354000416d8366 0x6063800081ab 0x1a4044852b0241 0x31e0d786048113)))) (q (q (q (w 0x31041a2847312c5 0x7244c680f08243 0x334c3258ccf08ee 0x31c29e80270cba) (w 0x157c06a80330f3a 0x4842d68c411a1e 0x3c1a240c7868a 0x5aa063c0c701e3)) (q (w 0xf3c4af41218126 0x31c2af849b00ee 0x7c42b1416f9a1e 0x9ac042815f02aa) (w 0x5ce063816f02e3 0x843218f3f0e39 0x31c0b9806b025e 0xdac6cf893e82eb))) (q (q (w 0x1ee20bec06302d2 0x3b412f8329021e 0x5f400f815d0232 0x269c74688271006) (w 0x343c0ba80bf0c86 0x16b413580970246 0x2fe063816f02e6 0x2b4a087c0ed04bd)) (q (w 0x4fc02140bf817e 0x10e101828f01da 0x3244bf812f072e 0x2fc03b80af093a) (w 0x5bc1358173012e 0x2e40638d0f0abe 0x443ac40bf9d7e 0x1d5c29f80a68023)))))) (q (q (q (q (q (w 0x3a4c6a983ed18ee 0xdac66781c90632 0x3542658041129e 0x1994045847918e2) (w 0x343c2af8c410eea 0x2fc4b182430b5a 0x4b413d80028083 0x33bc58f85a50102)) (q (w 0x29244ff879b0262 0x35dc3ab874b0d8a 0x16ec1f685030a9a 0x72423b83190896) (w 0x90c6878cd1199e 0x3c405f80410b5a 0x13640c4400399a6 0xe75f80028083))) (q (q (w 0x3dc0a0815117d1 0x3cfc10c801102aa 0x1bc061842f0c7e 0x157c24d801700ee) (w 0x4600180bf1a1e 0x40c2b1833d0649 0x552040c26b010a 0x342045c08502be)) (q (w 0x117a009c0130126 0x4745cd87b9021e 0x375422583ed02d2 0x269c74688271206) (w 0x22c0918d0f0c86 0x156c135830f0026 0x27fc30584e48027 0x34841cd874b086a)))) (q (q (q (w 0x24fc1f685031aee 0x190c4d38e8d1206 0x16b405f81230026 0x3afc00180111a1e) (w 0x3cda009c2b115a6 0x4741b58a6b1e0a 0x22c08a80c90282 0x1bc04d821908f2)) (q (w 0x2fc687855f0eea 0x48c00b842f00ee 0xc00880131d7e 0x45409d86948117) (w 0x11e4042820302ce 0x372c0b682191e7e 0x2c43ba806f0136 0x23f4687855f122a))) (q (q (w 0x1dc13580bf0116 0x3afc0918017085e 0x22e00180110026 0x1bc79f80f301dd) (w 0x1dc045800f016a 0xc008826b0026 0xd44af4003817e 0x2ea009c0030023)) (q (w 0xd41a240898112 0x2642b1408b8006 0x58a00ac097002a 0x38c0ae40818102) (w 0x20609a808102a6 0x343c2af855b00dd 0x22c04080350133 0x18ca001c0030026))))) (q (q (q (q (w 0x2fa423140138122 0x182048c0910117 0x21c00140618116 0x1c00980768117) (w 0x158c07283268027 0x343c0458013019e 0x18fc0484013810a 0x22c24d8077024a)) (q (w 0x4e0098d0f0abe 0x22c009849b0229 0x2160b8808a8027 0x4c04282bf0229) (w 0x4e75f808b0006 0x1140458107064d 0x7cc19340458026 0x5044c781511e7e))) (q (q (w 0x4c2af849b00ee 0x246687808b008a 0x126c03b863f00c1 0x343c2af808b0122) (w 0x1860428045808a 0x86010801f0e39 0x21602282bf0005 0x1ba021c0430191)) (q (w 0xe5c021812f0986 0x2c43ba8141131e 0x343c2af80850192 0x22c02280030026) (w 0xafc03b401380c2 0x4c0458003008a 0x262008c0110007 0xc01a80110102)))) (q (q (q (w 0x140c4b540038116 0x1d840fd81fe8023 0x101400d89308027 0x10e3fa82a4806b) (w 0xd403182951935 0x7e04f801f0036 0xd62b080a308d9 0x2942e982c91261)) (q (w 0x37c54b81610032 0x114004845e808b 0x310400180df006a 0x11b41fd80e6806b) (w 0x37c00f8a9702c2 0x79c489401f8006 0x198419489a70c86 0x106c0ad88630b2a))) (q (q (w 0xd406f801f08be 0x126c6f480031882 0xc363855b011a 0xd63638002803f) (w 0x2b2006c00d0cbd 0x2cc39c404580a6 0x375404985d9011e 0x112030c341067a)) (q (w 0x1406284f90c6a 0x1204044846903c6 0x37c26585931402 0x18419281d50ab6) (w 0x190c15982bb0f72 0x160018c41003e 0x1c64010814b02c1 0x18400285931402))))))) (q (q (q (q (q (q (w 0x190c15982bb0f72 0x310400f855b01be 0x25f461d40058006 0x375408e870902d2) (w 0xd0419e85510746 0x5940c940218652 0x1ba440186910a96 0x280415189ef0112)) (q (w 0x841928593042a 0x244c00280db0eae 0x20c2ad864301be 0xafc4d380031882) (w 0xadc0da8720800b 0xe82022c845056a 0x112030c3a30d02 0xa92031c7090e96))) (q (q (w 0x1b641d3821f04ae 0x87c021408181f6 0x10e15b8c550d9e 0x25cc021832f18a1) (w 0xadc04088450eae 0x64c42c80cd01f6 0x25f404180630d76 0x1c24030404380c6)) (q (w 0x36c3ab8845029a 0x244c26587e10086 0x190c429891f127e 0xc4c041855b1d1a) (w 0x1415f89a70bca 0x1600f8c410006 0xfb46ed8a490021 0x3494002849a8023)))) (q (q (q (w 0x10200fc5eb000b 0xec0f18069009e 0x15a450c89268077 0x1a2400940418ace) (w 0x8b417e80fb01f2 0x42437089ef13b6 0x132c19287e1042a 0x214c48f864f0042)) (q (w 0x9406f871d007e 0x24e415e80db0efa 0x130c28989128027 0x1d5c009893f0043) (w 0x1c7402d890301b6 0x24e415e802501be 0x116c07a803a8027 0x130c26583b500ca))) (q (q (w 0x37c012846d001a 0x1426380031882 0x1c444f38020801b 0x8240844021927e) (w 0x268c19483250e7a 0x1ee400689390042 0x7c009807100ea 0x37c38e805b1206)) (q (w 0x310401286430006 0x142f3855b000a 0x161588d250936 0x58432e8093184d) (w 0x33f40d280c10236 0x3104363855b01be 0x7d2006c0050006 0x47c044801b1382))))) (q (q (q (q (w 0x132c0d2819f03d2 0xc36380050152 0x7a44e081a28027 0xf401b80571476) (w 0x2a42ad84cb0026 0x14001800d1882 0x69403d8030801b 0x37a4489844b01be)) (q (w 0x140018643134e 0x16fc08d40139882 0x269c2ad8de91226 0xdc02b8a6b0c86) (w 0xc0068c410026 0x37c51d400d800a 0x310401280031da2 0x2792009c005001a))) (q (q (w 0x17c51d401b8c8a 0x31040128013007a 0x126c1588005001a 0x180a009c5e5001b) (w 0x8dc33883df07c6 0xc4c0d28d49012a 0x38402880010ab6 0x60028003024e)) (q (w 0x67c0f481170c69 0x224000856f034a 0x140098c41001a 0x36c3cc866c8003) (w 0x33b415d8a050b3a 0x26bc7198953128a 0x7a42658e6d0c76 0x4341b584fd02fe)))) (q (q (q (w 0xbc038805300a2 0xc4c0d2817b033e 0x3640d2401f824e 0x7e093801f0816) (w 0x3ac00a8445012d 0x109200ac41b02c2 0xd2c56683e3046e 0x54255897909be)) (q (w 0x18d408b81e91df6 0x6940cf8481000e 0x15bc53d840b0202 0x49c000801f0012) (w 0x310400680050006 0xa42ad40018026 0x117a004c1a50056 0x3104000800301be))) (q (q (w 0x2c00440158ab6 0x60028001002a 0x600085e70019 0x5842ec8739011d) (w 0x19dc66084a48013 0x46c4e085e10ef2 0xb41938007009a 0xf40bd80370052)) (q (w 0x7a2003c05f0626 0x5842658009059a 0x46c02b800d000e 0x1344e081a30796) (w 0xdc014802d064e 0x17c189803d02f6 0xb5449f4007800a 0x269c74689031006)))))) (q (q (q (q (q (w 0xca40038a6b0c86 0xdc02b811d0236 0x4c62080050002 0x274c51d40078ab6) (w 0x17c01b803d1882 0x2600380050002 0x84400d400b8622 0x17c00380090016)) (q (w 0xac40028001007a 0x6f43e5400180aa 0x1602f803d01d2 0x1e00080490689) (w 0xc0a7816101b9 0x1e00380098002 0xdfc120400b92c6 0x40d684d1028a))) (q (q (w 0x4e0f38820801b 0x1544125811d0229 0x5c00980830bea 0x4e00182bd0002) (w 0x4c00ac3290141 0x4e359895b0002 0x40c9811d0271 0x400b80030106)) (q (w 0x1c2435d8e150037 0x5400680031346 0x42f2801301aa 0x1c4af80070016) (w 0x1f54195888a800f 0x334c0a688448017 0x1c2415e8ccf08ee 0x90c4d1871113ce)))) (q (q (q (w 0x25f453481d10082 0x1c4d187090e1e 0x406a86b30006 0x225c3ae82c68027) (w 0xaf4041831719a6 0x2c001800101aa 0x1f1c19588148017 0x2e35980130016)) (q (w 0x22443e780451141 0x247c03140139126 0x192c23b8cd31d26 0x1c243a58e650026) (w 0x216436086bb0dce 0x2a009c08314b6 0x2e04383450bca 0x27200fc0010141))) (q (q (w 0x92c1528021842a 0xca41cf836b0192 0x1aec3738709003e 0x5c041801b0d82) (w 0x20aa012c0030002 0x400b81e70bca 0x9400a88210006 0x9600580010d66)) (q (w 0x1ef4014c65912bd 0x268c5378b7901aa 0x1aec384801f0652 0x250c00080030036) (w 0x2c01285e5000e 0x6b401484d0800f 0x1e0128007001e 0x35415e81ed04dd))))) (q (q (q (q (w 0xc0418001054e 0x2e3598963199e 0x4e19580fd0025 0x441de87550971) (w 0xcc18c850307da 0x11dc6698e930026 0x333c00080030392 0xd1435980070016)) (q (w 0xc15382868017 0x8a454740118002 0x4001876701aa 0x21c00582428027) (w 0x962af80ae8017 0x85406540298002 0xaf44d182a30652 0xe7a015c0010006))) (q (q (w 0x52c0a1836b002a 0x340c04d83cf047a 0xc21980d5027a 0x257a016c00100ee) (w 0x1c24015802d004a 0x20c36086bb0dce 0x5c00180070036 0x9635980010016)) (q (w 0x9435980111c29 0x30a008c0250402 0x96681801f0cba 0x1d4c00f402f8002) (w 0xac06a802f0abe 0x20c0088077000e 0x1b9c00080170006 0x6c35d87090d82)))) (q (q (q (w 0x4e2017c00b0d66 0xbbc03e8e95004e 0x1d2c008816d122e 0x1b9c35d87090056) (w 0x5c041801b0d82 0xc00586b30002 0xdac01381248063 0xca4583839f1d82)) (q (w 0xc4681801f00de 0x1c24000801102da 0x2c359801b0d76 0x540094027805e) (w 0x282009c001002e 0x27fc4b980631812 0x1b241ff84e50e8a 0x26c1e78479103e))) (q (q (w 0x5c03b80031a06 0x20840098823101e 0x8043e3800102da 0x1c3598011004e) (w 0x89431840118016 0xdd4095809d01ba 0xc09484c30842 0xaa009c00100ee)) (q (w 0x1b0435d86e70e12 0x5c001801b0106 0x4c36340158002 0x44003800b0006) (w 0x1c01280348023 0x444af80010016 0x401b8138800f 0x4601b853c8017)))))))) (q (q (q (q (q (w 0x19c0358071196d 0x10740558003034a 0xc06a82bd001e 0x1fca012c001000e) (w 0x34841f7875701ae 0x29ac6698e9308ee 0x3c001802500ae 0x1c008804901aa)) (q (w 0x258c1a28ccf0002 0x2dc0bf81a08023 0x2bd402c8053074a 0x6bc2ef81b90446) (w 0x4401a4025806e 0x9e142898c8023 0x186c4ff8bc7090d 0x9c1cf8a7d0e12))) (q (q (w 0xcac1f6850319da 0x3a4c23b83190c96 0x3c00080030392 0x31dc0398ee68057) (w 0x1e9c01187f306fa 0x223c1f6850319da 0xc01588991142 0x12f4012800f1a06)) (q (w 0x333c00085e5054e 0x44003834519a6 0x258c1a284c312c6 0x4400580068023) (w 0x25f41258ed28047 0x854112870902d6 0x35451d809d1346 0x12c0018997008e)))) (q (q (q (w 0x96000814f00ee 0xc0c2d78ccd0cf9 0xd2c0b58133061a 0x27419080df044a) (w 0x9403789710072 0x1c001814f0012 0x8c000801100ee 0x157c11c87d28013)) (q (w 0x4403b809d0642 0x26004802b8002 0x1ffc47e86871405 0x1c444f385ff1a42) (w 0xca45358b790e16 0x4e4190811d00ae 0x5b400b80770006 0x4401180090002))) (q (q (w 0x15c4f44009800e 0x2600380090382 0x1d4a011c5e50055 0xc842af80c30cba) (w 0x1794015c00100ee 0x2600880090046 0x27406482250241 0x2c51d806f0b66)) (q (w 0x4f403b804b004a 0x4400386c70002 0x130c6f640258006 0x85419486e100f2) (w 0x11c04e83210dca 0x5c03b800301aa 0x1e4530402f8002 0x1c24555897d0546))))) (q (q (q (q (w 0xca40d18b7903b2 0x5641908111042a 0x5c03b802f013a 0x1c01280010006) (w 0x3fa012c0090022 0x4a403780370bb6 0x1c00980231a06 0x24000801100ee)) (q (w 0x7e409f81a28013 0x12c005819d00de 0x2e00080770006 0x4940d0828902f1) (w 0x4e0008003022a 0x4c02b81a90009 0x940d3800f0016 0x1600380110012))) (q (q (w 0x52470840078bd6 0x328a004c4fd0a0a 0x27f41b5894f09b2 0xaf466983190012) (w 0x17243ce8177098e 0xc002842f002e 0x1c2af862301aa 0x10bc00b89630002)) (q (w 0x142f38001000a 0x142178017068a 0xa2c006400b8002 0x27b2005c00b0d66) (w 0x16841fb843f08fa 0xf3c00e846d079a 0x157c1a2805b0002 0x142178017000e)))) (w 0x1d5c289400d8002 0x8c2bd0462 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,46),(2,1687704),(3,1925272),(4,9335151479668179968091),(5,16979837080),(6,16711901336),(7,1761313),(8,20771479594041850818600710385057390606),(10,100612897505311),(11,12281856078),(12,15772000427),(13,157242443956255),(15,1507511),(16,12281856039),(19,1134994524117377040),(20,139104932937911),(21,16913350839),(22,792358098334778614908673982496),(27,14698143899),(30,10671579275),(45,14698537099),(46,2031649),(47,10671579283),(54,1378164161628233746),(59,12282388594),(63,8377637925548612413358645560205327),(67,1843382),(78,12282282098),(80,12349530226),(92,15033679905),(94,9298276030114432475250),(105,1099006961804787759),(106,131955824672880),(112,76473191860486407596326959),(120,1490977),(130,139103321661585),(133,1121520012877824033),(137,8633769856713981050927),(155,96722773211589328304013344),(156,12282183794),(159,100614911615090),(160,100616723734642),(163,100616924930162),(167,1139539910623338610),(171,113810125070481),(187,76473745650166571187519602),(202,1002817873374779577945752330262),(214,10604478497),(228,15704965226),(242,113810125045895),(255,14905419600110310195234),(279,101716906573991),(289,12215107614),(318,1630361895557537869),(333,91278068831512751589679146),(387,6825804271210400710688),(396,14631223386),(418,1753270),(467,15089589791725851959306),(475,309519165923789312967666040849),(476,5111761502069503500052271492104224),(571,16912924796),(587,8855270421928506237040),(687,1917155),(710,13282196222757367775272),(724,1941731),(740,139104933027954),(741,37783101309053561758670880),(818,1139547610090717298),(857,123155906756641),(861,3383583),(883,3481903),(891,3383607),(905,4169432579003828797472),(911,1837523629186318408),(973,3383659),(1018,264949393471234821048244518918),(1148,16644751542),(1199,2031830),(1201,2031798),(1205,226505905635360),(1214,3383599),(1218,100617461899378),(1227,12282380345),(1275,8855364983771751915550),(1279,3383643),(1292,1657386792527921199),(1294,3416445),(1295,136901480038553),(1309,100615112966278),(1332,3481969),(1336,2066251534878657216526),(1362,3416427),(1365,131951059410991),(1370,13577366650333239574576),(1414,13356005721448725102666),(1425,3579082731498653351962),(1463,711647911263723535),(1470,11806425144171730042905),(1567,819740902477504566),(1632,101715497132174),(1640,16107618416),(1641,15033876576),(1738,124806650757288),(1778,1621361843598065703),(1802,16644292638),(1804,7708172341677700124820318760296474),(1865,12215058456),(1896,113810125045899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x163418d81fd00d9 0x1bcc3b083d91bca 0x65455a8a19025a 0x1aec37b8a690322) (w 0x2df442987090e1e 0x407e864b0656 0x4e2dd8003057a 0x2c341bc84e30b95)) (q (w 0x93c2ba858903fe 0x6440ca829b1432 0x1aec4be879b14d2 0x762dd87090e1e) (w 0x140c008807f12d5 0xcbc1bd889103fe 0xe8c1d080870666 0x20d400182bd003a))) (q (q (w 0x143470c40119126 0x1d40c7837908ae 0x29c43fa87310e3e 0x15e42c483a704fa) (w 0x286412b85870aea 0x2874534829b156a 0x1c3c4be89ff0f36 0xaf41d187090e16)) (q (w 0x7607c80fb0b76 0x1dcc2d185751431 0xa6c371897d154a 0x74199832f0fea) (w 0x225c00880fb01f2 0x16ec00988351126 0x72423b8e930632 0x4002842f002e)))) (q (q (q (w 0x35400382430006 0x142178017068a 0x34327800b0002 0x5c4b180050bce) (w 0x2e0008005085e 0x3c359810b11f1 0x1421780170016 0x794070400b8002)) (q (w 0xc01b805b001b 0x474768800c801f 0xc6466980091646 0x34c23c800f02ee) (w 0x5c00185c90cca 0x42f3855f085e 0x16c0f281128013 0x1c0008003006e))) (q (q (w 0x172a006c0050016 0x334c1db8503004e 0x1c0e4800908ee 0x334415e800d0632) (w 0x2c2f3842f002e 0x130c0018001000a 0x10bc00b83450c96 0x172a007c001000a)) (q (w 0xee42818157187e 0x724004847719a6 0xaf40068319000e 0x179c217801719a2) (w 0xc00080050016 0x10bc00b8087001e 0x5c4b18001000a 0x3c40008005085e))))) (q (q (q (q (w 0x4002842f002e 0x1403b8a1e800b 0x132c00240078002 0x264b18007068a) (w 0x1400084970141 0x161418380a08017 0x209c41789f7057a 0x1c00580151042)) (q (w 0x2400b842f029e 0x4da005c0030002 0x36542d485b3028e 0xca419f833b017a) (w 0x6c35d8709003e 0x38540008007000a 0x24005800d800e 0x135c002400b8bca))) (q (q (w 0x464b1800b001f 0x1b0437380210545 0x400b8b6f0036 0x1c4a009c0031556) (w 0x3c4178585132e 0x209c41587a1089e 0x140828aab0026 0x5c00585e500ee)) (q (w 0x3400180010022 0x2e07880038022 0x2741908985045d 0x403b81410032) (w 0xc0d6800b000a 0x54016895e8007 0x1aec384842f0052 0x2400080170036)))) (q (q (w 0x24001802b0006 0xc0038e148007 0x2e04380b90012 0x2c003805d0005) (w 0xe00580071c2a 0x17c51d813f1981 0x1dc09c8321007a 0x1400080030012)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h32 h59 h75 h95 h96 h97 h108 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z901 82),Z1892,(R u119 Z2892 119)⟩,⟨⟨Z318,Z4031,Z318,Z318⟩,(R u18 Z1087 18),Z2091,Z3318⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,(R u18 Z1305 18),Z2331,Z3595⟩,⟨Z718,Z1532,(R Z2617 u55 55),Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,Z948,(R u98 Z1942 98),Z2990⟩,⟨⟨Z344,Z4049,Z344,Z344⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3382⟩,⟨⟨Z620,(R Z4142 u115 115),Z620,Z620⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2359,Z3644⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3994,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1008 82),Z2011,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u32 Z1197 32),(R u108 Z2254 108),Z3464⟩,⟨⟨Z650,Z4158,Z650,Z650⟩,Z1429,Z2379,Z3738⟩,⟨(R u32 Z791 32),Z1752,Z2762,Z3916⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,Z1052,Z2045,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,Z2276,Z3536⟩,⟨Z671,(R Z1494 u95 95),(R (R Z2538 u97 97) u115 115),Z3799⟩,⟨Z821,(R u98 Z1838 98),Z2804,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),(R Z1900 u97 97),Z2922⟩,⟨⟨Z329,Z4036,Z329,Z329⟩,(R u82 Z1107 82),Z2103,Z3325⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u82 Z1325 82),Z2337,Z3614⟩,⟨Z722,Z1536,Z2654,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z965 u115 115),(R u98 Z1949 98),Z2997⟩,⟨⟨Z349,Z4055,Z349,Z349⟩,Z1167,(R u108 (R u98 Z2158 98) 108),Z3432⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1394,Z2364,Z3680⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u119 Z2727 119),Z3902⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3998,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1021,Z2017,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u1 Z411 1),Z4093,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1212,(R u108 Z2258 108),Z3489⟩,⟨⟨Z654,Z4162,Z654,Z654⟩,(R Z1442 u96 96),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3756⟩,⟨Z795,Z1777,Z2778,Z3920⟩⟩,⟨⟨⟨Z288,Z4016,Z288,Z288⟩,Z1064,Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,Z1274,(R (R Z2300 u47 47) u61 61),Z3542⟩,⟨Z693,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨(R Z829 u96 96),Z1852,(R u127 (R u119 Z2841 119) 127),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R u34 Z1906 34),Z2958⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R u82 Z1115 82),(R Z2114 u97 97),Z3337⟩,⟨⟨(R Z591 u44 44),Z4134,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u82 Z1332 82),Z2343,Z3618⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1548 u96 96),Z2691,Z3874⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3980,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z972 18),Z1962,Z3010⟩,⟨⟨Z377,(R Z4059 u115 115),Z377,Z377⟩,(R Z1176 u95 95),(R u59 Z2186 59),Z3446⟩,⟨⟨Z633,Z4150,Z633,Z633⟩,(R u32 Z1407 32),Z2369,Z3696⟩,⟨Z782,(R u98 Z1736 98),Z2736,Z3908⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4004,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1032,Z2025,(R u59 Z3073 59)⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1230 u96 96),(R u108 Z2265 108),Z3496⟩,⟨⟨Z659,Z4166,Z659,Z659⟩,(R (R Z1469 u31 31) u61 61),(R u108 Z2472 108),Z3761⟩,⟨Z805,(R (R Z1795 u97 97) u115 115),Z2787,Z3924⟩⟩,⟨⟨⟨Z300,Z4022,Z300,Z300⟩,Z1072,Z2057,Z3223⟩,⟨⟨Z497,(R Z4118 u115 115),Z497,Z497⟩,Z1286,Z2320,Z3559⟩,⟨Z702,(R u32 Z1503 32),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,(R u119 (R Z2855 u115 115) 119),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3967,(R u1 Z99 1),(R u1 Z99 1)⟩,Z935,(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z340,Z4045,Z340,Z340⟩,Z1126,(R u34 Z2125 34),Z3352⟩,⟨⟨(R u108 Z611 108),Z4138,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u59 Z1351 59),Z2351,Z3633⟩,⟨Z752,(R u32 Z1617 32),Z2700,Z3879⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u82 Z998 82),(R (R Z1983 u47 47) u55 55),Z3017⟩,⟨⟨Z398,Z4063,Z398,Z398⟩,Z1189,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3458⟩,⟨⟨Z645,(R Z4154 u115 115),Z645,Z645⟩,Z1418,Z2375,Z3719⟩,⟨Z786,(R u98 Z1742 98),Z2753,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1044,Z2039,(R u108 Z3111 108)⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1254,(R u108 Z2269 108),Z3506⟩,⟨Z665,Z1478,Z2488,Z3765⟩,⟨Z812,(R u34 Z1811 34),Z2794,Z3930⟩⟩,⟨⟨⟨Z310,Z4027,Z310,Z310⟩,(R u18 Z1077 18),Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z513,Z4122,Z513,Z513⟩,(R u18 Z1296 18),(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨Z707,(R u32 Z1513 32),(R u59 Z2603 59),Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,(R (R Z2883 u55 55) u64 64),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3955 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z902 82),Z1893,(R Z2911 u128 128)⟩,⟨⟨Z320,Z4032,Z320,Z320⟩,(R u18 Z1089 18),Z2093,Z3319⟩,⟨⟨Z530,(R Z4127 u115 115),Z530,Z530⟩,(R u82 Z1316 82),Z2332,Z3596⟩,⟨Z719,Z1533,Z2647,Z3849⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,Z949,(R u98 Z1943 98),Z2992⟩,⟨⟨Z345,Z4051,Z345,Z345⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3395⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,(R (R Z1391 u75 75) u123 123),Z2361,Z3652⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3995,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),Z2013,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z403,Z4085,Z403,Z403⟩,(R u32 Z1200 32),(R u108 Z2255 108),Z3465⟩,⟨⟨Z651,Z4159,Z651,Z651⟩,Z1430,Z2380,Z3739⟩,⟨Z792,Z1764,Z2767,Z3917⟩⟩,⟨⟨⟨Z276,Z4013,Z276,Z276⟩,Z1057,Z2046,Z3177⟩,⟨⟨(R Z455 u75 75),Z4111,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1265,Z2285,Z3538⟩,⟨Z680,(R (R Z1495 u95 95) u125 125),Z2541,Z3801⟩,⟨(R Z826 u96 96),(R u108 (R u98 Z1839 98) 108),Z2805,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z909 82),(R Z1901 u97 97),(R u59 Z2926 59)⟩,⟨⟨Z330,Z4038,Z330,Z330⟩,(R u82 Z1108 82),Z2106,Z3327⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,(R u82 Z1328 82),Z2339,Z3615⟩,⟨Z723,Z1545,Z2664,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3977,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z966 u115 115),(R u98 Z1950 98),Z2998⟩,⟨⟨Z350,Z4056,Z350,Z350⟩,(R u119 Z1168 119),(R u98 Z2160 98),Z3434⟩,⟨⟨Z630,Z4147,Z630,Z630⟩,(R u32 Z1400 32),Z2365,Z3682⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R u119 Z2729 119),Z3904⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3999,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,Z2019,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u1 Z414 1),Z4095,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,(R u108 Z2259 108),Z3491⟩,⟨⟨Z656,Z4163,Z656,Z656⟩,(R Z1446 u96 96),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3758⟩,⟨(R u32 Z796 32),Z1781,Z2779,Z3921⟩⟩,⟨⟨⟨Z289,Z4017,Z289,Z289⟩,Z1065,Z2054,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,Z1277,(R (R Z2302 u47 47) u61 61),Z3543⟩,⟨Z694,Z1500,(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R u127 (R u119 Z2846 119) 127),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,(R u82 Z1119 82),(R Z2115 u97 97),Z3339⟩,⟨⟨(R u108 Z604 108),(R Z4135 u115 115),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1341,Z2344,Z3619⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1549 u96 96),Z2693,Z3875⟩⟩,⟨⟨⟨Z172,Z3982,Z172,Z172⟩,(R u18 Z974 18),Z1971,Z3013⟩,⟨⟨Z383,Z4060,Z383,Z383⟩,Z1182,(R u59 Z2190 59),Z3451⟩,⟨⟨Z634,Z4151,Z634,Z634⟩,(R u32 Z1411 32),Z2370,Z3703⟩,⟨(R u32 Z783 32),(R u98 Z1737 98),(R u119 Z2739 119),Z3909⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4005 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1037,Z2028,(R u59 Z3075 59)⟩,⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1232 u96 96),(R u108 Z2266 108),Z3498⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,(R (R Z1470 u31 31) u61 61),(R u108 Z2474 108),Z3762⟩,⟨Z807,(R (R Z1796 u97 97) u115 115),Z2788,Z3926⟩⟩,⟨⟨⟨Z307,Z4023,Z307,Z307⟩,Z1074,Z2058,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z498,Z4119,Z498,Z498⟩,Z1288,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨Z703,(R u32 Z1504 32),(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z2859,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3969,(R u1 Z100 1),(R u1 Z100 1)⟩,Z936,(R u98 Z1936 98),Z2965⟩,⟨⟨Z341,Z4046,Z341,Z341⟩,Z1129,(R u34 Z2134 34),Z3357⟩,⟨⟨(R Z612 u75 75),Z4139,(R Z612 u75 75),(R Z612 u75 75)⟩,(R Z1362 u31 31),Z2356,Z3635⟩,⟨(R (R Z771 u75 75) u95 95),(R u32 Z1620 32),Z2707,Z3881⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3986,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z999 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z399,Z4064,Z399,Z399⟩,(R u32 Z1190 32),(R u108 Z2250 108),Z3460⟩,⟨⟨Z646,(R Z4155 u115 115),Z646,Z646⟩,Z1423,Z2376,Z3724⟩,⟨(R u32 Z787 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2755,Z3913⟩⟩,⟨⟨⟨Z244,Z4009,Z244,Z244⟩,Z1046,Z2041,Z3112⟩,⟨⟨(R u65 Z441 65),Z4107,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1259,(R u108 Z2271 108),Z3517⟩,⟨Z666,Z1479,Z2499,Z3784⟩,⟨Z814,(R Z1824 u44 44),Z2795,Z3931⟩⟩,⟨⟨⟨Z314,(R Z4028 u115 115),Z314,Z314⟩,(R u18 Z1081 18),Z2071,(R Z3228 u125 125)⟩,⟨⟨Z517,Z4123,Z517,Z517⟩,(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z709,(R u32 Z1515 32),(R u59 Z2608 59),Z3831⟩,⟨(R u18 Z890 18),Z1886,(R (R Z2884 u55 55) u64 64),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3956,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z903 82),Z1898,Z2912⟩,⟨⟨Z323,Z4033,Z323,Z323⟩,(R u18 Z1094 18),Z2096,Z3321⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,(R u82 Z1319 82),Z2333,Z3602⟩,⟨Z720,Z1534,Z2652,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,Z951,(R u98 Z1944 98),Z2994⟩,⟨⟨Z346,Z4053,Z346,Z346⟩,(R (R Z1155 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3397⟩,⟨⟨Z622,Z4144,Z622,Z622⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2362,Z3661⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3996,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),Z2014,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z404,Z4088,Z404,Z404⟩,(R u32 Z1202 32),(R u108 Z2256 108),Z3467⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,Z1440,Z2381,Z3741⟩,⟨(R u32 Z793 32),Z1765,Z2768,Z3918⟩⟩,⟨⟨⟨Z277,Z4014,Z277,Z277⟩,Z1058,Z2051,Z3197⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,Z1268,(R (R Z2297 u47 47) u61 61),Z3539⟩,⟨Z681,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R Z827 u96 96),(R u108 (R u98 Z1840 98) 108),(R u127 (R u119 Z2834 119) 127),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R Z1903 u97 97),(R u59 Z2928 59)⟩,⟨⟨Z331,Z4039,Z331,Z331⟩,(R u82 Z1109 82),Z2109,Z3328⟩,⟨⟨(R Z587 u44 44),Z4132,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u82 Z1329 82),Z2341,Z3616⟩,⟨Z724,Z1546,Z2671,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1955,Z3003⟩,⟨⟨Z352,Z4057,Z352,Z352⟩,(R u119 Z1171 119),(R u98 Z2161 98),Z3439⟩,⟨⟨Z631,Z4148,Z631,Z631⟩,(R u32 Z1401 32),Z2367,Z3684⟩,⟨(R u32 Z780 32),(R u34 (R Z1729 u2 2) 34),(R u119 Z2730 119),Z3906⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1025,Z2020,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R u108 Z2261 108),Z3493⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,Z1447,(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨(R u32 Z797 32),Z1790,Z2781,Z3922⟩⟩,⟨⟨⟨Z293,Z4018,Z293,Z293⟩,Z1069,Z2055,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z475,Z4116,Z475,Z475⟩,Z1280,Z2307,Z3553⟩,⟨Z695,(R u32 Z1501 32),(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u127 (R u119 Z2847 119) 127),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3964,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z917,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,(R u82 Z1120 82),Z2117,Z3341⟩,⟨⟨(R u108 Z607 108),Z4136,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u59 Z1345 59),Z2345,Z3620⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1550 u96 96),(R Z2696 u115 115),Z3877⟩⟩,⟨⟨⟨Z173,Z3983,Z173,Z173⟩,(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),Z3015⟩,⟨⟨Z391,Z4061,Z391,Z391⟩,(R u32 Z1184 32),(R (R Z2192 u44 44) u47 47),Z3452⟩,⟨⟨Z639,Z4152,Z639,Z639⟩,(R u32 Z1412 32),Z2371,Z3706⟩,⟨Z784,(R u98 Z1739 98),(R u119 Z2742 119),Z3910⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4006 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1038,Z2031,(R u59 Z3080 59)⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1233 u96 96),(R u108 Z2267 108),Z3500⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),(R u108 Z2479 108),Z3763⟩,⟨Z808,(R u34 Z1802 34),Z2789,Z3928⟩⟩,⟨⟨⟨Z308,Z4024,Z308,Z308⟩,Z1075,Z2060,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4120,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),(R Z2324 u111 111),Z3561⟩,⟨Z705,Z1510,(R u59 Z2596 59),Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),Z1877,(R (R Z2880 u55 55) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,Z938,(R u98 Z1937 98),Z2966⟩,⟨⟨Z342,Z4047,Z342,Z342⟩,Z1132,(R u34 Z2137 34),Z3373⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1369,Z2357,Z3639⟩,⟨(R (R Z772 u75 75) u111 111),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2710,Z3895⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3991,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1000 82),(R u119 Z1987 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,(R u32 Z1191 32),(R u108 Z2252 108),Z3462⟩,⟨⟨Z647,(R Z4156 u115 115),Z647,Z647⟩,Z1424,Z2377,Z3733⟩,⟨(R u32 Z789 32),Z1746,Z2756,Z3914⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4010,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1048,Z2042,(R u108 Z3113 108)⟩,⟨⟨(R u65 Z449 65),(R Z4108 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1260,(R u108 Z2273 108),Z3521⟩,⟨Z669,Z1481,Z2512,Z3793⟩,⟨Z816,(R u108 (R u98 Z1827 98) 108),Z2799,Z3932⟩⟩,⟨⟨⟨Z315,Z4029,Z315,Z315⟩,(R u18 Z1082 18),Z2077,(R Z3229 u128 128)⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,(R u18 Z1299 18),Z2329,Z3591⟩,⟨Z711,(R u32 Z1516 32),(R u59 Z2609 59),Z3832⟩,⟨(R u18 Z891 18),Z1887,(R u119 Z2886 119),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),(R Z1899 u97 97),(R u59 Z2916 59)⟩,⟨⟨Z328,Z4034,Z328,Z328⟩,(R u82 Z1103 82),Z2102,Z3323⟩,⟨⟨Z536,Z4129,Z536,Z536⟩,(R u82 Z1323 82),Z2335,Z3613⟩,⟨Z721,Z1535,Z2653,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3975 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z960,(R u98 Z1948 98),Z2995⟩,⟨⟨Z348,Z4054,Z348,Z348⟩,(R u119 Z1159 119),(R u108 (R u98 Z2157 98) 108),Z3427⟩,⟨⟨Z625,Z4145,Z625,Z625⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2363,Z3670⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3997,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),Z2016,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z405,(R Z4091 u115 115),Z405,Z405⟩,Z1211,(R u108 Z2257 108),Z3488⟩,⟨⟨Z653,Z4161,Z653,Z653⟩,(R Z1441 u96 96),Z2435,Z3745⟩,⟨(R u32 Z794 32),Z1768,Z2776,Z3919⟩⟩,⟨⟨⟨Z287,Z4015,Z287,Z287⟩,Z1063,Z2052,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z463,Z4113,Z463,Z463⟩,Z1273,(R (R Z2299 u47 47) u61 61),Z3540⟩,⟨Z690,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R Z828 u96 96),(R u98 Z1841 98),(R u127 (R u119 Z2840 119) 127),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),Z1905,Z2948⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,(R u82 Z1113 82),(R Z2112 u97 97),Z3335⟩,⟨⟨(R Z588 u44 44),Z4133,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1331 82),Z2342,Z3617⟩,⟨Z735,(R Z1547 u96 96),Z2690,Z3873⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3979,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u18 Z971 18),Z1958,Z3004⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R u119 Z1174 119),Z2170,Z3445⟩,⟨⟨Z632,Z4149,Z632,Z632⟩,(R u32 Z1406 32),Z2368,Z3686⟩,⟨Z781,(R u98 Z1735 98),Z2733,Z3907⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4003,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1027,Z2021,Z3071⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,(R u108 Z2262 108),Z3495⟩,⟨⟨Z658,Z4165,Z658,Z658⟩,Z1455,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3760⟩,⟨Z804,(R (R Z1793 u97 97) u115 115),Z2782,Z3923⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4020,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1070,Z2056,Z3222⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,Z1282,Z2309,Z3555⟩,⟨Z701,(R u32 Z1502 32),(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R u127 (R u119 Z2852 119) 127),Z3942⟩⟩⟩,⟨⟨⟨⟨Z88,Z3965,Z88,Z88⟩,Z924,(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z336,(R Z4044 u115 115),Z336,Z336⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3351⟩,⟨⟨(R u108 Z610 108),Z4137,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u59 Z1350 59),Z2348,Z3632⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1552 u96 96),(R Z2697 u115 115),Z3878⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R u82 Z997 82),(R (R Z1982 u47 47) u55 55),Z3016⟩,⟨⟨Z395,Z4062,Z395,Z395⟩,(R u32 Z1187 32),(R u108 Z2198 108),Z3456⟩,⟨⟨Z643,(R Z4153 u115 115),Z643,Z643⟩,(R u32 Z1413 32),Z2374,Z3716⟩,⟨(R u32 Z785 32),(R u98 Z1740 98),(R Z2751 u125 125),Z3911⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4007,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1039,Z2033,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,(R u108 Z2268 108),Z3505⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3764⟩,⟨Z810,(R u34 Z1803 34),Z2793,Z3929⟩⟩,⟨⟨⟨Z309,Z4025,Z309,Z309⟩,Z1076,Z2062,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4121,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1293 18),(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨Z706,(R u32 Z1512 32),(R u59 Z2602 59),Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z1880,(R (R Z2881 u55 55) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,(R u98 Z1938 98),Z2989⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,(R (R Z1151 u31 31) u55 55),(R u108 (R u98 Z2145 98) 108),Z3375⟩,⟨⟨Z619,(R Z4141 u115 115),Z619,Z619⟩,(R (R Z1389 u95 95) u123 123),Z2358,Z3641⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2719,Z3896⟩⟩,⟨⟨⟨Z194,Z3993,Z194,Z194⟩,(R u82 Z1007 82),(R Z2006 u111 111),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z401,Z4081,Z401,Z401⟩,Z1192,(R u108 Z2253 108),Z3463⟩,⟨⟨Z648,(R Z4157 u115 115),Z648,Z648⟩,Z1428,Z2378,Z3735⟩,⟨Z790,Z1751,Z2757,Z3915⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4011,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1051,Z2044,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u108 Z2275 108),Z3524⟩,⟨Z670,Z1490,(R (R Z2537 u97 97) u115 115),Z3794⟩,⟨Z818,(R u108 (R u98 Z1836 98) 108),Z2802,Z3933⟩⟩,⟨⟨⟨Z317,Z4030,Z317,Z317⟩,(R u18 Z1083 18),Z2088,Z3317⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,(R u18 Z1303 18),Z2330,Z3594⟩,⟨Z713,Z1525,(R u59 Z2614 59),Z3842⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,(R u119 Z2891 119),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
