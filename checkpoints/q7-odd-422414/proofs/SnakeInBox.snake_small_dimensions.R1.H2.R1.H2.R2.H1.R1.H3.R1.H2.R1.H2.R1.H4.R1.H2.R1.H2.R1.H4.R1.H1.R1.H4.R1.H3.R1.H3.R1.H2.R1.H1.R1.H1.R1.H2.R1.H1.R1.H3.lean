import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 102264782405656) (lf 548875) (lf 548875)) (lf 8486322021408760414342) (lf 13893197963) (lf 68727597867093)) (node (node (lf 96217938911371) (lf 15704342563) (lf 96217938911371) (lf 96217938911371)) (lf 97318524526737) (lf 133605361344659) (lf 3211535)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 6241787937) (lf 3260741)) (node (lf 10551681742394114621454) (lf 139100905906333) (lf 1062978719843958954) (lf 3178861))) (node (node (node (lf 4765048839) (lf 11678220316) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 1941725) (lf 1693423836756607032)) (node (node (lf 7674638247921714299016) (lf 14631157850) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 118211661586583) (lf 3178789)) (node (node (lf 1269787) (lf 14362124374) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 860261) (lf 3178833)) (node (lf 2214846489) (lf 35738222010401) (lf 139104127639725) (lf 3228021))) (node (node (node (lf 2885902347) (lf 10940039198) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 936862535504150670) (lf 139104597410012)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 120410684874907) (lf 3244337)) (node (node (lf 85232590957988797898440714) (lf 16107044965) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272302936090) (lf 127008761233574) (lf 3473755)) (node (lf 864779649745649816) (lf 1630279) (lf 132507057856721) (lf 3383707))) (node (node (node (lf 10537279629) (lf 1425443) (lf 10537279629) (lf 10537279629)) (lf 97318524510351) (lf 132505178595473) (lf 1056833)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 16443154611) (lf 14832853149) (lf 3506491)) (node (node (lf 8043618172539877081226) (lf 136355683172466) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311925) (lf 131957033582760) (lf 3342691)) (node (lf 1417385) (lf 126458200121478) (lf 1666395641519685682) (lf 113259361976336)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 2751782921) (lf 129207314800843) (lf 112434676543674628493180980)) (node (node (lf 113810124955783) (lf 16241279011) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783057) (lf 6241820755) (lf 3490073)) (node (node (lf 7896026205551422750854) (lf 16643981379) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023607) (lf 1585337443887480864) (lf 3211591)) (node (lf 10551960965571011592206) (lf 1581239) (lf 1941613) (lf 3285391))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 1695823) (lf 16712114361)) (node (node (lf 1204243) (lf 16107552880) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 1753240) (lf 3309861)) (node (node (lf 50029725442067) (lf 133055269191766) (lf 50029725442067) (lf 50029725442067)) (lf 136902151184553) (lf 57731273482311) (lf 3277139)) (node (lf 2214830105) (lf 11806492703664571351088) (lf 16175177901) (lf 3252619))) (node (node (node (lf 13624254603) (lf 105563719991326) (lf 13624254603) (lf 13624254603)) (lf 3288702989) (lf 1712209) (lf 1139544861982818492)) (node (node (lf 14161436819) (lf 138550679928886) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 120960977551514) (lf 3309875)) (node (node (lf 120407060603027) (lf 128658296356966) (lf 120407060603027) (lf 120407060603027)) (lf 12550824107) (lf 62129454243881) (lf 3342685)) (node (lf 319523) (lf 56630687948871) (lf 132506990739632) (lf 3506559))) (node (node (node (lf 43432789811215) (lf 12482723875) (lf 43432789811215) (lf 43432789811215)) (lf 11745452199) (lf 63227757764691) (lf 3227907)) (node (node (lf 47832446984211) (lf 119859653066816) (lf 47832446984211) (lf 47832446984211)) (lf 9002857885867424759956) (lf 6376087631) (lf 3277117)) (node (lf 103914386186389) (lf 95507501207548606221221916) (lf 59930565173323) (lf 3457383)) (node (lf 1368103) (lf 5436416009) (lf 134706483585203) (lf 126453501706256)))) (node (node (node (node (lf 89070240874630) (lf 128653061865496) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 1053962173398212746) (lf 139104664576181)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 1761367) (lf 3490077)) (node (node (lf 10330428900450345598984) (lf 13825253454) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023605) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 10671546511) (lf 1532079) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 10469810204) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 43435743043599) (lf 68727329235005)) (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 51133398278171) (lf 3260711)) (node (node (lf 32437673615379) (lf 126458467762266) (lf 32437673615379) (lf 32437673615379)) (lf 1531963) (lf 1612345298024710182) (lf 3408215)) (node (lf 2214797329) (lf 12953559225) (lf 62129722695761) (lf 3506553))) (node (node (node (lf 11476885643) (lf 119857371365406) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 5436465169) (lf 8658067569)) (node (node (lf 29139004497941) (lf 117660227125306) (lf 29139004497941) (lf 29139004497941)) (lf 4094107701) (lf 8389369947) (lf 3408183)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 66528037642281) (lf 3440993)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 86871082516496))) (node (node (node (lf 87420906365067) (lf 13825064995) (lf 87420906365067) (lf 87420906365067)) (lf 35737416605713) (lf 63227757748243) (lf 3326211)) (node (node (lf 47832446984199) (lf 131954281152576) (lf 47832446984199) (lf 47832446984199)) (lf 31339772698647) (lf 778271) (lf 3440961)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 1630362445917274154) (lf 3309929)) (node (lf 10847144904496058220550) (lf 50033081278475) (lf 1099011914909499570) (lf 136349106503696)))) (node (node (node (node (lf 2617368583) (lf 138548666662936) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 1663117) (lf 2039929)) (node (node (lf 114910844559501) (lf 12886327360) (lf 114910844559501) (lf 114910844559501)) (lf 132503030800529) (lf 12617996332616565440534) (lf 3440927)) (node (node (lf 101715094446217) (lf 133054732320846) (lf 101715094446217) (lf 101715094446217)) (lf 94300641436780481642561560) (lf 128658297348258) (lf 3440975)) (node (lf 35736342749213) (lf 1433759) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 1006739467) (lf 133051376877596) (lf 1006739467) (lf 1006739467)) (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 14020102025498287898684)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 133602810945683) (lf 12765570287955625000986) (lf 3244331)) (node (node (lf 50031738740763) (lf 136354072559706) (lf 50031738740763) (lf 50031738740763)) (lf 32439015923739) (lf 127558852821190) (lf 3539287)) (node (lf 88521223381137) (lf 614467) (lf 13577380161132188991568) (lf 3391869))) (node (node (node (lf 1206988891270258698) (lf 131951999451166) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12684992653) (lf 7583965201) (lf 1056889)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 6241820701) (lf 3211577)) (node (node (lf 120409073868939) (lf 138554169589866) (lf 120409073868939) (lf 120409073868939)) (lf 68723839311931) (lf 136905372803303) (lf 3539297)) (node (lf 368681) (lf 127007486173319) (lf 64329148424243) (lf 100065222246416))) (node (node (node (lf 96216999387271) (lf 14630469667) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446929) (lf 102158438020455122562727954) (lf 3514795)) (node (node (lf 118208171548823) (lf 13825065027) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501730326) (lf 6376054863) (lf 3547567)) (node (lf 18144022454295) (lf 106115557073053) (lf 130307900137643) (lf 3441003)) (node (lf 127005338427527) (lf 12175328513094792527882) (lf 66528306159701) (lf 10200834072))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563317338136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 15772377291) (lf 68727597867061)) (node (node (lf 113810124955787) (lf 15704809578) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849709) (lf 119861130453138) (lf 3244303)) (node (node (lf 118208171532423) (lf 15704342595) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136309) (lf 1585337443887579216) (lf 3293509)) (node (lf 10551960966121102983190) (lf 7084401006900703232156) (lf 129758144315562) (lf 3244397))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 1810573) (lf 1693423836756508728)) (node (node (lf 7674638256168252850316) (lf 1425509) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439150206995) (lf 118211594469526) (lf 3195173)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184565) (lf 893029) (lf 3244369)) (node (lf 35736342749201) (lf 35738221944865) (lf 15906726061) (lf 3277173))) (node (node (node (lf 5033385995) (lf 11678236702) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 114363102478478) (lf 139104597409980)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 8929061901273753084066) (lf 120960977617098) (lf 3326257)) (node (node (lf 87421711769747) (lf 16241279077) (lf 87421711769747) (lf 87421711769747)) (lf 1414162721943142426) (lf 1908841) (lf 3490139)) (node (lf 864779649745649808) (lf 47834058006599) (lf 132507057856689) (lf 3408255))) (node (node (node (lf 1171471) (lf 1425571) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 16174948497) (lf 3162371)) (node (node (lf 47832447000599) (lf 12885450816) (lf 47832447000599) (lf 47832447000599)) (lf 12685090997) (lf 139103053766813) (lf 3522875)) (node (node (lf 1286173) (lf 138554706460786) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 136355080093864) (lf 3359079)) (node (lf 1482921) (lf 5436416071) (lf 1666395090623021106) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 120410416439435) (lf 112434676557187076642734132)) (node (node (lf 113811198697607) (lf 16241680498) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 7852433491) (lf 3244315)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 1585337443753263136) (lf 3424585)) (node (lf 10805829787) (lf 1581231) (lf 68727060930667) (lf 3375473))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 44535523139655) (lf 136905574121656)) (node (node (lf 1812111379) (lf 16241770610) (lf 1812111379) (lf 1812111379)) (lf 63225610002451) (lf 2031768) (lf 3326245)) (node (node (lf 32437539397643) (lf 136353804124246) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184537) (lf 1612345848116297798) (lf 3293523)) (node (lf 35736342732817) (lf 11806492703664571351072) (lf 16980484269) (lf 3375481))) (node (node (node (lf 10403045515) (lf 10603749406) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 5436465225) (lf 1056863)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639475) (lf 120410617757850) (lf 3326259)) (node (node (lf 102814874558603) (lf 131956831289446) (lf 102814874558603) (lf 102814874558603)) (lf 12550824091) (lf 66527500755017) (lf 3318163)) (node (lf 352291) (lf 47834057990151) (lf 1085497268139327664) (lf 3539327))) (node (node (node (lf 43432789794827) (lf 12483584058) (lf 43432789794827) (lf 43432789794827)) (lf 11745452175) (lf 63228026200147) (lf 3260675)) (node (node (lf 30238650327047) (lf 12885729344) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 778331) (lf 3350935)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 58830516477995) (lf 3506535)) (node (lf 56628540153895) (lf 12101532530700077023240) (lf 134156727894226) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 1712331) (lf 139104933028021)) (node (node (lf 26940249612303) (lf 16912769148) (lf 26940249612303) (lf 26940249612303)) (lf 132503030833297) (lf 1540282755446358086) (lf 3522845)) (node (node (lf 84122774184073) (lf 126457662455886) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023593) (lf 106994141352965631956762658) (lf 3293515)) (node (lf 720663361889681550) (lf 1532063) (lf 13429734148749317144620) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498123) (lf 12322848423588720623686) (lf 14020102025498824900700)) (node (node (lf 3422773267) (lf 105565330604086) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 51133398212635) (lf 3309863)) (node (node (lf 50029859659795) (lf 128657491050586) (lf 50029859659795) (lf 50029859659795)) (lf 33539064487979) (lf 128108608643271) (lf 3424599)) (node (lf 4362346521) (lf 12953559217) (lf 62129722695729) (lf 3187075))) (node (node (node (lf 13624369291) (lf 10604027934) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 62127843434513) (lf 1056893)) (node (node (lf 86321931657363) (lf 119859250413626) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 6241869853) (lf 3424567)) (node (node (lf 120407194820747) (lf 131957099724906) (lf 120407194820747) (lf 120407194820747)) (lf 35738222026805) (lf 108807456308923179341512744) (lf 3473761)) (node (lf 1400995) (lf 98531217821732469624815622) (lf 1990771) (lf 9663963152))) (node (node (node (lf 96216999387275) (lf 13825761358) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446957) (lf 63228026183699) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 133053792796736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11437233557518980268054) (lf 6376087639) (lf 3473729)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 1630361895557480490) (lf 3342697)) (node (lf 127005338443943) (lf 58829174300683) (lf 133605831098546) (lf 138548129792016)))) (node (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 1810641) (lf 66528306077753)) (node (node (lf 114910844690577) (lf 1425475) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607889) (lf 14430134471) (lf 3473695)) (node (node (lf 10268876937) (lf 136353267253326) (lf 10268876937) (lf 10268876937)) (lf 136901614297269) (lf 133056343859362) (lf 3457359)) (node (lf 2214846493) (lf 864793395251757214) (lf 16175177963) (lf 3506547))) (node (node (node (lf 1812062219) (lf 136349911810076) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 114912858300615) (lf 139104664527069)) (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 12765570287955624935450) (lf 3309867)) (node (node (lf 50031738707987) (lf 138553095848026) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 127558852821158) (lf 3359067)) (node (lf 106113677893785) (lf 680003) (lf 13577380161132188991536) (lf 3416479))) (node (node (node (lf 86321394720907) (lf 133051511095326) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 12396716465226540187664) (lf 8658034753)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 8389369885) (lf 3359035)) (node (node (lf 6862900449933387776138) (lf 133057014022256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860085) (lf 132506789404841) (lf 3162467)) (node (lf 434217) (lf 127008023044231) (lf 63228563054643) (lf 102264245534736))) (node (node (node (lf 113809185431687) (lf 14631067738) (lf 113809185431687) (lf 113809185431687)) (lf 11215908654132547092496) (lf 133605361377491) (lf 3547567)) (node (node (lf 118207768879239) (lf 14362001475) (lf 118207768879239) (lf 118207768879239)) (lf 1396146124410372118) (lf 6376054815) (lf 3178821)) (node (lf 18144022454287) (lf 139101174472877) (lf 129207851638955) (lf 3457387)) (node (lf 127005875298439) (lf 12175328519691862294538) (lf 66528306159669) (lf 10939990040))))) (node (node (node (node (node (lf 1138823) (lf 10201096216) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 14698504331) (lf 66528305913909)) (node (node (lf 113811198697611) (lf 16107044899) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 133055269986450) (lf 3457297)) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 1585337443887579168) (lf 3342661)) (node (lf 10551960966121102983182) (lf 9298023808194401697964) (lf 1062978719843958954) (lf 3309933))) (node (node (node (lf 10134610055) (lf 102265050841116) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 1941645) (lf 16712114409)) (node (node (lf 7674638256168252850312) (lf 15436464230) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878454323) (lf 16711868569) (lf 3227941)) (node (node (lf 50029859676187) (lf 128657222615126) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280857) (lf 958565) (lf 3260753)) (node (lf 2214846481) (lf 35737953509409) (lf 16980517101) (lf 3309941))) (node (node (node (lf 5033517067) (lf 100066161770526) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 114363102445710) (lf 139104597278908)) (node (node (lf 12013756563) (lf 133053121708086) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3162419)) (node (node (lf 120407194837147) (lf 16643981413) (lf 120407194837147) (lf 120407194837147)) (lf 12685107371) (lf 66528037642343) (lf 3244381)) (node (lf 864779649745617040) (lf 56630151028807) (lf 132506789224625) (lf 3441023))) (node (node (node (lf 17043571204107) (lf 12214255651) (lf 17043571204107) (lf 17043571204107)) (lf 97318524477583) (lf 1728595) (lf 3187075)) (node (node (lf 30238650327059) (lf 113262583201856) (lf 30238650327059) (lf 30238650327059)) (lf 12416622741) (lf 16980353181) (lf 3178813)) (node (node (lf 85837127663781805736280084) (lf 138555109113976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311917) (lf 136355549880488) (lf 3408231)) (node (lf 1482925) (lf 7047028807) (lf 134706483716307) (lf 119856431841296)))) (node (node (node (node (lf 1335435) (lf 10201374744) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 129206509461643) (lf 139104933028083)) (node (node (lf 113811198828687) (lf 16643981347) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 7852499029) (lf 3277083)) (node (node (lf 31337759301653) (lf 117661569302606) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136281) (lf 1859683) (lf 3162443)) (node (lf 10805829775) (lf 1581215) (lf 62129722712109) (lf 3408241))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 44535523139599) (lf 2072701)) (node (node (lf 1812127763) (lf 16644423800) (lf 1812127763) (lf 1812127763)) (lf 63225878437907) (lf 1794139) (lf 3162407)) (node (node (lf 50029725442059) (lf 138552827412566) (lf 50029725442059) (lf 50029725442059)) (lf 136901614182553) (lf 1612345848116297766) (lf 3342675)) (node (lf 2214830097) (lf 11806492703664571285536) (lf 1135039063399415980) (lf 3424633))) (node (node (node (lf 11476787339) (lf 113260301500446) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 62127843434569) (lf 25636634718)) (node (node (lf 15944596496403) (lf 12482797626) (lf 15944596496403) (lf 15944596496403)) (lf 4094074931) (lf 1810525) (lf 3391797)) (node (node (lf 120407060603019) (lf 133056342933606) (lf 120407060603019) (lf 120407060603019)) (lf 12550758555) (lf 66527500754985) (lf 3375457)) (node (lf 417827) (lf 56630151012359) (lf 132506990543024) (lf 83572547584016))) (node (node (node (lf 43432789794823) (lf 12885426211) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 63228026216531) (lf 3285391)) (node (node (lf 47830836371463) (lf 126456722931776) (lf 47830836371463) (lf 47830836371463)) (lf 31339772796967) (lf 778327) (lf 3375425)) (node (lf 8117288054694580748428) (lf 95509714830349899516968988) (lf 1630362445917470794) (lf 3178857)) (node (lf 56628540137479) (lf 1663051) (lf 134156727894194) (lf 131951059927056)))) (node (node (node (node (lf 1006706695) (lf 133051108442136) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 1810635) (lf 136355885498548)) (node (node (lf 82209907429036952849072140) (lf 12215238710) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751733905) (lf 1540282755446358038) (lf 3359007)) (node (node (lf 10268893333) (lf 128656685744206) (lf 10268893333) (lf 10268893333)) (lf 66524816023577) (lf 106994141370980030466244642) (lf 3342667)) (node (lf 1318945) (lf 1499311) (lf 13429788191944845590572) (lf 3359091))) (node (node (node (lf 92368641532038) (lf 128653330300956) (lf 92368641532038) (lf 92368641532038)) (lf 129204361715851) (lf 12322848423588720623630) (lf 14020102025498824900668)) (node (node (lf 5570256915) (lf 12214362166) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 50033349713947) (lf 3326247)) (node (node (lf 32437673615371) (lf 131956025983066) (lf 32437673615371) (lf 32437673615371)) (lf 33539064487963) (lf 128108608643239) (lf 3473751)) (node (lf 4362346513) (lf 869298094524989600) (lf 62129722499121) (lf 3219847))) (node (node (node (lf 13624500363) (lf 126454441230366) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 7583965257) (lf 8658067521)) (node (node (lf 99516339658901) (lf 12483076154) (lf 99516339658901) (lf 99516339658901)) (lf 4094074901) (lf 68725718605853) (lf 3506487)) (node (node (lf 120409073901723) (lf 133056611369066) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026797) (lf 108807751456828358694338600) (lf 3490145)) (node (lf 1466531) (lf 127008023109831) (lf 64329148555347) (lf 10939924496))) (node (node (node (lf 113809185431691) (lf 14362001443) (lf 113809185431691) (lf 113809185431691)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 3449251)) (node (node (lf 118207768879251) (lf 136352327729216) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501828646) (lf 6376087631) (lf 3506497)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 130307900334283) (lf 3359083)) (node (lf 127005875314855) (lf 58829979607051) (lf 2007157) (lf 85772107743256)))) (node (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 1941713) (lf 1693423836756607080)) (node (node (lf 6493974569610265067656) (lf 13825851470) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 14430134423) (lf 3490079)) (node (node (lf 12416393353) (lf 138552290541646) (lf 12416393353) (lf 12416393353)) (lf 136901614297257) (lf 133056612294818) (lf 3490127)) (node (lf 18144022437905) (lf 1581121) (lf 132507057873069) (lf 3539315))) (node (node (node (lf 2885804043) (lf 138548935098396) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 113813078204559) (lf 139104664527037)) (node (node (lf 14161191059) (lf 12214640694) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 12765570287405265141786) (lf 3326251)) (node (node (lf 50031738707979) (lf 15435874405) (lf 50031738707979) (lf 50031738707979)) (lf 1414163272303001642) (lf 1044962122311188646) (lf 3391835)) (node (lf 106113677893777) (lf 811075) (lf 13577380161132188794928) (lf 3506557))) (node (node (node (lf 9731940491) (lf 136350046027806) (lf 9731940491) (lf 9731940491)) (lf 8707709976289488486540) (lf 16174948559) (lf 1056881)) (node (node (lf 17044108140551) (lf 133053390143546) (lf 17044108140551) (lf 17044108140551)) (lf 12685058227) (lf 12839492372788973043740) (lf 3391803)) (node (node (lf 8043618172539944263826) (lf 136355548954736) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723570860077) (lf 136904835915945) (lf 3228003)) (node (lf 10773348927599370633250) (lf 117661570228358) (lf 1666395641519816786) (lf 105562780467216))) (node (node (node (lf 113810124972175) (lf 15435874339) (lf 113810124972175) (lf 113810124972175)) (lf 11216124826914660876304) (lf 120410953375891) (lf 3383707)) (node (node (lf 118209782161559) (lf 14630469699) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 6375989279) (lf 3195205)) (node (lf 18144022421519) (lf 139101174472861) (lf 129758144512202) (lf 3506539)) (node (lf 6715398561535624495238) (lf 14698537163) (lf 68727329415253) (lf 11678187544))))) (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 15772246155) (lf 112434528969722038816768052)) (node (node (lf 96217938911367) (lf 16107462768) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849705) (lf 133055538421906) (lf 3211543)) (node (node (lf 118209782145159) (lf 16241279043) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558553) (lf 12987084340327048937504) (lf 3162439)) (node (lf 10551960966121102950414) (lf 1581243) (lf 129207784521898) (lf 3342701))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 1062970472298791052) (lf 136905641238713)) (node (node (lf 7674638256168252833928) (lf 15704899690) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284424723) (lf 2031830) (lf 3260709)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 106115288604825) (lf 1892455) (lf 3162451)) (node (lf 4362346527) (lf 11806208974138999439392) (lf 139104396091565) (lf 3342709))) (node (node (node (lf 10403029131) (lf 102265185058846) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 113813011087502) (lf 139104060407996)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 8929061901273685835922) (lf 120960977617050) (lf 3277107)) (node (node (lf 102814874558611) (lf 16912449637) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 62129454243913) (lf 3277149)) (node (lf 1335331) (lf 56630687899719) (lf 132506990739664) (lf 3473791))) (node (node (node (lf 17043571204103) (lf 12215148598) (lf 17043571204103) (lf 17043571204103)) (lf 11879702671) (lf 50033618231379) (lf 3195139)) (node (node (lf 47830836371475) (lf 117660629778496) (lf 47830836371475) (lf 47830836371475)) (lf 16443220149) (lf 138553297944732) (lf 3244349)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 1925227) (lf 3424615)) (node (lf 98967590600866) (lf 7047094345) (lf 134706483716275) (lf 9664503824)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 3288670217) (lf 129207314768011) (lf 136905641320629)) (node (node (lf 6420178585566483398790) (lf 16644333688) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751766673) (lf 6241820693) (lf 3293467)) (node (node (lf 10330428900450345598996) (lf 119860592590926) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953542169) (lf 63229100089443) (lf 3195211)) (node (lf 10671579279) (lf 1532087) (lf 68726792478765) (lf 3457393))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 44535523106831) (lf 68727329366109)) (node (node (lf 3422740499) (lf 16912859260) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 51133398278219) (lf 3211559)) (node (node (lf 50031738724379) (lf 14630559834) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433594024) (lf 1612345848116068390) (lf 3359063)) (node (lf 4362346525) (lf 11806492703664302850080) (lf 1974385) (lf 3449251))) (node (node (node (lf 13624270987) (lf 117658348077086) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 7583965263) (lf 8658067577)) (node (node (lf 46732801122323) (lf 113262180548666) (lf 46732801122323) (lf 46732801122323)) (lf 7852171315) (lf 6241869909) (lf 3359031)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 66528037642313) (lf 3408225)) (node (lf 811043) (lf 98530627489893313900199942) (lf 132506722107568) (lf 85771570872336))) (node (node (node (lf 9961593089371192508422) (lf 12886237248) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1450033) (lf 50033618214931) (lf 3293443)) (node (node (lf 47832447049751) (lf 128655746220096) (lf 47832447049751) (lf 47832447049751)) (lf 31339772796951) (lf 778319) (lf 3408193)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 1630362445917470762) (lf 3211625)) (node (lf 10846928731713944436742) (lf 58829979639883) (lf 134156727763122) (lf 133050571571216)))) (node (node (node (node (lf 1543626759) (lf 136349643374616) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 1941707) (lf 138555110105268)) (node (node (lf 97316511015049) (lf 12483674170) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607913) (lf 1540282755446259734) (lf 3408159)) (node (node (lf 10268893321) (lf 131955220676686) (lf 10268893321) (lf 10268893321)) (lf 94298575369917379513745432) (lf 133606435250403) (lf 3359055)) (node (lf 18144022470673) (lf 1499295) (lf 13429788193594314358828) (lf 3391859))) (node (node (node (lf 1138699) (lf 131951865233436) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 12322848423588720590862) (lf 14020102025498824769596)) (node (node (lf 5570453523) (lf 113261912113206) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 12765570287955625001034) (lf 3162411)) (node (node (lf 50029859659787) (lf 133055537627226) (lf 50029859659787) (lf 50029859659787)) (lf 33539064422427) (lf 128108608413863) (lf 3490135)) (node (lf 88521357631641) (lf 581699) (lf 62129454063665) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 128653464518686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 5436416017) (lf 8658034801)) (node (node (lf 98966516703378) (lf 126456320278586) (lf 98966516703378) (lf 98966516703378)) (lf 7852236853) (lf 8389369941) (lf 3522871)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026781) (lf 108807751488355205353373736) (lf 3514795)) (node (lf 1859747) (lf 118211393151111) (lf 64329148555315) (lf 11678122000))) (node (node (node (lf 87420906365063) (lf 14362632278) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 3482023)) (node (node (lf 87421443301511) (lf 138551351017536) (lf 87421443301511) (lf 87421443301511)) (lf 1396146674501828630) (lf 6376087583) (lf 3522881)) (node (lf 1302559) (lf 139101174472885) (lf 130307900334251) (lf 3391851)) (node (lf 127004935774343) (lf 12175256455500754599946) (lf 68727597867123) (lf 86871619387416)))) (node (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 1712269) (lf 13872528070710125199416)) (node (node (lf 7674566190327676371080) (lf 14362722390) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 14430036119) (lf 3522847)) (node (node (lf 6789122479188201341064) (lf 119861129461846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 827491) (lf 3539279)) (node (lf 35736342749209) (lf 35738222010417) (lf 16980484331) (lf 3178869))) (node (node (node (lf 5033287691) (lf 10603487262) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 114363102478534) (lf 139104664395965)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 121510733439179) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 15704342629) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1414163272303001626) (lf 127558852591782) (lf 3440987)) (node (lf 106113677861009) (lf 1459221260487163970) (lf 13577380161131920359472) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 138549069316126) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 14027448465) (lf 8657969217)) (node (node (lf 30238650343447) (lf 136351925076026) (lf 30238650343447) (lf 30238650343447)) (lf 12148170901) (lf 16980353243) (lf 3440955)) (node (node (lf 8043618172539944263818) (lf 138554572243056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723570860061) (lf 136905372803241) (lf 3309923)) (node (lf 1482915) (lf 126457663250566) (lf 1666395641519816754) (lf 9664225296))) (node (node (node (lf 113811198713999) (lf 15436374118) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783085) (lf 133605092909203) (lf 3178765)) (node (node (lf 118208171532435) (lf 827459) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 8657805393) (lf 3227973)) (node (lf 17044242358287) (lf 139100905971869) (lf 129758144512170) (lf 3539307)) (node (lf 8486285992611741450374) (lf 15772278987) (lf 68727329415221) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22622cac5230b29 0x10ca4b3c7d704f2 0x24e448d84e9089e 0x13bc21944e992ba) (w 0x14aa4b5c44f12d3 0x14b24b6c3b7077a 0x16fa4b7c1c9039e 0x1f043b1497192ce)) (q (w 0x1a563e086948ec7 0x25d60c189738dda 0x60a4bbc7c10dd9 0x13ac0d389798272) (w 0x25ee49c885d11be 0x110a4bec04d011d 0x260603f897f88be 0x1eb237bc67b0ded))) (q (q (w 0x261637889838f5e 0x1d424c3c5170a71 0x14243d6c7ad0f5e 0x13c428449898c42) (w 0x151430e498b834e 0x24c409c88d6931b 0x264634a874c931f 0x264e33e87bf0c99)) (q (w 0x1efa4cac7c10f55 0x26663a689978f82 0x2676284899b8c9a 0x1d344cfc7c10db5) (w 0x216422c87d09343 0x26960da85089347 0x14c44d3c6770ed1 0x265e4cb87aa9353)))) (q (q (q (w 0x265436749ab8c9a 0x26b620484c2932b 0x11124d7c2190ac9 0x19ec34f49b18826) (w 0x24d426988369367 0x26de3e4864c936b 0x1a7c326867b0f95 0x69c07789788d3f)) (q (w 0xd5c41b49b989da 0x26f609c81849377 0x26c422349bf834e 0x25c62a289709383) (w 0x270e27584f110a1 0x424e2c74d0a11 0x1b124e3c1d5057e 0xac435086c58f66))) (q (q (w 0xc2417a42b183ba 0x272e1ac83a89393 0x193c301835b0c69 0x273e22e83de939b) (w 0x27460d080df030d 0x190a16dc2db0581 0x1bb24e9c25104a6 0xeac19e89d5933e)) (q (w 0x275e32981a706b2 0x17ba4ecc5990b8d 0x1eec3a749db8c1a 0xe2c42149dd8f72) (w 0x21dc00849df871a 0x278e3ab875493c3 0x1e4438d49e58dea 0x1c724f3c7c70e37))))) (q (q (q (q (w 0x19d4369471d8eae 0x1b4e4c885068ceb 0x27a63dc87bb0ddd 0x424f5c4f310a1) (w 0x1cea4f6c149029a 0x27c63a689ef8f82 0x1b724f9c6790dc1 0x27d634b86dd8f76)) (q (w 0x232a4f9c9f30e85 0x194c47b49f78cc2 0x23a24fcc6610376 0x27b446949fb8cc2) (w 0x21ec00849ed90d6 0x53c0a3814b10f7 0x224c008414793da 0x21be43780108297))) (q (q (w 0x1c12435c86b0021 0x27b635583bf0ce6 0x19324fec3d5087d 0xff426449ff8f8a) (w 0x227a501c4df1403 0x2816276890d011a 0x5760af800b02b9 0x57e42684fb1219)) (q (w 0x57c27e84f9109d 0x5440a9801082bf 0x1b3e3e086ce940f 0x1bb2504c9850c41) (w 0xa7c19f4a0b8d9e 0x283e3d78732941b 0x284e24b8a118d32 0x1a6250ac7c10e5d)))) (q (q (q (w 0x219c0084a178cea 0x2866507871890cf 0x239c45c83091255 0x287650a874c9437) (w 0x1a7250fc7bb0f71 0x1ed435146798cf2 0x1b1a34ec1dd0db2 0x19b635382b30cda)) (q (w 0xefa43bc87703cd 0x224c0f34a218df6 0x77433986aa9127 0x128625084468ce7) (w 0x142a355c9e50759 0x18342f6450b93ba 0x289602880109447 0x141a513c5170afd))) (q (q (w 0x1f0438b4a2989da 0x1cf2515c74d0e2f 0x1c6c34d4a2d8f76 0x248a517c4370d37) (w 0x1732518c9270ab2 0x196447a4a338b4a 0x156c29f4a358cc2 0x27ac4274a3783e6)) (q (w 0x13ec27b891e93d7 0x102c26149eb93d6 0xd641ab883c9473 0xeb44bb87be9477) (w 0x28f61b389778c9a 0x4251fc5450a5d 0x21cc0084a4190c6 0x13b4278884e90e7)))))) (q (q (q (q (q (w 0x291628788569487 0x29262788a4790b6 0x1602525c4f11081 0x29361ff822f0b46) (w 0x173a0ffc1d103fd 0x1722527c2150432 0x48c4194a518ac6 0x1f22529c8d710aa)) (q (w 0x1a7c0c347c98eae 0x295e33b878e94ab 0x2966128825b0b05 0x1dd63d587c10ee9) (w 0x1e6252dc3d90889 0x1b7e36f8a5d8f5e 0x111252fc7c10f29 0x7941974a6187ae))) (q (q (w 0x297c3c5432f83c2 0x1e5c3dd86d094c7 0x299e1eb844694cb 0x42534c7ab0c45) (w 0x1112535c10301fe 0x275419f4a6d8892 0x198a538c3ab14df 0xc3508a738f66)) (q (w 0x150c30f4a7583ba 0x29e62fc862094ef 0x1e5a53dc5f710b9 0x9bc2e647978f76) (w 0x29ee53d885e94fb 0x198e33286630005 0x1112332ca1f0f19 0x17dc2f0478d805a)))) (q (q (q (w 0x2a061f0844694ff 0x2a0e1838309102d 0x2262542c9d50681 0x1b8a543c8950612) (w 0xd7c31b467b8cf6 0x1882544c64b09b6 0x75c28d4a8b861a 0x14402985868a37)) (q (w 0x2a3e2048446951b 0x2a46026804f0b0d 0x15fa534c54514d1 0x19dc3794a938b32) (w 0x13bc278884c8cef 0x2a5e4e18409152b 0x29c254cc5f50c81 0x1e3a538c64b06ae))) (q (q (w 0xd4432246778cee 0x16643204a9b8bea 0x2a7e1548a70953b 0x2122550c4f10fed) (w 0xaa42f14aa38612 0x2a9e26f84c2954b 0xbda525ca4b0021 0x2aae1d58aa99416)) (q (w 0x2ab62ee85891531 0x215a557c4f11085 0x1e443bd4ab189e2 0x191c17386409567) (w 0x2ade154833e956b 0x15ca3bbc7bb0eed 0x1ebc3bc4ab98a1e 0x1e662ee856d0f32))))) (q (q (q (q (w 0x171a55dc67b0679 0x9bc2e74abd8b12 0x1c9e3d98726957f 0x1ecc3864ac18df6) (w 0xefc1fb86fb0e1b 0x2240468a409587 0x2b1620484ca8113 0x22a2046c08d1131)) (q (w 0x162c31c496792ce 0x2b2650a878a958f 0x2262565c30d11e9 0x11ec2654acd8732) (w 0x2b462c585bc959f 0x111a569c7af0ecd 0x12c2214ad587aa 0x2b66278884895af))) (q (q (w 0x128a56dc35f104d 0x2122015c02b005e 0xe6456c4add959a 0x2b7e20a84c695b3) (w 0x171c2e6821f0ac5 0x2b6656c88988ac7 0x2122570c3d70945 0x1e542ee408d811a)) (q (w 0xb741c147958cfa 0x23b428788ee95c7 0x2ab6556856c95cb 0x42573cab30ae1) (w 0x1edc31c47fb8ff6 0x29cc37d467d8cfa 0x29d237dc3bf0006 0x185a539c2a1054e)))) (q (q (q (w 0x27b40ee4ae985ce 0x2bae13785d093db 0x2bb644e84f9113d 0x2bbe44f84f31141) (w 0x23da578c4ef1139 0x1412579c6530cc2 0x116428446ab8d56 0x2bde3ab879295eb)) (q (w 0x137c57cc4030991 0x2bf6204843e95f7 0x77257fc645115d 0xd14321466d8cda) (w 0x2c0e20b86409603 0x2c160c189910a09 0x2b3c2618121099a 0x2b7c2654b0788f6))) (q (q (w 0x2c261af834095bf 0x612585c7bb0d2d 0xd640d1833f13ea 0x19344cb8620961b) (w 0x1412587c5f7132f 0x28b43e14b119336 0x2c5632684b71627 0x2c5e275865309a2)) (q (w 0x17aa1f8c3f10df5 0x27d41a04b198a2e 0x2c7612d86409637 0x2c7e17b8a17030d) (w 0x2c8632a83670755 0x282632d8a090755 0x2c8e2b983390bc5 0x19f625b867d0e75))))))) (q (q (q (q (q (q (w 0x17ac2a185f50c39 0xa5c2e4473b8a72 0x2c9e2c5856c964b 0x1422594c5590b9d) (w 0x1cf250ec497143a 0x12ec4bc8b0b9616 0x119c37d4b2b8272 0x125c24980e7165b)) (q (w 0x2cb62378b2c965f 0x1e443e3c7c70c99 0x173a3b4c7691663 0xebc311826f0a86) (w 0x49425d4b33862a 0x10842e34b3587de 0x1d0c3ab89b6966f 0x14141d086209673))) (q (q (w 0x1dec3c887409677 0x1dee1f78573096e 0x6144c8c9910a11 0x60a59ec06908a2) (w 0xf542514b3f8246 0x2d0e26884ba9683 0x18da56bc05315ad 0x141259dc5f71676)) (q (w 0x2d1e25c8b4593e2 0xfe433886eb0e29 0x167c2be4b498006 0x1d525a6c3ff1697) (w 0x2bd44b88af795ee 0x22643eb8459036a 0x151c22a85b892e3 0x2d460ca83aa969f)))) (q (q (q (w 0x2d4e2848a2b0865 0x60c5aaca1705ed 0x2d6614d889896af 0x16e25adc9910305) (w 0x134c5884b5d889e 0x284e509818296bf 0x112c2844b6181de 0x142422788a896c7)) (q (w 0x2d9e0cd882096cb 0x20825b4c1a10ff9 0x13541a88b6b82e6 0x1cda5b6c6330c6a) (w 0x125c3e4c64d0f92 0x2dc634f897896df 0x19325b9c74f0a09 0x136c5884b758f86))) (q (q (w 0x2de61b9882096ef 0x2dee26884d3115e 0x2c4257fc4d115fe 0x133457f4b7d89a2) (w 0x1ee43dd87c295ff 0x18cc5c0c64d16ff 0x1c1638283be9707 0x14ea5c2c7b70c69)) (q (w 0x1a7c0c14b87805e 0x15143b4852a8d3f 0x27a431c47699152 0x2e264ef889893d3) (w 0x225a3b4c7691149 0xe4c5c5c89906b2 0x1e3a5c6c84313be 0x2cc62dc878f9662))))) (q (q (q (q (w 0x2dba39bc7570e6d 0x2dfc31c4b8f81de 0x8dc4e34b918c9a 0xb040058238846f) (w 0x2e5633d87ca9727 0x26325cbc64d0686 0x2e6e4548b999356 0x2c825cec3931085)) (q (w 0x1b5a590c7590dee 0xbdc3e586d78df2 0x2ccc44c4b9f8c9a 0x2e86224843e9667) (w 0x6cc5884ba38782 0x110c014843e974b 0x2ea64cd8502974f 0x942234bab8892))) (q (q (w 0x2e2a5d6cae107ae 0x18d25c5c38f0712 0xcfa5bfc64d16fe 0x2bdc2814baf86be) (w 0xd3c11c4bb18b72 0x2ece32988ae869f 0x65413780a30fad 0x2e0a049c0630126)) (q (w 0x66c5b54bb58bea 0x4442180c50176 0xd443eb807500fa 0x1edc281863908b2) (w 0x2c443df87c10e9a 0x22a432888630c9a 0x2ede03e884296d7 0x2dac2214bb98fae)))) (q (q (q (w 0x1d342814b6b975a 0x2ea25ddc7bf0f82 0x227422788a90ca2 0x2dae4548b6b177b) (w 0x2efe21f8ba707c1 0x13ac4548b6b177a 0x2ed42f74b6b89a2 0x108420b858916d6)) (q (w 0x22a43288425083a 0x22bc26884eb0b36 0x8dc11c4b6b8b3e 0x1441a74bb5809a) (w 0x2dac26188a0869f 0x2e4a5b5c421082e 0x14ec01781f5046e 0x79c30b855d0a72))) (q (q (w 0x17ac2f9858705c2 0x167c2d18b6b0a2e 0x141a5b5c863082e 0x210c3a68459034a) (w 0x1d404187c10fae 0x11fc32680110f7e 0x218c2218ba7177e 0x2dac5de88a90cba)) (q (w 0x69c4214b939152 0x22bc2688b92977b 0x2e4e275859f083a 0x2b262dc8ac90925) (w 0x210a5c9c59b1725 0x2e4a5e0c7d7034a 0x24c21b4b93882e 0x1e2c38c85090b7a)))))) (q (q (q (q (q (w 0x1ccc3e087af0e9a 0x113c27684930e5e 0x1c6607781828127 0x2efc44e83c90125) (w 0x167c4578653082e 0x229420e84251152 0x1624232847b113e 0x2dac5c988a10b36)) (q (w 0x1cbe3e484928127 0x1e925c9c49b087d 0xefc30487030e96 0x187431182d31787) (w 0x1e2c3d58b4f178b 0x14aa5e3c5450cba 0x283c24a4bc98a8a 0x168c0f34bcb8ea2))) (q (q (w 0x7d429d4bcd8c1e 0x29c3eb4bcf8aba 0x140c2828459032a 0x18cc3dc87bb0e9e) (w 0x13225e8c4eb09a2 0x2f444508481144a 0x161c0fb8217042a 0x108420e84250a76)) (q (w 0x2f34457855d082e 0x162443185f50c1a 0x85e049851716d6 0x2ec42a1849b0a71) (w 0x10744fe889d089e 0x3242c48483082e 0x24c28b82170bda 0x12b427584d116d6)))) (q (q (q (w 0xd3c2644a259152 0x105c21085a30b0e 0x17b4450834f8a2e 0x24c28b8217144a) (w 0x218c2cf88af1152 0x1bfe37f83be842f 0x18ca512c44f1751 0xf72332c5b90cca)) (q (w 0x2f3629c853b005e 0xf642a04bd18a86 0x2f560ca850897a7 0x26be29c89af0a81) (w 0x22bc2f685f516d9 0x109406380c9017a 0x1624241859f0842 0x12b4049851716d6))) (q (q (w 0x2f5e24d8b6a96db 0x1ee43dd87310925 0x2dac2328b6d0f73 0x12b4577889f0782) (w 0x24c28b89af17ae 0x15945c34b6d842e 0x185c02881e30022 0x10842f685870992)) (q (w 0x12041a784170b3e 0x85c4d78b6d1142 0x24c28b8b6b10c6 0x167c5d940938b36) (w 0x4e45c640938126 0xd3e19e8343042f 0x2ea25b5c60d0c81 0x2dac4578b6d89a2))))) (q (q (q (q (w 0x13422184490836 0x2e1e1ff858309d6 0xbf411c81e103fd 0x4042f78629071e) (w 0x12943fe4bb3857a 0x1f442181a117af 0x112422c84430fae 0x1efc3e0874d0a06)) (q (w 0x22a42688b110c9a 0x274c11c4bd989d6 0x2f64457860d1602 0xffc2c18863170e) (w 0x2da65b488429603 0x218c0088a6b01ea 0x6940da8b8894d7 0x2c025ecc7d7170f))) (q (q (w 0x13ac5b64b018126 0x2db6454889d089e 0x139441081a91621 0x22bc5edcb6b099a) (w 0x2c0425287fd16da 0x1ff2580c09309d6 0x129444a8b0701be 0x210c5578bb30336)) (q (w 0x2b5c2c18a070022 0x225a503c863175a 0x160c112834d1612 0x140c3aa87570dc2) (w 0x281c44e8af1089e 0x106c26f8821115e 0x48426184cd09c2 0x2c044508adf0806)))) (q (q (q (w 0x1f5a503c8a90126 0x13b45dd4b01836a 0x28a2584c44f160f 0x2efc224845f17b2) (w 0x1f0444e874d07fe 0x134432687bf1612 0x2c2644f84ed1152 0x22742278b070c99)) (q (w 0x133420d8bbf160f 0x2c2445084030986 0x2c2644f88a909da 0x225a5b6c3ff177d) (w 0x281c5844bb38726 0x2c1a584c8a90cba 0x106c26f8bbf15de 0x22bc5b584cd082a))) (q (q (w 0x1974503889f1612 0x12ea503c0931152 0x3b459783f1026e 0x124c24b846f08ce) (w 0x1ccc3e187bb0e7a 0x12ea39ec7c50f5e 0x117c4be47c38272 0x14ac1e089c1087e)) (q (w 0x19343e287af0ece 0x3e4255497d975a 0x1d9c29583c10946 0x25f432687c50f5e) (w 0xffc2be850d0b06 0x3f4255497d8126 0x13ac4be4b078946 0x22b42a2865712fb)))))))) (q (q (q (q (q (q (q (w 0x17bc0f286169613 0x440ab80c50472 0x2c244508adf00a2 0x218c1ff8bad0b06) (w 0xefa584c62d0126 0x1d2c1e28b2f8e06 0x77428686a90a56 0x1804301820d0bd6)) (q (w 0x263431185bf0bea 0x1d5c3d8876b0f26 0x2ec428185910eaa 0x1d5622785450cae) (w 0x134445084030985 0x22745788755099a 0x228c430889b1612 0x281c45688a9114a))) (q (q (w 0x2c2627b864c8f63 0x17d45ddc50d0bd5 0x1d9c4c6852b17bb 0x1f143e087af0f56) (w 0x1d9e2a286570f7e 0x17ac2f982e10c2d 0x195c3b3864c97bf 0x26ae4d586228ecf)) (q (w 0x22741ff8bab177d 0x218444d84d10eaa 0x229445686571146 0x281c454889f09e6) (w 0x2bb43aa4be18f62 0x133420d8bbf113a 0x2f8445084030986 0x228c430889b0f62)))) (q (q (q (w 0x281c45688a9114a 0x13ac3b388a48eab 0x133454c47679152 0x1d343d58503131a) (w 0x227422789930cae 0x195c04984eb12fa 0x22a450388ad0a8a 0x1ec63aa88af114a)) (q (w 0x20824bec403154d 0x277c1be81a516be 0x106c3eb89710c8e 0x195c1ff8bbf08be) (w 0xf243b34971914a 0x22940498971113a 0x227c45088ad1152 0x1d9e457897d15de))) (q (q (w 0x1d9a4b8c6770759 0x22bc4be88a10f62 0x18723aaca070eaa 0x183c2f747678f5a) (w 0x157c12781e7176a 0x110c5d385c70b9a 0x1ec61ff845d0b06 0x2e22503c4630b99)) (q (w 0x2c44576c1a10366 0x13d4577c4a50ffa 0x2ed62688653113a 0x272c16987a50c0d) (w 0x226431b874b112e 0x277c5c687030726 0x1cf41df826f1086 0x112422584670b9a))))) (q (q (q (q (w 0x218444d85030926 0x194c27a86191146 0x1edc3a686ed09a2 0x1ebc39987bf0f82) (w 0x82c2ab47038f8a 0x1932399c52b0a62 0x2ed444f83c90e06 0x13d445285d30ca6)) (q (w 0x24c3aa87b1113a 0x6d45dc470390c6 0x11742b1473d834e 0x13445d585628f63) (w 0x193c3aa809309d6 0x79a381c703115a 0xb7452c85c70abe 0x17bc32184150836))) (q (q (w 0xeaa3e2c60d16d6 0xe5c44c8a87036a 0xd0409c884313be 0x1f0437c86ed0dc6) (w 0x225c32687bf0f96 0x8941a2865906a2 0x160c57886470fae 0x1174209841b08c6)) (q (w 0x22bc3e288ad0ac6 0x1d5404988630e06 0x10d45158506868b 0x2de444b46e380d2) (w 0x1732381c139024a 0x14420d8239049e 0x218c56f84c3069a 0xefa3dfc4030b06)))) (q (q (q (w 0x1efc45047c59582 0xd160498755068a 0x1d5644b838f1129 0x1f5a3dfc3ad1131) (w 0x69c0d288990536 0xd241a788969583 0x1d0a1a7c29f044a 0x2e543264bb58eae)) (q (w 0x2ee607782f6972b 0x22825cdcb9b1149 0x268419f4be189d6 0x2c8428249a18a0a) (w 0x2e565ca833e9643 0x2f8e4528bc91151 0xeaa5f2c73d0885 0x22ba5f3c623130a))) (q (q (w 0x13342688be98c82 0x2fb6077889497d7 0x134458489990a0d 0x193458984b89333) (w 0x2a1c0d78be69613 0xf242194b139132 0x2fbe1e4896a97cf 0x2fc61a382510471)) (q (w 0x1d0c31b82171685 0x1b843e087570f6e 0xd241a788970db6 0x191c45784d109d6) (w 0x17d420184151142 0x1545f883ed0bd6 0x289c28b85f30afa 0x85e4318093068a)))))) (q (q (q (q (q (w 0x22a41a7c5590b8d 0x191c4578bdf0ca2 0x1545f884150826 0x15f410b88630be6) (w 0x24c1a28517144e 0xd164f3864c842f 0x61236dc0690309 0x14623a1c069145e)) (q (w 0x754162451983ae 0x7f60e881fc858b 0x8e228ec1d70a39 0x74c11d423983a6) (w 0x8060e882008477 0xb0a163c1d5058d 0x75416042c383aa 0xb6e0ea82da8583))) (q (q (w 0x2223e0c39d12cd 0x72c11640838106 0x8b632b898c8113 0x18222a9c5210aa5) (w 0x19844c546098a4a 0xf4e1db83d290c7 0xfe21fdc3b907f5 0xee41fb43f98772)) (q (w 0x1556290855487ef 0x182a2abc5210aad 0x1494303460b8a4a 0xace0e682b28c0f) (w 0x7ba157c1cd055d 0x148c2cb41ef8392 0x164e29185928b2f 0x11d223cc3bb08f1)))) (q (q (q (w 0xeec23b44758776 0x8ae0e5822a88ef 0xf420f8c1c903e1 0xedc1e743d1876e) (w 0x144e0e78512879f 0x1452288c1cf0a21 0x13c44e84515839e 0x262e5028a4292cf)) (q (w 0x25e24c6c6591515 0x13ac5a1497989ee 0x279e32e8af493a3 0xac24dfc4f1137d) (w 0xee45a442b1839a 0x28762768a1c940b 0x1aaa1f8c3b907e1 0x13bc5a946ab8cc2))) (q (q (w 0x2a2e27e8b3c945f 0x2cb257ac4eb16f9 0x13c45ad4b2d8776 0x2d0e32e8bb0967b) (w 0x1d0a5a3c4eb168d 0x195451e474389fa 0x26662788998947b 0xa4e2c65b1389)) (q (w 0x19c4001466f8cde 0x199e33380028ce3 0xa334c6690005 0x1a840ee40038cd6) (w 0x1a8635181dc8cd7 0x772351c6a503b9 0x1aa40ee46a58d4e 0xb6636682d883bb))))) (q (q (q (q (w 0xefa353c6fd077d 0x1c2c1f543bf8e02 0x19363e5864c87d7 0xfaa16cc7bb05b1) (w 0x1e4434243eb8f5e 0x1a263ab86888d0b 0x1a4a348c7570d21 0x1ecc3ad46938df2)) (q (w 0x1b363d987068d53 0x1ada356c7b30d59 0x1ed438746b78f66 0x199e3da86668df3) (w 0x1a9a350c7b50d41 0x1ea43ae46a78f6a 0x1c063d487a08dfb 0x1a8a334c7a90cd1))) (q (q (w 0x1ea437f46a38f52 0x1ac63c486b08dff 0xa383c7890e49 0x1e2435240038f12) (w 0xefe3c483be8d4b 0x1c4a347c74b0d1d 0x1d2c395470b8e96 0x19be3a5866e8e1f)) (q (w 0x1ad2389c74b165d 0x1bac35e46b58dd6 0x1b0e37586c28d7b 0x19c2365c6eb0d95) (w 0x74400846718dd6 0x77e0ef801083a3 0x420ebc1d70021 0x74c00841c7838e)))) (q (q (q (w 0x7560ea801083a7 0x42375c8410021 0x222c008472590fe 0x1d2e44380108e57) (w 0x423abc81f0021 0x220c008475b911e 0x463ea80108ebb 0x79a004c00903cd)) (q (w 0x3c0f3400d801a 0x79e1de8512801f 0x1452288c3bd0a21 0x147c0f34513877a) (w 0x144628f851083cf 0x262a289c51f0a25 0x19544e5451589de 0x1c6627d87188f13))) (q (q (w 0x2a2a3c8c4f71655 0x194c57a47a1834a 0x1ebe27d8b8e8f53 0x1cba3d9c6531331) (w 0x2e6c45647b588ca 0x1f2e1e0843e8f77 0x3240ea83db0905 0x207e1f78be68fab)) (q (w 0x752420c12f175d 0xeaa43fc00d0012 0x3242f6488386ae 0x10842e648878906) (w 0x223e4c1861c9117 0x27b24c5c5a50ac5 0x1bb24ccc54b0a9a 0x1bdc1d649cb9326))))))) (q (q (q (q (q (q (w 0x1e3e3c785bc9517 0x225257ac3971085 0x1b22595c843072e 0x10045204b2f8cde) (w 0xd5c091833e9693 0x2d6e1fe8bbe96a7 0x1a6e21c869b0309 0x1f1a5bec1851085)) (q (w 0x229c4548b271566 0x3b40738670971f 0xd943394baf830e 0xf2c1e186fa9763) (w 0x25c61ac897097cf 0x15b25ddc4651775 0x272c1d74bf18a1a 0x27a64f483ac97e7))) (q (q (w 0x120a5fac50d17a1 0x14345934bf78186 0x8443394bf99566 0xfbc4fe889c97f7) (w 0x245204bfd87da 0x17ba5ffc00d001e 0x300e14f8c0188ca 0x2e42602c22713d9)) (q (w 0x2e4645388a90b16 0x27a2603c559166d 0x171c2e7858904de 0xe245f649e98ab2) (w 0x162c3c74bed93be 0x130c23284949813 0x303620b86469817 0x303e25183db1481)))) (q (q (q (w 0xfda608c5c71151 0x110a609c56f008a 0x11942634c1587fa 0xfc260cc121182f) (w 0xf042194c1b88e6 0x307e5c08636983b 0xeaa610c5890c65 0xfbc33e4c238dee)) (q (w 0xca45ff467d8b16 0x272c1d54c258646 0x309e2ec86369397 0x210a5abc2a916ad) (w 0xdcc3224c298306 0x19042c485b89857 0x154412389ec985b 0x16f431a89cd0a9e))) (q (q (w 0x30be3c587b70b72 0x30c621a803b0979 0x30ce1e583c307e1 0x187261ac7130ee1) (w 0x1e125fac5dd17ea 0x154a61bc5930e26 0x2c9a61cc6a10ede 0x17dc287822d0eea)) (q (w 0x26bc28788a48eeb 0x10ec453851d171e 0x22ac26189ad07da 0x2b5c5d38a408877) (w 0x162c5bf4c3b8982 0x20841be816e96ff 0x30fe2c889ec987b 0x31060a981511481))))) (q (q (q (q (w 0x227a621c58b0b71 0x19ec4204c4588da 0x311e09084c69083 0x1194624c3ed0985) (w 0x283c38e84990866 0x2fa2625c9ff136e 0x191a5f4c5f50bee 0xb9c30a4c4d85ce)) (q (w 0x314652e873e989f 0x171a629c0290945 0x260c62ac61d0a86 0x260c5fa4c578e7e) (w 0x2fd65cd89ff14ba 0x191a62bcc57096d 0xf4a627c641189e 0x153c00d86a70e12))) (q (q (w 0x1c7430e896b086a 0x113c4ff89b71306 0x218c4f884bc98b3 0x225c44c88430272) (w 0x316e1c78389072e 0xfbc05180630869 0x229c44c826f0f82 0x167c20e837d0b7a)) (q (w 0x19144108589084a 0x140c26684d317d6 0x264c38e89e30f16 0x1f06454844f136e) (w 0xeb262ec4150af9 0x171c13784631602 0x11242e34b018b92 0xfb42098c5698bf)))) (q (q (q (w 0x15b4122859698af 0x2fc2631c57318c3 0x278c4d24bf18b12 0x2c0423186f50fae) (w 0x156c2e384490b8e 0xdf41c0889917fe 0x2fac323861106a2 0x134c41084cd0b4a)) (q (w 0x31960d786aa934b 0x9545ff83771132 0x1734410855b04de 0x106c27283510b8e) (w 0x319e2d286410c86 0x191a634c7c508ed 0x2fd25bdc4cd16f6 0x2b43384bf597d2))) (q (q (w 0xfbc2b884bd0082 0xfc4618867098d7 0x31ac28885e3015e 0x1c143af8bf50b12) (w 0xf2c26684cf0e26 0x125428183c90786 0x1ddc38e89e30926 0x26dc5078a5d145a)) (q (w 0x22a422789ff16ea 0x2274430889b1146 0x2c521f8c89f08da 0x10ac2814b1587de) (w 0x28b44f18493096e 0x27fc5ba89b7141e 0x25ac00d83d297eb 0xd021e9c44f086a)))))) (q (q (q (q (q (w 0x77444b8351047e 0x17d42fd8aff0c8a 0x30c626688611146 0x144461884af0bb9) (w 0x1d7c1e983ef0966 0x153c35387130e12 0x16e42de85450aa2 0x113c267889b1146)) (q (w 0x27fc52e864d0cf6 0x264c3c589b70e3a 0x30c64f1850287a7 0x1874635c2130aa5) (w 0x1754637c99718db 0x318c4ff89830a1e 0x1a9c37f876f0f06 0x1ddc1f78b1508d6))) (q (q (w 0xaa444a4c6396ea 0x2fd2638c397112e 0xeac44c4c7388da 0x31de272864698eb) (w 0x69c410889906fa 0xfb425b4c798336 0x85c28b84650afa 0x31f623284a298f7)) (q (w 0x1e1a63fca251151 0x12441f84c818ce6 0x227445488ad07a6 0xf4c2c48c4e87a7) (w 0x31621e9c4cd0ba6 0x264c3e08bc70bea 0x22a4457889b1146 0x162404988a707de)))) (q (q (q (w 0xfc64558491115a 0x229c1a08225144d 0x316433d83ef0966 0x133c44d88a30c9a) (w 0x17d41a88b9b0a4e 0x2dec5f58647112e 0x22ac253849107e2 0x31fc26684cf07a6)) (q (w 0x22bc44e88ad1152 0xfc62d288ae87a7 0x17d4410837f0c85 0x2ffc44c861d035e) (w 0xa64149829b0a86 0x11443eb85cd0b8e 0x278c4c185030892 0x22bc4db89ff1622))) (q (q (w 0x2f1e45683f10967 0x158a62ccaed0a09 0xa4c5ff4c7b98f6 0xf4c5e3889c9907) (w 0x16946274bc79142 0x2c02643c5d3190b 0x1bdc4c1861d0a86 0xdf444c864d13fe)) (q (w 0x2fac32385f506a2 0x1334269882107e2 0x228445683d3178e 0x2c8c25e43d3915e) (w 0x140c2258c629603 0x318e0d983aa978f 0x15442df820d0c3d 0x322e2688a249913))))) (q (q (q (q (w 0x322c256842907a5 0x32365f688989917 0x26dc4f18bd51915 0x1e0c2c94c8b889e) (w 0x22bc2cc84b2991f 0x32462a18abc8967 0x12cc2fb861d0c66 0x2dd450f89ff1306)) (q (w 0x26dc4f185030892 0x84c2c781dc8967 0x1874319863705a2 0x11ac2fb8b0f0e26) (w 0x12cc4538b15178e 0x260c50f85030896 0x26dc4ff8b7513c6 0x22b4430889b1146))) (q (q (w 0x1ff2259cc8b1152 0x1f5c0dc81bd1666 0x654284844908a2 0x278c256842907a6) (w 0xf4a599c8ad136e 0x260c5994bc7832a 0x208432689ff0dee 0x22a425984d109a6)) (q (w 0x1c3c3af44b39916 0x173a599c1e708ee 0x324e44c8c8b8536 0xfc264ac0931155) (w 0x325e2c4848b0c66 0x140c05a844b18d2 0x28b450f89e30976 0xfbc58a8b75136e)))) (q (q (q (w 0x226c4518c95114e 0x112463d4c958922 0x26dc51689e30a06 0x12cc4558c9516ea) (w 0x315263dca251152 0x11242258c690916 0x278c25d8503016a 0x2dd44db8983145a)) (q (w 0x229c1f78b1513fe 0x228c2488c9518f6 0x22a425988ad1136 0x145c5ef4c55944a) (w 0x125c00b843898d3 0x85c4554c7b8796 0x79a64acbf508ca 0x326621c85730792))) (q (q (w 0x31ec331803b0082 0x112c3898a210ebe 0x1c744f184bb0a06 0x26dc5078a2d0eee) (w 0x229c1f789ff16ea 0x2fd42378467192a 0x226c4518c55113e 0x2bd2259c4b310c2)) (q (w 0x15f262ac5cd1582 0xb4c3044c958a2e 0x2f541e94c9b8c46 0x22a422789b713c6) (w 0x12cc26884ad0852 0x2f5664d861c87a7 0xfc264dc37d0769 0x112457543f189a2))))))))) (q (q (q (q (q (q (q (q (w 0x150c5e38509075a 0xdf42fa88990c3a 0xfc43238beb06a2 0x26dc37b898313c6) (w 0x10a41e9864d13fe 0x208426684ad115a 0x12cc26888af09a6 0x124c257896a87a7)) (q (w 0x5417881ee87e3 0x10dc29786230412 0xefc225854b07d6 0x2b4c44d88a30d62) (w 0xd9464642099306 0x152c168871303ba 0x2c3c30e86350426 0x82439484790bee))) (q (q (w 0x228c2c485a5115e 0x287c4c188611136 0x12244db871d16ea 0x283c24984970162) (w 0x158a1f5c3c913fe 0x19c2259c5270892 0x10dc219803f002e 0x124c05884b30d63)) (q (w 0x218444f83c9092e 0x18742a587051136 0x174c62788af0bee 0xfac104872908f2) (w 0x124c24b84890162 0x26dc50789830e3a 0x226c45183c913fe 0x227c26683d3115a)))) (q (q (q (w 0x84c30489968413 0x1e945ea855303b6 0x260c35387130ede 0xc4c0ee41db93fe) (w 0xeb41d782c906c6 0xa6c14c889917fe 0xd8e43088a304de 0x124c24b80b108f1)) (q (w 0x229c2b6842b07d7 0x22ac259c1e70126 0x31b458745538b12 0x1d7c39385530bee) (w 0x1a9c3898a210ede 0x112c2d288af09ae 0xf4c456889b1146 0x283c10485af113e))) (q (q (w 0x2dd43bb89ff1306 0x3a40738b2a8aa7 0x66c0d78b888c13 0x125c23886b095d7) (w 0x1d2437f83c30926 0x64a3a4c4dd0e8a 0x2cae0be8843028a 0x2c423c86b10e59)) (q (w 0x15b25e3c493092e 0x1cec28b88a71892 0x1ddc4ff898308ca 0xf0445588a116ea) (w 0x229c1f9856c8e77 0x125430486710126 0x1c143af81e70e76 0x2f1c1e183cb0e26))))) (q (q (q (q (w 0x218444d88a31156 0x1ddc4ff8a0f114a 0x16244db871d16ea 0xed45608b8c98db) (w 0xbfc1a883a11132 0x31b42fb8b0f0c6a 0x6542d288af09ae 0xf4c45685530a12)) (q (w 0x287c104889f099a 0x16244db89e316ea 0x1d7c39384b28aa7 0x228c22587131442) (w 0x12ce45585891136 0x31b622583c3178d 0x187444c86310759 0x17342a1826f0536))) (q (q (w 0x114428087d70b8e 0x260c32686f70892 0x260c6374c8d93fe 0x18c5954c6f93fe) (w 0x19c2595c0d9032a 0x325445383f30c12 0x1254595843507da 0x1424637862f0e76)) (q (w 0xfac41083cb191a 0x1d7c39384db03ce 0x1c1451081db0ede 0x133445186a70e26) (w 0x22ac4f188a50b5e 0x26dc38e8c6d1142 0x226c43089ff141e 0x1a9c3b78c6e83b7)))) (q (q (q (w 0x125c59584368c13 0x182422583c30a12 0x22bc26d85f71042 0x228c0ed85d3189e) (w 0xf4c45088ad1136 0x8242d7889f099a 0x278c38e89ff141e 0x2ffa0edc553136e)) (q (w 0xe041bf853f042a 0x191c1e085430b92 0x208445784930c3a 0x136426b8489091a) (w 0x283c4c1855303b6 0x227c26688ad13fe 0x32520edc209114a 0x103c26442098806))) (q (q (w 0x1f141f54553829a 0x1f1623282168e77 0x32764558c8d8926 0x18821b1c29306c5) (w 0x2902635c61d18d6 0xe4c11c4c9f8186 0x1774286857f049e 0x131c2648465081e)) (q (w 0x14245608843028a 0x32862e385c90892 0x16442de82470c69 0x14442ef82cb03ba) (w 0x18742a787130ebe 0x29742fb8b0f1912 0x2dd450f89ff1306 0x1872644c7c714ae)))))) (q (q (q (q (q (w 0x261a651c5b90c5e 0x32244558c9d0782 0x218444d88a30ace 0x329645289ff141e) (w 0xe94168824706d1 0x17dc5878635185e 0x7744e6822a86d3 0x2e3c2b783f3047e)) (q (w 0x162c2de836903ce 0x226c4518ca5114e 0x287c3bb899310c2 0x22a43e38a5716ea) (w 0x1ae437385450ebe 0x15442a786ff0e26 0x136c26b8ca30a86 0x27fc4c1889b1146))) (q (q (w 0x278c28487c714ae 0x30be454844f136e 0x9bc1d28c9b1131 0x2bac3a44c9b8b7a) (w 0x283c430889b1146 0x278c284871d13fe 0x13723a4c44f136e 0x2bac3a2c6ff0e8a)) (q (w 0x329644d88a31947 0x3292653c4650bd5 0x218444d874918da 0x142438e89ff141e) (w 0x22a422789b713c6 0x22b444f81db185e 0x3104264474987a6 0x2a1c43181fb1086)))) (q (q (q (w 0xfb45f6853f1132 0xf045958543086a 0x12545cd89970c3a 0x122424688210926) (w 0x278c284874909b2 0x26dc50789830e3a 0x76c454844f13fe 0xf4c45088ad113e)) (q (w 0x2dc23a41db899a 0x85a3a4c5df0bba 0x100c2be4c2f88f6 0x3282654c59b194b) (w 0x5345204ca18b36 0x32ae26184c908fa 0x328428e853907b6 0x150c1f2843307da))) (q (q (w 0x17dc304861d0896 0x297444d88a30ba6 0x278c38e89ff1306 0x328629385af136e) (w 0xf6c656c0fb0945 0x10140a48a410956 0x22ac23d84c3098e 0x76c26688ad1942)) (q (w 0x208426b83d31142 0x92c1d64ca189b6 0xc440ee83650c6a 0x114428087d71926) (w 0x324e43088a30892 0x10dc219803f07f5 0x1d24294850f195f 0x288438887271926))))) (q (q (q (q (w 0x15342a586ff0e26 0x2c3c2fb861d0a86 0x193437b889b1146 0x287c4ff898314ba) (w 0x135c4db871d16ea 0x1c4620c809e8a53 0x36c01187fd0372 0x1ac06c86710946)) (q (w 0x1c140c2818300c6 0x228c224844b0a02 0x208426b88611136 0x1ff2649c01309b6) (w 0x10cc0d083c1195a 0x1e843eb8c930a12 0x14c0a488431482 0x131c1f68121028a))) (q (q (w 0x2084266847b0986 0x14a44544c9389b6 0x228c225844f0c12 0x18262fb84d71136) (w 0x22b465085291149 0x278c64988ab0922 0x19344d989b70e3a 0x14a61e988a103b6)) (q (w 0x162c37383690b79 0x8b42a78c890dfe 0x182428485291152 0x324c45585f70c3a) (w 0x226c45184db09ae 0xf4c45088ad10c2 0x26cc4c981db0922 0x287c4ff89830c9a)))) (q (q (q (w 0x26dc4f1871d16ea 0x32121b4c7c714ae 0xda44578529899a 0x153c65146098ba6) (w 0x226c451861d0dcf 0x278c28489ff1306 0x1b9c2dc4c89936e 0x228c6448be90b12)) (q (w 0x1f1c52b84cd1136 0x26dc4f1844f0a12 0xbfc2c48c9a8dcf 0x136453c8c4f1042) (w 0x113c28481950dce 0x22b42e986091152 0x278c4ff8983099a 0x22bc3e38a57136e))) (q (q (w 0x1742304c3d306d2 0x2f542a185a506c6 0x228c3a287130f4a 0x27a1b1c8af1136) (w 0x128c25580230372 0x60c03180d90832 0x5145208843030a 0xd8c26c88210292)) (q (w 0x114428088a90fae 0x22b4224844b089e 0x131c26180530242 0x2284455847b099a) (w 0x40c07d8b6886c7 0xf0425186e794d6 0x14c1b185090866 0x11ec26184c707da))))))) (q (q (q (q (q (q (w 0x278c1b486091156 0x1bdc4d989830e3a 0x133432689ff136e 0x76e1e988a103b6) (w 0xed21b1c55b1905 0xda61a888990536 0x17dc31b8b3b05fe 0x32144574609961e)) (q (w 0x140c22887d70c12 0x260c50f89e3032a 0x27fc5ba89b71622 0x76c51288a9115a) (w 0x2bac4104a6b8ba6 0x18244578a7989c6 0x65428184510fae 0x2c444c18a1f13c6))) (q (q (w 0x29ac4ff8b75136e 0x22a41e988a1115a 0x822304c1db144a 0xf0464e42098126) (w 0x22ac10488a094d7 0xb443394209914a 0x187410987730b1e 0x265c63786330c6e)) (q (w 0x2dd450f89ff1306 0x188c18988989677 0x171c2e685430536 0x10ac2b6858f03ba) (w 0x1d7c39381e707d6 0x180425987131442 0x8244538b3b0c06 0x22b4430889b1146)))) (q (q (q (w 0x2894454889f07a6 0x27fc4c18a0f0c12 0x112c2248b750eee 0x278c28184510fae) (w 0xda2104c1db136e 0x265c31b82ff0742 0xda60ca8b75143e 0xf241b486010e75)) (q (w 0x22b444d88a30412 0x2894454889f07a6 0x27fc5078b110c12 0x140c22887d70896) (w 0x8260ed89b713c6 0x322c5608af5150d 0x265c30e85430b9e 0x319a304c9ff1306))) (q (q (w 0x2c4445286090bea 0x140c22887d70892 0x22a445789b713c6 0x312421c4af5944a) (w 0x119457588211656 0x2bd41e48493092e 0x1c744ff8a0f1622 0x8244578a79136e)) (q (w 0x2284456889f1622 0x303a104c1db07a6 0x131c20280c50dce 0x12c04f4af58986) (w 0x1b9c08b8adf0846 0x2bd459b85330946 0x11ec0ca8aed0ffa 0x2bd410b851895eb))))) (q (q (q (q (w 0x22ac23d85eb0bde 0x2c441b485f50bee 0x26dc4f185030892 0xd44589882086d3) (w 0x190c27185430536 0x2a744ec8c550b9a 0x29e46434af58b32 0x2c4e31d85c694f3)) (q (w 0x2bd42f58c670a31 0x22ac23d86090bea 0x1f5c1b488af14f2 0x278c281844908a2) (w 0x289445489b71622 0x228410481db115a 0x277428241db87a6 0x24c64a42098c6e))) (q (q (w 0x51403b819286d3 0x1ff441087d701ee 0x65457681af036a 0xf4e4ef88991086) (w 0x6540cd8c3d1131 0x1412304c50910c6 0xd5c6324a799796 0x2cae03586fa95eb)) (q (w 0x165259dc4151929 0x83416986730f0e 0x16fc11686230496 0x1d4c3a88a571306) (w 0x2da62a285031686 0x2262369c6d30305 0x1bb41d74bcb870e 0x3ec07a8a40981f)))) (q (q (q (w 0x13240638484987b 0x9dc1898788890b 0x31561ac89769893 0x124a632c3c90925) (w 0x9dc1d44c6f88ca 0x180c3008c3f0626 0x1782641c6390c6e 0x1322643c4c708ca)) (q (w 0x2a6c1d54c8987da 0x166c2e64a9b932e 0x1bdc1d6826f1937 0x32765c483590c9a) (w 0x1b8426d89e31451 0x4840a2833f1042 0xe5c44a82a915f2 0x210c64e8449171a))) (q (q (w 0x210c5d988ab115e 0x2ece4f185089453 0x22a464ec44f1339 0x2be2514ca291943) (w 0x2be642183d31882 0x18c0c980f7193d 0x13241f6840f086a 0x20843fe8145098e)) (q (w 0x3de0ca81af0366 0x2be45144b899712 0x6bc27088209453 0x133458889df1132) (w 0x327e210857c95f3 0x18aa514caf91451 0xeac31b82ff0bea 0x1d643a786f7143e)))))) (q (q (q (q (q (w 0x27a64f484490a0e 0x328e35186b90111 0x1041068301047e 0xcf419f83ab075a) (w 0x2dd432686dd0dee 0xe5c44b88950552 0x277c44c8b8d0726 0x210c45588611146)) (q (w 0x2f5a658c8af0ace 0x76c6588bd795da 0x27a62ac89e89963 0x227a659c99b0a0d) (w 0x1322514ca291962 0x9541c181450826 0x191c2e385c90c26 0xe4c2cc8a9d0ab2))) (q (q (w 0x210c4ef8ca11963 0x16646524cb583b6 0x146c4db89e316ca 0x3da652c8a1196a) (w 0x32c4454844f068a 0x76c42189df1132 0x2bac5bc823881ef 0x15f42bf840f04a2)) (q (w 0x2e221a2c5990c8e 0x1c6c1a288a9089e 0x329407b851b0f8e 0x28a426f88a11086) (w 0x104c52740f79142 0xbc62081fd0992 0x156429c853b072e 0x28a661a8554868b)))) (q (q (q (w 0x2de60ed83451941 0xaa419f8c190bc5 0xe4c1cb8897112a 0x15b25c4c843171a) (w 0xfb42ee8c198c5e 0x51426384c908ca 0x2e2261ac4db1042 0x27fc5ba8a5d0dba)) (q (w 0x2de4650c8a50a1e 0x22bc45388431142 0x329624d84c496f3 0xd7c28389dd0c71) (w 0x2de445549dd89b6 0x32825bcc0f70a3a 0x76c22788a9068a 0x32c645788a71086))) (q (q (w 0x175c0f483a505e9 0x14ec31a8899112a 0x2e341c683971712 0x16e42de85431086) (w 0x297436e8a1f14ae 0x27fc5ba87c70cea 0xd1445388a90b16 0x32c4457884303b6)) (q (w 0x2de445788a71942 0x3dc28e88a11156 0x2de601781fc868b 0x14ec29c8397149e) (w 0x16943204b898ab2 0x32c62ef85f51943 0x2ab2638c39318e1 0x131c264846507da))))) (q (q (q (q (w 0x29746388cb0955b 0x2e24452850f13fe 0x229c224844f1152 0x2de429c4b8983b6) (w 0x2e244ce4b798a76 0x2c0a5c4c51d1156 0x132423285e10bea 0xf4c6388c41098e)) (q (w 0x22ac4ff8a5d1086 0x228442183451712 0x301c45440f781ee 0x3da1a2c449089e) (w 0xf7207bc8a115f2 0x14ec0178a4108fa 0x104c2e34af98a72 0x103c57c85751713))) (q (q (w 0x15d62ac84c70992 0x2be62cd84630b8d 0x15d409087a10fae 0x15d60ed84290ab2) (w 0x302a658c4650985 0x129444f8bed0806 0x142444c81a10ffa 0x15d4454844f10c6)) (q (w 0x278c4ff8a0f03b6 0x39c24c4575936e 0x166c2be4c0b88e2 0x11a42258b2a996b) (w 0x302c24984330872 0x32a2595c3c918f6 0x5f42844cb78a36 0x1c6c1e48c4b086e)))) (q (q (q (w 0x113c4db89e30f8e 0x1ff40d085089897 0x113c625889f094a 0x15d44528cb71152) (w 0x3dc0ed89b713c6 0x14411c45759142 0x32e626b85029897 0x156459bc41b166d)) (q (w 0xd346254cbb83b6 0x31fc65d8cb6869b 0x15d64508575099a 0x191a242c4850985) (w 0x191a625c5a114b2 0x20841be8c7f8b3e 0x218c28488990336 0x32de22789b713c6))) (q (q (w 0x2c943ac8a8b1131 0x9542248bff0a12 0x184c63c835104de 0x156432385c90b8e) (w 0x161a545c599153a 0xd362648c4b069a 0x28a265dc3590755 0x5242634cbd8422)) (q (w 0x1014520847d197f 0x2c4426d88211956 0x156429c83db115e 0xeb2655c1db0a3a) (w 0x6846554cc186b2 0x15645e684a50ffa 0x32ae28e81db0852 0x264c3c58bd10b71)))))))) (q (q (q (q (q (q (q (w 0x10a40d087fd094a 0x32745e8c44f03b6 0x147465588a90b16 0x177a655c8af114e) (w 0x19cc11585ff054a 0x330e43088a30d7a 0x1c1426b85fd0c65 0x16f411f85491986)) (q (w 0xfcc5a7856f0b72 0x22a45c7844f0b16 0x1e2c287889b1146 0x27fc52e89930f6e) (w 0x15264538b750eee 0xf242158c190e91 0x28843b887270e66 0x2c4422584d70e26))) (q (q (w 0x264c3a6850f0a12 0x1ddc4ff8a5d15a6 0x2fb424b473396ea 0x2264252889f0792) (w 0x1ccc0d081a70ffa 0x26dc39b85490b5e 0x228c4578cab114a 0x22ac0ed86191136)) (q (w 0x15d445380f71142 0x1cdc38e8b2a8e67 0x130c2d28b888e93 0x156429c8bcd0936) (w 0x30661be86469657 0x2f4444c88210b12 0x113c28488630336 0x150c3128c2c97a3)))) (q (q (q (w 0x184c18d862a985b 0x22a44cd8bd08637 0x2cae0ed84291656 0x740f7866f0d65) (w 0x1ebc24b83f30416 0x1d2429585311816 0x218444d88a30792 0x1c123a4c7370a1e)) (q (w 0x177422586710912 0x2c4406e80db00d6 0x1a7c0c285f50a12 0x226c451864118f2) (w 0x19e44c9874d10c2 0x2f464ff8a5d136e 0x2f440d085a516c9 0x129455687fd0242))) (q (q (w 0x29743bb8749113e 0x27fc5ba874d15a6 0x22942878993136e 0x22ac0ed87331656) (w 0x229c28e80f71142 0xd145d447338aea 0x227a1a2c4cd03b6 0x6843a487fd094a)) (q (w 0x26dc4ff8b1115a6 0x22ac0ed8345114a 0x15d439984cd114e 0x100c5a540f781ee) (w 0x184c1b78644868b 0x1cce2da86388aeb 0x19ac115c6b70455 0x27fc52e85dc8d6f))))) (q (q (q (q (w 0x17d42cf86408e93 0x191a595cc710bc2 0x2d962d08b4b8702 0x16fa5d4c61317fd) (w 0x38c44a497192e2 0x38e18e832d0ffa 0x113c2c585d50cc9 0x2c541f788a9171e)) (q (w 0x229c45580f709a2 0xf1402086fa8ccb 0x143c2958573079a 0x27443328559114a) (w 0x11cc5da8ad30eee 0x26dc4ff8b7508d6 0x218444d88a3162a 0x229c1f788ab03b6))) (q (q (w 0x19962a180f709a2 0x2f461bf838117fd 0x2c0411484730ce1 0x133c5bd8705112e) (w 0x15cc430889b1146 0x3072605c56d0b12 0x22a42e385390892 0x306e2358c1a983b)) (q (w 0x22643eb84631915 0x1ff43d481b30362 0x22a444f8559094a 0x22ac0ed8a2518e6) (w 0x30a263cc0f709a2 0x1aaa082c0d9020a 0x2f443224c2986b2 0x32ae26684d31042)))) (q (q (q (w 0x13342698b651041 0x20845e8864896cb 0x16e426684d30b12 0x22a43c5844f144a) (w 0x18942ac855d1326 0x31e445780f70a86 0x133465b4cc383b6 0x106c5454cb7944a)) (q (w 0x76c65b88a913b2 0x2a2e63c88af1986 0x112422789d91151 0x1ff4576899c996f) (w 0x331665b81db094a 0x3c41e1813d0df5 0x125424984bd015a 0x178c3cd8737176a))) (q (q (w 0x11b4639850d099e 0x225c662889f179a 0xe5c6388393112a 0x226c4518a8b1086) (w 0x22ac07b842910c2 0x331e6618c79115e 0x2ffc4b585ab1839 0xc6c29c8bcf0782)) (q (w 0x330c63c88af03b6 0x173a60ec9b70e3a 0x10cc4548cc98892 0x2de41e0821512d6) (w 0x1c7460e85390a76 0x330c663851d136e 0x178c3cb8b74983b 0x227c5e6846d0a1a)))))) (q (q (q (q (q (w 0x2a2c4218c71198a 0x10a460e83ef114e 0x31e445788ab01ee 0x6cc5ac4a8b9986) (w 0x1f5c2cd87fd0b9a 0x227c2248451094a 0x289463985031152 0x1d340ed84d10f52)) (q (w 0x2d6645580f71326 0x167c3fe8beb18b1 0x3dc4c9874d094a 0x76c5ac88af0c4a) (w 0x31962368c64983b 0xf341e28c0b18b1 0xfbc28788af0a56 0x150c60e88a70cca))) (q (q (w 0x2b4c5da89930e9a 0x2dd43bb89ff14ba 0x319444f84a50ffa 0x2a2c45289b70e6e) (w 0x19960ed88ab01ee 0x133444c8c191041 0x142428181b30352 0x2d64457859f196e)) (q (w 0x12943fe89930e9a 0x26dc39b8c65113e 0x22ac07b8a8b114a 0x17425acc66503b6) (w 0x112444c87d70536 0x140c0d98c198362 0x1d3426885490f52 0x227c25287fd1326)))) (q (q (q (w 0x76c4db873718ca 0x143c2b685890cca 0x22944558b750eee 0x2d6445383ef1516) (w 0x2bbc44f454981ee 0x22944db873718ca 0x76c45580f71516 0xf341e28c0a8ccb)) (q (w 0x302a60ec50f07de 0x10e4298844b0032 0x22bc3328c1d0866 0x229c1f7850f0a92) (w 0x2b4c52e877716b2 0x27fc5ba871d176a 0x3dc54588a5136e 0x126c10b40f79156))) (q (q (w 0x15264c38517179a 0x2b04332c4490b99 0x17ca545c5050a06 0x2cec5b54b598902) (w 0x137c5b54c1d8126 0x2d0a632c09318b3 0x27a2638c44f0b16 0x113c62d4c7386b2)) (q (w 0x22a42ac851898b7 0x150c3128c710bd6 0x105c2614c71914e 0x32de23d8c798842) (w 0x20843c98aeb1765 0x22a45e8844f185a 0x1ea23c9c5590aba 0x2bae25287fd15da))))) (q (q (q (q (w 0x85c07b4bb383b6 0x3262616cbf508ca 0x1c4c020803b0ebe 0x31ec4e8844b165a) (w 0x1cdc5da87770a06 0x26dc5ba874d0e3a 0x30b445383ef1326 0x2ecc44f8bf508ce)) (q (w 0x218444d88a309a2 0x22a25d9c0f70ba6 0x31c42818ba51832 0x1c746498a251622) (w 0x264c4db874d0cf2 0x129465b82170ffa 0x2ecc45081db08f6 0x14342be4bf581ee))) (q (q (w 0x124c39a89a70a56 0x100c64a88a50792 0x228410b809308ca 0x30662278c428127) (w 0x14641e48c6f0bd5 0x22a42ac8c43914a 0x26dc3c587371832 0x189404988a71326)) (q (w 0x3dc5d981db0a86 0x2f1a049cbf5113e 0x289438e873709ae 0x31c622783c9136e) (w 0x22941e487c91919 0x227c07b84290a92 0x32f23e4c09317ea 0x31c465c85bd18da)))) (q (q (q (w 0x1d34227858b1832 0x1cdc38e89930f16 0x31e45c44c6d936e 0x3bc1e94b898986) (w 0xc7c196889503fa 0x17943fe84950c56 0x14fc5c48aed08ca 0x32e42668bc70782)) (q (w 0x218444d85030a12 0x124a18fc8a10ba6 0x15b426b842b192e 0x11242e385890966) (w 0x22945e6850d063e 0x22bc44f85d30852 0x32e45e3431f914e 0x1edc55e86328857))) (q (q (w 0x1cea259c4491326 0x10ac22584b309ae 0x124c23285eb0bea 0xc7c29383c90a32) (w 0x1cdc3bb8c6d1152 0x2dd43a687b70e3a 0x1f244538993136e 0x2ecc5fa889f0126)) (q (w 0x218444d88a3115e 0x76c07b85d30c32 0x167c5ed87fc8127 0x3dc04981db094a) (w 0x14344d3852a863f 0x32424985ed0e6a 0x229423284830792 0x18342a18c1d042e))))))) (q (q (q (q (q (w 0x1cdc1f8442b913e 0xf244db8c2d0e3a 0x12b42158549114a 0x10a407b81db0126) (w 0x22a21f8c31f113e 0x30b41f884cd153a 0x3dc04981db0c1a 0x228218fc31f113e)) (q (w 0x24c0ed831f18ca 0x32ac512431f81ee 0x18342ac855d1152 0xfc607b809303b6) (w 0x18345128c671151 0x10ae07b809303b6 0x1f041a88b511131 0x32ac4d286450652))) (q (q (w 0x18ac17f842b099a 0x24c0ed860d07e2 0xfc64c986ed01ee 0x78c4548c5b0581) (w 0x2fac57f8cab0b4a 0x17b4232847f162a 0x18341f885190bd6 0xfbc07b809303b6)) (q (w 0x310a259c31f114e 0x1cdc259889f07e2 0x24c0ed860d136e 0x31621f8c31f01ee) (w 0x300c24a44b3996e 0x1bb43678a1505ee 0x1ff444a81b30756 0x226419680e3063a)))) (q (q (q (w 0xbfc1718c2517fe 0xd4412d87930c56 0x10ac2668b6b0c8a 0x2284259889f0c1a) (w 0x76c07b809307e2 0xf243da85ea81c7 0x227c07188a50a32 0xc7c1f888a10966)) (q (w 0x76c07b80930c1a 0x38e20d85cc8127 0x2e7207bc05f0139 0x169c32141db834e) (w 0xc7e44385ea863b 0x1ff422181a1176d 0x1f2a1f8c4a507fe 0x2c5c249842b87da))) (q (q (w 0x13411c454988da 0x1e4e64f84848e77 0x1cdc28184490a91 0x227c4c989b70e9a) (w 0x1ed62708b668a93 0x132c090818f16f9 0x26cc50a849308ca 0x18c28287590e9a)) (q (w 0x277c3da8484831f 0xf040c7873d1132 0x24c44e843f0886 0xf5429c418f913e) (w 0x227457585488f6b 0xff40c745498126 0x11243e0c093113a 0x2bbc4c9874d0a06))))) (w 0x22ac45785491142 0xa93 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(21,118211594215559),(65,113810124980367),(68,1342130966025822218),(70,932350685579051038),(73,95666102321231),(113,132506990649520),(123,53199119357155448965939336),(130,708166688986333843892734263322),(163,707150362641645626),(165,1134987379708313724),(174,981886983952629915),(175,117661569892447),(199,4908885406506117343895755479040092),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,102816014671905),(238,14905419600110310195234),(239,99515601338502),(243,194621209362531),(247,1324087979945549830),(248,1324114368224616454),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(260,38690238436155800974491680),(267,133606435078318),(277,1751932143837470730),(278,1693419988130340967),(283,8966176068551625236614),(284,837765199746654346),(285,1053944578930204810),(343,11289668611578937106450),(344,282280554095039643588122443794),(345,11289920815357093109778),(352,837769598330101906),(353,1089973376620331187),(354,1089973376486105234),(355,1089973376620322962),(364,126034796609696959604080660),(365,837771247731761298),(397,1139547610493149365),(398,1139544862318100653),(399,1099011914909565142),(407,1116998273120780461),(418,139103993348315),(422,76473229078274415552708782),(423,1121528814205984976),(433,72846377854950238275879057),(436,1094503917571096750),(479,1805998431794692162),(487,12027664488512367419398),(488,12027736546106405347334),(489,986383984965722142),(501,846853145309238580850876645446),(504,616565171889058550592509714465),(507,1486237360290619402),(508,1486246156383641610),(509,1486246157188947978),(533,114363101438023),(541,2765621837830279283924554691233563019112849502),(570,12470404365078758055954),(571,12470512451469814947858),(572,12470512453668838203410),(578,1089992070801309898),(592,7933050325029493072014),(601,1139547611231641815),(628,827018908498869183998549639238),(645,1715941832947007520),(648,194620672491619),(649,194621209395299),(650,14362468447),(652,15705358563),(653,16242229475),(654,16242262243),(660,1139547061408899165),(676,76171514204237121289175132),(681,1058466873409249419),(682,13282196222757367775272),(683,13282196226605859799080),(689,1117025214578606288),(698,1139547609687875765),(713,1639371844329750572),(714,1639378441399517228),(715,1639378441600868396),(771,13724918087124272185396),(772,58491163808912233521369104454070698015),(773,13724936103172250435636),(806,28992077918),(817,14351864145614343323654),(818,132506990280785),(819,14499438098204019736582),(820,14647012050793696149510),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,3449143),(827,3023169),(828,3514655),(829,3547451),(830,21270183513565901537836806884918157372),(834,3481873),(836,3514649),(839,3318043),(840,3514653),(841,3547421),(842,3383583),(845,232756606401022273084432007182),(846,11548112178695171801122),(847,4722789838828884672534),(848,14499591230488700059682),(849,14647165183078376472610),(850,14794739135668052885538),(851,1769969634775728194),(852,3187043),(853,3468402252761268617248),(854,3186983),(856,67963555842068352477073370509482319890),(858,3350823),(859,247605539200120032794440384522),(862,3350827),(865,3350833),(866,3186995),(869,3350835),(870,3187015),(871,3383607),(873,316941063208379509286795165718),(875,3547447),(877,86441664446133808216096785),(878,3416379),(879,3039547),(881,2596381189803045151770248386699281),(883,968369587530842145),(885,711649014735487006),(891,3547457),(892,3219787),(893,247613397955916365074981273606),(894,3252579),(895,1787984033285210178),(896,3252597),(897,9334903777290224918555),(898,1837523629186285634),(899,3285329),(901,3318091),(902,3187019),(903,3318099),(904,7674759853358191853704),(905,1824012830304174146),(907,3383631),(908,10551929453568162258970),(909,3481935),(910,3514703),(914,1035908187906162790),(915,3187027),(917,1089951383434608754),(919,576512435189071942),(921,940873120095311652825176965169),(923,3514711),(925,837765199746654351),(926,932340789974409249),(929,24181431293125797785845777),(930,307039356319764441765111152668),(932,4722888963654916227154),(933,1080944184179867760),(938,11677417526),(939,702641815480746012),(941,1116972981198831736),(942,1053922586415644778),(945,3383655),(947,1589841045327085672),(948,594280738511653838059383537734),(954,37783396492999086157127754),(955,3416427),(957,264948790558054204299589312554),(964,11806479192865622130736),(966,936862532081139847),(967,4722875449007474868272),(968,27808651491856696322809878),(969,8929282601847367581898),(970,1860050425496748114),(971,3416435),(972,35063092006408789468790858),(976,576504185093308433),(980,8389353504),(982,3088737),(983,576508585757302815),(984,1117025214578606287),(985,562999986569347103),(986,1044962122311327951),(988,1715923140913807430),(989,74962256289185969814274142),(991,96721149902591346377883680),(992,599229175598891261934774763612),(993,104575551798932479471476767),(994,133606434783315),(995,28455207006),(1002,8523377662784412475530),(1021,684627416971264024),(1039,826976288808761382545797021775),(1056,15975443367817631907869),(1073,193519415730207),(1075,819735405792378934),(1077,837749804301860922),(1079,864771402066083904),(1081,927821796849270862),(1083,963869287847886934),(1085,981864992377716826),(1087,810746350761476242),(1089,96718788228419618752167965),(1093,132505983910064),(1095,1896085819988279400),(1097,1135006073687965820),(1203,1288059732078305294),(1204,1504246261309063238),(1205,1504264403250921542),(1206,196819561537603),(1207,196819561537571),(1208,2596457948433226846538286995210272),(1209,2629919),(1210,11843233051280771596310),(1211,4722789856972772868128),(1212,10551947470165694996502),(1213,708176663915671796788658446358),(1214,139103993290962),(1215,113813010653326),(1216,113813010899089),(1217,3449209),(1218,3088705),(1219,1094503917638443206),(1220,38690090862203210492739616),(1221,1139547061341700304),(1222,1693419988129865753),(1223,8486484160886587252763),(1224,1292603468108398624),(1225,27717009502),(1226,3088695),(1227,576527280542302264),(1228,2454431560583631633385445453561890),(1229,23690477662),(1230,70375053066272),(1231,3383611),(1232,316941063208289452138929848346),(1233,1080950781651853342),(1234,5132051341429269123312427354267739),(1235,3481959),(1236,1914086473058533414),(1237,576527279736995896),(1238,1058466873409683663),(1239,1117024664487215302),(1240,113813078196366),(1241,3547423),(1242,1080983767806247005),(1243,28723642462),(1244,86441553801716306798895135),(1245,8855139778499468304443),(1246,86441664500191847218667534),(1247,10551947473466041819150),(1248,13893157006),(1249,14631026783),(1250,15200662103973998108704),(1251,1094477525801844870),(1252,11437526296992653131814),(1253,4722789856972772933664),(1254,14020088512500382261301),(1255,1085493968060866694),(1256,1558314196654440474),(1257,139104596893867),(1258,2629947),(1259,37781330205429911647502367),(1260,1139543212648366288),(1261,1139547611231568050),(1262,316950432973840409806546141213),(1263,1581086),(1264,963850593868234838),(1265,3514721),(1266,2892097),(1267,1585329197549879313),(1268,41377110001486974984885928550029819936),(1269,119861130018911),(1270,247613397955916374972330999842),(1271,3383643),(1272,2892123),(1273,2842939),(1274,2580767),(1275,105565599572026),(1276,1134995627320746113),(1277,119859653386330),(1278,1040449725382910154),(1279,28186771550),(1280,120960977592474),(1281,139102919450778),(1282,32039412249651836778266630),(1283,132506990280849),(1284,4464634519132641361952),(1285,2629943),(1286,1414228693312036890),(1287,3449175),(1288,2810143),(1289,28412966809682179250143254),(1290,3383639),(1291,2547999),(1292,2810191),(1293,9150548936445525671993),(1294,4722758340022389440534),(1295,3416445),(1296,1747451636638875714),(1297,1139547611231699122),(1298,576522881019379791),(1299,1094504467595583658),(1300,297137347494842347175432175656),(1301,2892111),(1302,3416411),(1303,4722726814275510779936),(1304,9187528005075795230806),(1305,139104395854000),(1306,16644571265),(1307,1085494517078286505),(1308,990912328639307915),(1309,1134992872366907451),(1310,4612109392529710120989),(1311,13208413754460270542886),(1312,95667310641286),(1313,14362591327),(1314,8633787858466026315806),(1315,8929278060856559296542),(1316,8929278060856559296607),(1317,711649014735487071),(1318,1058470171138973869),(1319,132505111175335),(1320,9150670557827942449320),(1321,8486340030308973068315),(1322,4722789838828884639758),(1323,3481969),(1324,129206173802669),(1325,1040445877024571527),(1326,3449203),(1327,3383667),(1328,968388282986643591),(1329,3039601),(1330,3039543),(1331,968387732895285383),(1332,15200693644017011580984),(1333,103371828443077428936163415),(1334,113812742193233),(1335,1445688469694595098),(1336,235228254685759019721720832026),(1337,16616688732438838669006218255830958086),(1338,2028404384168011861222355525255174),(1339,13873000952519625441336),(1340,38689094629932990963384342),(1341,9298275992726473170974),(1342,132506990542897),(1343,13651153631026661179442),(1344,8486466158039661658246),(1345,1116976274834137143),(1346,1445688469694529562),(1347,864791195691196473),(1348,14020088509750730776605),(1349,871582634145186394437883494431),(1350,129207784136843),(1351,1058466322848465038),(1352,129207784038539),(1353,1139543212648317098),(1354,13825720415),(1355,129206240657503),(1356,139104060407925),(1357,6490997537324055928356929943306272),(1358,1139544862318485724),(1359,2332712332674627857776404397793306),(1360,86871619919896),(1361,7084261359569871495198),(1362,13651108582383788974135),(1363,139102919475402),(1364,1445686270402904086),(1365,316932297315487608762469187606),(1366,7505387898412236316570225952514146),(1367,11678236767),(1368,128653464518751),(1369,3481963),(1370,139104060407989),(1371,11585073225236054728730),(1372,13355960682153647882282),(1373,1950091627960090666),(1375,132506722107441),(1376,1085464828652560415),(1377,247615211787421710526913724426),(1378,1058466323049865370),(1379,114852675792884724251983932),(1380,2596428236361126785955893902704710),(1381,9150449786876590481433),(1382,12886204480),(1383,1094495120404332698),(1384,111225898334040836727767088),(1385,3449191),(1386,1040449725315760270),(1387,114363102093451),(1388,12885680192),(1389,7084252354570109820987),(1390,12885426206),(1391,14698561690),(1392,968389382498336903),(1393,7084401006900636123292),(1394,8634112159971199967296),(1395,1914089222441615402),(1396,138555110105277),(1398,11677212697),(1399,9187446918293343682652),(1400,13825851487),(1401,16913006721),(1402,3468402252761201508381),(1403,3023201),(1404,132506923630737),(1405,139103993290906),(1406,1058466322915647686),(1408,503678057627796674783938580335646133010491),(1409,139104597278923),(1410,38689094629902750971019286),(1411,1117010919182352567),(1412,4722789871818260496410),(1413,2842911),(1414,2535533952831065964220534805897230),(1415,4722929499351238295608),(1416,70375053164576),(1417,9335156015712461103312),(1418,38689574254288856049926223),(1419,68725584314442),(1420,1099011915513651410),(1421,1292566082363932698),(1422,1139544860908822701),(1423,232749654376493142173167042574),(1424,316950432457322560296885420061),(1425,7505387856700126030729720984199195),(1426,1085497268139204777),(1427,13356005721448725102666),(1428,1121528813870252208),(1429,916152102300232630950345728082),(1430,247615514129579594972783525894),(1431,11326598117525976858630),(1432,4722875449008146071632),(1433,34458149440711615975153682),(1434,856686849419560108616812060701),(1435,16175136989),(1436,23287824478),(1437,1094504467595583709),(1438,4722726788434101485590),(1439,86441664356061815668711446),(1440,1040449725517127830),(1441,4169450606599028310096),(1442,1562819445750726688),(1443,4722780864068645552154),(1444,932356734974050438),(1445,1139540462862180509),(1446,139103993348303),(1447,13577380161132188983369),(1449,11584848044704326213661),(1450,1292563883072307222),(1451,2332709854981049872613224501952534),(1452,1094498968963268755),(1453,1035948325181456591),(1454,13577380161132188991567),(1455,576512435457097757),(1456,28412966809694823701012506),(1457,12987084340326176464928),(1458,9335110942878587396187),(1460,174245177351906528020343124732747532861474),(1461,1139547611231781084),(1462,1058472370632261839),(1463,576512435188973590),(1464,38689094625413994817773590),(1465,1873567820039290912),(1466,27918336094),(1467,576529478088654877),(1468,8560329705972183711912),(1469,9335115453625107456091),(1470,86444616281004057234194446),(1471,38690238436166247341867068),(1472,25569525854),(1473,4722929496601989464156),(1474,15200693646216236204092),(1475,11677212689),(1477,100616991907901),(1478,95665900724254),(1479,594281947437473454887581499466),(1480,594281947437473454887313047612),(1481,968389932321726666),(1482,4722789854223926706202),(1483,4722789853673566847002),(1484,4722911482203815600222),(1485,72544035462848368903880798),(1487,4722789852024635015190),(1488,113813011087441),(1489,113813010128967),(1490,576512435524476953),(1491,114363102478471),(1492,9335174032306101125288),(1493,114907555807324),(1494,968389382498762887),(1495,67962582286409492337299852447543574538),(1496,1012672734756945604285477224482),(1498,3514715),(1499,932340790109265950),(1500,11437373169657520209951),(1501,134156726853715),(1502,95668115349537),(1503,1035945575999725770),(1504,95668115996705),(1505,307044495029306091031178526772),(1506,62476312257366017395436925937101897794),(1507,3813882065134348640283093646355903765662941218),(1508,13208413754460270772294),(1509,12550783040),(1510,1044962122311319758),(1511,1121523315976364201),(1512,1139514621251879069),(1513,1040455772629418119),(1514,931043344366755122988932989012),(1515,136903627489313),(1516,11678122017),(1518,133604756594787),(1519,1135043461848514770),(1520,14631157855),(1521,108207716328588271648784454),(1522,7674777890848391045153),(1523,2028456387322359815825276063072266),(1524,8707854090374562619507),(1526,106114549735447),(1527,12322934004626561294410),(1528,1630433372470599754),(1529,4722789856972504432672),(1531,119861130453143),(1532,15680754848495592890442),(1533,123616539322239865447612450),(1534,69823399119540917132550219),(1535,98967724851368),(1536,134156727500883),(1537,134156726722611),(1538,17780452892579304667063722362439794722),(1539,1121528813870358736),(1540,38690238422652149052342320),(1541,276899940508884174517193856664947793233092460054904838),(1542,139102986526908),(1543,15200693613226860347424),(1544,1062977069368328304),(1545,896368328807712184897381187659),(1546,120410483581070),(1547,120960977158227),(1548,111225898334040836727963727),(1549,2332724719933924086383570313297926),(1551,4722929496601049923644),(1552,14020592919508079771740),(1553,15975456864322930016288),(1554,1121502422503899308),(1555,940873120095320660024565923891),(1556,37782400265209922911076384),(1557,1139544860908806301),(1559,1094503916765896878),(1560,1932114615195107408),(1561,2028466291749552967052931537059858),(1562,503678055072470576503757586962286996373597),(1563,277331515939669829995897307180),(1564,2271889873848535090615370251567138),(1565,66196474086762586370695314),(1566,968369587665166474),(1567,20771479616325677961960456857401491490),(1568,986383986577334406),(1570,963865985487167571),(1571,120960977616923),(1572,96718677800186443045756969),(1573,1139539913106604205),(1574,1139545411738632373),(1575,1139547061408858332),(1576,3039579),(1577,968389378673074311),(1578,38690238337060664039047200),(1579,40047780524329398506173834062591647826),(1580,1139547611231781083),(1582,129758144512221),(1583,132506990739537),(1584,901329760961728956335557001259),(1585,11806492703664571351065),(1586,9335174031210683523246),(1587,76473561187227781028364380),(1588,9298276039463637147858),(1589,931039717589282765553613455432),(1591,1540347077346385990),(1593,41377110001486974984885928550029811744),(1594,96721149902591346377949216),(1595,139104060145821),(1596,15906595026),(1598,118210788769875),(1599,139103993299132),(1600,13466573562360965169186),(1601,34714232180086052712446159812967899255549509206050),(1602,1139547061408899292),(1603,111833755868118619438080050),(1604,120960977158219),(1605,1085495067505336465),(1607,1783487032405606444),(1608,132505110683753),(1610,1094504467595583690),(1613,132506923434160),(1614,576522881019273248),(1615,129207784677578),(1616,139104597450972),(1617,262473513392650549699564290058),(1618,8117553798961654456474),(1619,134156727894099),(1620,132506923581659),(1621,9335151475274898186331),(1622,968389381894381703),(1623,827043686533885362014318616646),(1624,120960977551443),(1625,576512435524599840),(1626,132506923581642),(1628,12987084357369613426768),(1629,96718788498638895130804256),(1631,990912328638898323),(1632,96718788498638895130738720),(1636,132506721845329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19023e4c0451585 0x112421547cb8836 0x2ed42818493096e 0x264c4db874d0e6e) (w 0x11b4215c093113a 0x22ac577889f110f 0x18c0418b7c957b 0x1d644d989c11587)) (q (w 0x2bb423e849b0a0a 0x280c3fe84c30242 0x227425284df07fa 0xff42424aeb8126) (w 0x2bac5a8c4df15ff 0x24c44e8abd1142 0x94c11c45498a92 0x15f41c3804d157b))) (q (q (w 0x1cf428d88990b0e 0x1afa575c44313fa 0x290235fc27d0d42 0x182a5b3c07b00ea) (w 0x2df62ee85e3059e 0x210a5c4c5a10c85 0x10243c94b9d830e 0x2f6e0908ac29767)) (q (w 0x27f25f5c4e10991 0x24c44e8bf587fe 0x124c00f83d0983b 0x4e40c44c2d892a) (w 0x2fb41c389b3112e 0x124c44c88430e72 0xf04031873d00fa 0x2e72621c43f0886)))) (q (q (q (w 0x2e7603180d90322 0x2baa62dc59f189d 0x2c44224889f07fe 0x24c44e8503110e) (w 0x228445589b713c6 0x31b62cc856295d7 0x161c026c04d0885 0x14343ca4c71881a)) (q (w 0x140c4d784650e9a 0x27f4224841b0876 0x24c44e8b9b07aa 0x102445688ab0bee) (w 0x316a21dc093113a 0x137c1a647958836 0x1e5420489fd0a36 0x24c44e843b115e))) (q (q (w 0x10245d5818e8877 0x10ec0c7c093113a 0x27f221dcaeb0a92 0x22743cac40908ba) (w 0x17dc5c14c5b8126 0x15f42c48599115e 0x15244568c5b0a36 0x227457584091156)) (q (w 0x2a7221dc43b0126 0x10ec0c74c5b89be 0xffc65a418f95d6 0x132423e8bda8877) (w 0x30ea575c409135a 0x26b42648c3b818e 0x2fa462b4c7b8812 0x105c20a8b0708ca))))) (q (q (q (q (w 0x111401389af03fa 0x22ac2a488ad13fa 0x1ed41ea85410432 0x24c44e818f0a3a) (w 0x11744d74be99142 0x2fa42a483d518af 0x24c44e818f0a3a 0x32361fe89fc97d3)) (q (w 0x15241ea8be918ae 0x24c44e818f0a3a 0x310e6218bd897d3 0x227c3e088871141) (w 0x17dc31b47c19156 0x2fa45d587c0910f 0x1eb63d685048f83 0x1a9c0108709079d))) (q (q (w 0x151422a85f90a5a 0x228c45487691736 0x2b4c45280931136 0x1b9c63e4bab93fe) (w 0x11141f6804f096e 0x1f45ec46e7887e 0x2b041f688430886 0x150c2c485cf0ada)) (q (w 0x2fa61e0852b0ac6 0x140c5d588a50dce 0x143c049889d1622 0x26dc5da89930e9a) (w 0x2dd43bb89ff15a6 0x228424888ad114a 0xff421f4c579156 0x140c5d58be918fb)))) (q (q (q (w 0x143c049889d1622 0x27fc56989930e9a 0x22b44528b750eee 0x2eae4558c570922) (w 0x2eac5f4c4490a05 0x15ba5d5c9930e9a 0x7742c685bb047e 0x188c2968713040e)) (q (w 0x151422a85f90bf6 0x226c45188a91736 0x1eac3c5850f10c2 0x1ddc4ff8ad31326) (w 0x277a62bc8a516ea 0x15b444c85891516 0x10fc22283ed0e7a 0x2a2e2818449114e))) (q (q (w 0x15b42b780450df5 0x150c2a585c70b12 0x14ac2348471003a 0xf042988493092e) (w 0x140c2248c571516 0x228c5d5889f1622 0x24c44e88611136 0x1cdc4c9874d0a1e)) (q (w 0x1ddc4ff8ad3136e 0x229c45688a516ea 0x1a9c3844a8b9156 0x63c3e08a8a9757) (w 0xddc5ff418f8a92 0x9dc339454986f6 0x7ac29647c184e6 0x4840c24a8b8a9a)))))) (q (q (q (q (q (w 0x3bc0c34c939086 0x138c1be8644992f 0x15243224c999042 0x76e0ed8bca996b) (w 0x2d9c5e5c3ed0885 0x85c232847f162e 0x24c1f8889c996f 0x11643eb84490a0a)) (q (w 0xfc6454899b0a06 0x226265ec3ff06d1 0x2ef61c48397177a 0x2efa3e2c7c50855) (w 0x227c3e288a10812 0x140c2248cbd07e2 0x24c44e818f1336 0x1f1601381fc87e3))) (q (q (w 0x2eee5938bbb096d 0x330e38987a50c0d 0xf040778bb70889 0x330c2458493092a) (w 0x1edc39b863305ae 0x22545c88993136e 0x227444d88a3177a 0x22a4453858b0126)) (q (w 0x11543eb8bd7113e 0x1414281844908b2 0x174c45783f11336 0xfc645688a9031e) (w 0x228423283ff1885 0x129444f8c65042e 0x140c57684490ffa 0x24c44e899b0a0a)))) (q (q (q (w 0x2d045ce89c0976f 0x2bbc4564b9d87aa 0x62400d83d097af 0x19e407787af0272) (w 0x105458143d1936e 0xf44421807d0886 0x10ac23386a70e12 0x1124306889b1146)) (q (w 0x2ef444a852708aa 0x22a428184590fae 0x24c44e81db112e 0xe6a1e8c99b0a0a) (w 0x310e0bb819b1932 0x210c1e98c411405 0x76c1e888a11886 0x1834049889d177a))) (q (q (w 0x1cba1e8c99b0a0a 0x227422283d38782 0x11940648b670126 0xf4428c85eb0bda) (w 0x140c22484590fae 0x2edc5eb889f1336 0x227445683f10c1a 0xf46454818f0126)) (q (w 0x1b9c3a08bf9135d 0x1414281844917fa 0x24c44e83d51336 0x26ba1f8c6191152) (w 0x22741ea872f8a2e 0x112437347418126 0x2ede3a68bb50a06 0x18643a083f1114d))))) (q (q (q (q (w 0xfc60c783d1115e 0x264c3a68be918f9 0xf541f887419142 0x10aa1f8c093113a) (w 0x2f5e44f8c6908ca 0x1f424b80ed1085 0x110c3388be98782 0x2eec1f683f5087e)) (q (w 0x11542fa87d70e0a 0x140c319844908b2 0x1edc39b8bb50eee 0x2dd4233846f0e9a) (w 0x162c2158993136e 0x226c4518bd7114e 0x227445788a910c2 0xda25ddc89f0126))) (q (q (w 0x304c5c743698812 0x2884354870d03ce 0x140c31984550c02 0x2dd43a687b70eee) (w 0xda4453858b1326 0x149c1f88bbb1142 0x24c44e889b1146 0x22bc30c88a90ba6)) (q (w 0x9ea1b4c18f07a2 0xe842dd8247041a 0x1b0c4538b910b16 0x11543eb8705196e) (w 0x140c311844908b2 0x18043a6878b0f56 0x228c3d48b9b1326 0x1514049889d1136)))) (q (q (q (w 0x2e6a1f8c8a9114a 0x30bc28c85eb0bea 0x22bc1f888a108f6 0xfc61b4818f07a2) (w 0x77431c82470b75 0x14b43898207187e 0x140c311850d08aa 0x1eac3db8ad30bd6)) (q (w 0x17d4301874d0f16 0x264c4ff846508ce 0x226c451842b1736 0x22a4452854510c2) (w 0x1124535843e8d87 0x26dc3a687370a06 0x227445084091326 0x19ca535c5d30126))) (q (q (w 0x16ec3118247041a 0x1e2c3d584550e0a 0x2e445a186030c02 0x229c2c58b9b1326) (w 0xfc444f86c314d6 0x22bc1b488a50a8a 0x63c430889b1146 0x2c421b4c3d11152)) (q (w 0xf544c989b7176e 0xf543a08093113a 0x22721f8c093113a 0x2cb2361c093197a) (w 0xfd421f844317d2 0x2f542d8856d07da 0xefc35487a303ce 0x116422a87d71442))))))) (q (q (q (q (q (q (w 0x1cdc3bb85030892 0x2dd4233874d0f56 0x229c2158993136e 0x218444d88a30d86) (w 0x149c31688a90ba6 0xefe44f8093113a 0x66c41084e3197d 0x2d9c03e84811086)) (q (w 0x11643eb8c1508cf 0x1d0628285030892 0xfc41df88a11336 0xf444548093113a) (w 0x12e21dfc18f06d2 0x1da409c850d194e 0x1b9c54383c113be 0x17d43d58bb50c46))) (q (q (w 0x225c5cd8993136e 0x140c2248bbd03b6 0x24c44e899b0a0a 0xfc645488a50a8a) (w 0x10241e08ba116d1 0x143428c8be30ace 0x260c11685f50bd6 0x228c3a687510ec6)) (q (w 0x1d0445288a910c2 0x228423d862d1152 0x8b6049889d07e2 0x4e44db8bb50975) (w 0x22644218387112e 0x11141f6873d00fa 0xfc6049889d087e 0x1d065cd8bdd0ed1)))) (q (q (q (w 0xfc41e0842b08ca 0x140c22484590fae 0x227c454899b0a0a 0x1cdc63743f1845a) (w 0x11141e089b70e82 0x112422c87d708ce 0x22744cd85050a06 0x8b444f88a90126)) (q (w 0xda41df83f11142 0x110a116c18f07a2 0xda65b38a41081a 0x171a1dfc3ff12fd) (w 0x15644fe83d1882e 0x2e4c10b43f188ba 0x325c44a442b87fe 0x110c5c58b8d00c6))) (q (q (w 0x171c2c484170c72 0x1d3c4d98a1f08ba 0x24c44e85050eb2 0x8b42ac8aef113e) (w 0x226420b8be488cf 0x1f5c2308c8b0b8e 0x24c44e8467170e 0x119e1168559115e)) (q (w 0x11743b4c3ff087d 0x119424983c11337 0x227c3a68a15042e 0x140c2248b6c93bf) (w 0x189418f49df93be 0x2efc20b8b5b0b8e 0x2c445c387d708c2 0x24c44e89df0a32))))) (q (q (q (q (w 0x8b40c7846715de 0x1aac44c4467915a 0x190c13783510766 0x11742d28aed0b9a) (w 0xc7a1d9c4a50ffa 0x319c5b68b5b0a32 0x29ae10d85ce93bf 0xece30683b313bd)) (q (w 0x18ac17f83b118e9 0x2e1c2e083510dee 0x1f5c5b586450eb2 0x1124230841b0a06) (w 0x24c44e860d0766 0x8b40c788ad08ce 0x1d3c0d285048763 0x2d9c51688430fae))) (q (q (w 0x119423f84b70106 0xff461e88a11682 0x27f44e083ed0802 0x1b9c45043b387aa) (w 0x2c4424d847b145a 0xecc28c8bdf16ea 0x22740c7842b0956 0x11741d886190126)) (q (w 0xece049889d045a 0x129a215c0ef12f1 0xece1d983b10c32 0x128a233c2dd0581) (w 0x11145b3847f01ea 0x17041ea898a8b83 0x18441b146e788c2 0x277c2e385cd0ac6)))) (q (q (q (w 0x1f5c37384610b4a 0x2c445768b870ffa 0xecc049889d0c32 0x63e0c7822d0762) (w 0x1422116c29f0bd9 0x1f221b1c5b915ee 0x1ddc52b856f169e 0x143c5ba87c7171e)) (q (w 0x162c049889b1146 0x111a1d8c8a71152 0x48450043b387b2 0x112460a8063030a) (w 0x26dc3a686790a12 0x134445084cd1326 0x24c44e88af031e 0x1f262488afe8dcf))) (q (q (w 0x28024efc2290ae5 0x20843738843028a 0x24c44e84cd09b6 0x63c45784d11142) (w 0x1ddc3cb8c348dcf 0x1024453850f16ea 0x136c41081450992 0x63c26888a1099a)) (q (w 0x32fa543c093113a 0xf6429f4aef8902 0x942438b409687 0x27f4222804f1482) (w 0x121c5ce4b6987aa 0x24c44e87591366 0x26f44b387549717 0x117c595808e8eab)))))) (q (q (q (q (q (w 0x22ac5ce84651382 0x1c0058c1d07aa 0x1d344d98a5f1716 0x227c0c784cd0eb2) (w 0x2cae3738093113a 0x2cac284844917e9 0x2cae049889d113e 0x14242248c0d13f9)) (q (w 0x264c10c874d17a2 0x2cac28e85410a72 0x1b9c45084d31042 0x22741ea818f099a) (w 0x14fa595c89f0126 0x2fc5a04b8b842a 0x2d9c5304b8d818e 0x6e40b7436986d2))) (q (q (w 0x6143fe870301a6 0x18c03e88430eaa 0x1d561ff84428e07 0x1b9c26683690e06) (w 0x22740c784d31042 0x11244db86790126 0x1d344f387d70a12 0x14aa530c8a91326)) (q (w 0x302c2d8852d0042 0x315c5be84af0ada 0x2ed4452862d0a1e 0x2dd43cb8777136e) (w 0x1c4c3d289ff15a6 0x226c45188a908aa 0x1d523d2c18f099e 0x484421818500c6)))) (q (q (q (w 0x229c1b48a610286 0x279c22487d70f4a 0x26dc3a686790a12 0x208437388a91326) (w 0x227444f818f09a6 0x103411c47558126 0x2d945bd857d0afe 0x8433847a58b32)) (q (w 0x14b4295878708e6 0x150c2cb8b010452 0x2dec2e38245112e 0xfb42d2856d0ae6) (w 0x18b4430889b087e 0x229c28785af1142 0x2c062d285c694c3 0x29841e0852b0a86))) (q (q (w 0x1e5c56985090892 0x27fc3a68bb50eee 0x143c4c989b716ea 0x146c3aa87a5114e) (w 0x22844558b2b114a 0x24c44e818f0dce 0x24c3b4889c8eab 0x1d9e3b385088ed3)) (q (w 0x2d945bd873b0b05 0x1b9c20984470b3e 0x1cee049889d031e 0x2d9c03e8c930e05) (w 0x1b34616470380c6 0x1cec4504a619442 0xdf43df473b8ed2 0xf4c39d476986a2))))) (q (q (q (q (w 0x2284455875508da 0x142422a8a608e77 0x264c4db874d0e6e 0x24c44d88a31152) (w 0x2ffc18d81fc8f7f 0x173c2e3821504ae 0x283c3a885090892 0x14ec1e083d90926)) (q (w 0x1efc29485590a72 0x14740c784cf0a4e 0x22ac450846d0e76 0x24c44e86e70eaa) (w 0x302c1fa86708637 0x7c1e380af0e0a 0x1e5c24a84930bc6 0x2dd439b8bb50eee))) (q (q (w 0xc6c452850f136e 0x226c451873b114e 0x63c26786e710c2 0x2284455875508da) (w 0x111c4c88aea8637 0x133463d84090892 0x24c44e83d5031e 0x48408281fc87eb)) (q (w 0xae2638b410056 0xff45018bdb088d 0x26441ea802b08fa 0x150464682190892) (w 0xf541fa851d0f6a 0x1b9c18d818f099a 0x130a015c093113a 0x1334082c46507fa)))) (q (q (q (w 0x24c44e831b031e 0x6140a8884287eb 0x14a603181211586 0xc6c0498c7d1139) (w 0x1d5610a81fc8e77 0xac44f83d30e75 0x11244ce402b87ea 0x3042015c02b07eb)) (q (w 0xf0429585430b62 0x15b422484450b12 0x1ddc56985090a52 0x2dd44ff874d0cf2) (w 0x229c2878993136e 0x130c26389ad07da 0x24c44e818f099a 0x22ac01588a50636))) (q (q (w 0xd36204834c8a53 0x142455684491875 0x2dd43a687770f2e 0xd34453850f1326) (w 0xc6c373818f099a 0x229428d8093113a 0xae29488ab0056 0x179454e431b8d86)) (q (w 0x1f5c22c88a90f4a 0x133410b847f06d2 0x1d0445642178892 0x111458183c10c1a) (w 0x279c3eb87030886 0x1334049889d1152 0x134c41086e70056 0xd362848449031e)))))))) (q (q (q (q (q (q (q (w 0x1424224821716d9 0x24c44e89930e9a 0xc6c373802b031e 0x1da432342179142) (w 0xfb42b685890b6a 0x1c0c354844303ce 0x112422a87d71442 0x1bb43bb850913ce)) (q (w 0x264c5ba867913c6 0x226c45188a9136e 0x174c2668093113a 0x208426786e70056) (w 0x2694453818f09a6 0x2284373802b0a4e 0x2d2210bc217031e 0x124c44f847f07ae))) (q (q (w 0x1c0c22284430782 0xd344f384650fae 0x134c41084cd1152 0x22740c786e70056) (w 0xc6e28484490126 0xd362d28b6b0ac5 0x278c28484490636 0x85c4db86790e6e)) (q (w 0x63c373802b099a 0x18343dd402b9142 0x16dc1d742178bea 0x260c37685090c46) (w 0x26dc4ff899313c6 0x280c61d84c28637 0xda60c784cd07fa 0x24c44e802b0dce)))) (q (q (q (w 0x2bdc2df402b87ea 0x16c622c89e70a53 0x22842668c8d15fd 0x22740c788af09a2) (w 0x52464446c38126 0x30542c48b670ada 0x2dd456087770b9a 0xec4543850f1086)) (q (w 0x31ec36188a7114a 0x1f5c45584d7099a 0x228426d8821170e 0xac0c788af09a2) (w 0x1f5c22f8093113a 0xac049889d170e 0x2d9c0418bc08763 0xec45778c150d87))) (q (q (w 0x134445084db1042 0xac0c784cd115e 0x1f5a1d8c093113a 0xec4049889d08be) (w 0x12521d8c02b170e 0x311425e46e788da 0x110c22283ed07aa 0x111423683d28e07)) (q (w 0x22845b486c3113e 0x24c44e802b1156 0x12c4249889e87a7 0x111438183c107aa) (w 0x227a361cbb50e6e 0x4845c6818917da 0x6843fe80d30c12 0x1cf403e88991086))))) (q (q (q (q (w 0x19e44f186c300c6 0xec428084cd136e 0xac0c784d31042 0x1852304c093113a) (w 0x18241e946c38642 0xac5ec88ab1142 0xf4e049889d08be 0x2fb41cd81430325)) (q (w 0xf4c5ec460981b2 0x8745e843d38056 0x5c410ec0a3013e 0x124a381cad700b6) (w 0x874323473b88da 0x87622184170832 0x2e6c44f84a51159 0x19140c485f517da))) (q (q (w 0x2264421837d0272 0x874031873d00fa 0x2bb40ed87fd112e 0x134c4108195099a) (w 0x227401583b1031e 0x117c4db86790126 0xf4c049889d1142 0x17021e9c02b17b2)) (q (w 0x2dba2e0c3d508be 0xf041ec8a410c12 0x76c0ca84450e06 0x1ff42e0889f177a) (w 0x13341d8802b15da 0x76e049889d031e 0xdf4323842502e9 0x1cf45b3889901a6)))) (q (q (q (w 0x65457687fd03b6 0x134c410845f0056 0x22740c784cd0762 0x1cf405241db8126) (w 0xcc2de889904de 0x32ac3c5858906fa 0x85c4c986410c8a 0x117c0ed8aed0ffa)) (q (w 0x20842808195099a 0x2274015818f09a6 0x2f641d888a90126 0x76e450802b07a6) (w 0x76c23081950439 0xec445084d31042 0x24c44e818f099a 0xcac36142178056))) (q (q (w 0xdf414d8645076a 0x227410b873d1132 0x20840ca84cd0126 0x1ff40c788a109a6) (w 0x76c01583b115da 0x13344d2834c842f 0x1f5c23082171142 0x24c44e81db170e)) (q (w 0x63e1d8818f0056 0x63c04983691139 0x102c520418f8762 0x227422f818e83b7) (w 0xae0158bd90126 0x29a2049c5f71411 0x27cc1a0418f9326 0x157c3128cb4842f)))))) (q (q (q (q (q (w 0x15243098644843b 0x173c2d3829717fe 0x190a1a6c21d0b8e 0x18942a483698842) (w 0x309431543b18abe 0xec42e3863b0b4e 0x22b43308899069a 0x22bc32e88a90cb2)) (q (w 0x2c942a4434d8ca6 0x106c10e85a50c8e 0x196445686611132 0x194c457865d1152) (w 0x1894320434d869a 0x152638e877c87a7 0xd02015c34d0055 0xf4c2e3434d8cf6))) (q (q (w 0xec410e43d38b4a 0x180c3008c3e843b 0x170609784b88763 0x2c82304c4d11851) (w 0x10f4265463b89b6 0x231a361c47d0946 0x145c2c34703862a 0xf5c26084468e7b)) (q (w 0xf5c4e044c195c2 0x19de33b8ad08e83 0x1da609881350ce1 0x1e9618883610755) (w 0xd841d582d30c6d 0xd645428cc08f77 0x4cc09b866e8f7f 0x1ff62698af48faf)))) (q (q (q (w 0x2602410c4631465 0x34433486187fe 0x9943aa4897801e 0x99c2e64755804e) (w 0x225e00488969147 0x2252452c3991089 0x21422348a78732 0x22b620e85829153)) (q (w 0x2112457c03f1409 0x31c2614991914e 0xae42f849a58992 0x27ce1bf86448be3) (w 0x22cc502c38d1089 0x29860f9853a9467 0x1992534c3590125 0x19844db46658b12))) (q (q (w 0x5c405c8174950f 0x2ab610c82008173 0x2b0643389c716b1 0x2b0e15b860f0bd9) (w 0x2a52575c2550b99 0x2aba576c9c307fa 0x12c5258af58116 0x290c5c683d5088e)) (q (w 0x6b440d4af7952a 0xf5c57a84469607 0x2a5257aca951486 0x2fc5254b2188be) (w 0x1edc5444b25898a 0x17bc1a085f5133e 0x2a262c1851b044a 0x2a54221807f155d))))) (q (q (q (q (w 0x1ec2224b219642 0x7a42a04b2b87ae 0x2a541fe8b209693 0x2eb45924b219386) (w 0x2c964e18a951486 0x111c20d804b0989 0x2c925b2c40b087e 0xff421f8b650836)) (q (w 0x270c54a8a430946 0x11642858ac6964b 0x2d9626189c28a17 0xd7c28588a310b1) (w 0x217c3258157108e 0x6b420d84cd1562 0x1f444e184e11036 0x23c21084cb1642))) (q (q (w 0x270c5b2841b0886 0x2c941eb8a4b1642 0x270a047ca951486 0x106c56b48a38996) (w 0x28e40478a951146 0xff44e18a95011e 0x177a047ca951386 0x298c2dc48a38552)) (q (w 0x217453d85450bba 0x2145574a398c96 0x273c200844314c7 0x11f429383d71496) (w 0x2a5452189c3011e 0x2a5463e89c2939f 0x2a544e7845d164b 0xd7c26d850a939f)))) (q (q (q (w 0x5640a688471036 0x2bd45508a4b0362 0xff420d84c9094a 0x2c843e88a950c96) (w 0x290c4e1847d10be 0x116451c8b2510b2 0x217c2c58b210fa2 0x29244e788591562)) (q (w 0x290c4e1847b10b6 0x23c24d808f08ca 0x1074638408f9486 0x15f452183d71496) (w 0x2bf20d8ca97152a 0x146c2be81b1083a 0x2a54521847d08f6 0x2bf20d8ca971386))) (q (q (w 0x26b2285c9ad0836 0x273e4e18a950836 0xd7c63c8a890af9 0x292c0ab80c5108e) (w 0x138440d89cf15ae 0x26b45d684cb0242 0x217c0478a970362 0x149c4e18a951486)) (q (w 0x2bd45318a4a811f 0x270c23e8a95088e 0x80413641b19486 0x273e1c181e104aa) (w 0x191c1ca838b0c26 0x2b5c20e8641189e 0x12c0ac814d155e 0x292c26f84c900a2))))))) (q (q (q (q (q (q (w 0x149c54a81b107ae 0x290c23d847d011e 0x270c54a83fd1386 0x270c57684c28363) (w 0x270c04781b109be 0x292c23e84c4811f 0x27f44e180270836 0x2a5452183d5088e)) (q (w 0x23c42a8aed15ee 0x2bd423e8a4a8363 0x6c42a0851d0a16 0x2bdc5678a9507aa) (w 0x270c576808f10aa 0x2bb42238a631486 0x23c42a8a4307aa 0xa0c528408f952a))) (q (q (w 0x13c404741b183c2 0x142e54283ac811f 0x192e32583071555 0x13224e1c0c103a9) (w 0xb841604a398836 0x18d2521c5f30bd6 0xf7c2514a498b1e 0x298e23d85f29497)) (q (w 0x11ec2f582e10be5 0x2a1416085f2950b 0x19dc6604a8988f6 0xe64047467784f2) (w 0x150410c81fc952b 0x6ac1d645398a72 0x2a545f04a9786ae 0x161c55e857c9543)))) (q (q (q (w 0x13bc54a889c9557 0x2ac61ea8540955f 0x23a041c083011d 0x20c55741918322) (w 0x54436185148107 0x23c5578aa10106 0x12943ad40838322 0x64618383090ff6)) (q (w 0x1cac0c881af153d 0x21ac3ab81d71512 0x130444e419190ce 0xe5c2778a950322) (w 0x54c0a281210726 0xe3456c8aa10326 0x14c20c8c08f0106 0x64444f43938782))) (q (q (w 0x227a0c8c4ed152a 0x110a260c4ed152a 0x128426545159472 0x40c520840b02a6) (w 0x23c0c884c1113a 0x20c2778aa1152a 0x64c07f889e8323 0x23c041819102a2)) (q (w 0x20e2768aa1152a 0x178a0c8c3d50a71 0xda432244a188ca 0x1b0e36f85e086d3) (w 0x23a36fc2a90bc1 0xf3a0c5c0830316 0x17821e7c3b71756 0xaa417a47578f2e))))) (q (q (q (q (w 0x145423e81da8ff7 0x13ac3a088a115be 0x2b520c5c18b152a 0x27020edc3d51362) (w 0x147c53a489d8936 0xf5429f48a1877a 0x2a540c58af09363 0x128c01483de8317)) (q (w 0x9c01485409483 0x23c0c6818a952b 0x2f2a041c4c10106 0x156429d408f8892) (w 0xa841ad833c8317 0x4a40668164831b 0x4a628785de819b 0xb742c283470581))) (q (q (w 0x167c3208643082a 0x18342f685eb0192 0x15fc20b8586868f 0x257c0348b0c86b7) (w 0x1fb446d885911e2 0x25c442f44c1922e 0x197c22982790e86 0x247413c87be8b0b)) (q (w 0x114c3a147bf8fc2 0x1d0e46787db108e 0x25c647b8651172d 0x7e42a083db0951) (w 0xb040f281d30472 0xf7254fc0c90692 0x8d463885390936 0x1ebc3ec4aa1800a)))) (q (q (q (w 0x1efc2c287d10fc6 0x13044fc874312e2 0xa7c54f811f032a 0xf0416f82db044a) (w 0x2e9c1ed815f005a 0x2a5412f80230142 0x1f54264815b0242 0xe640e981f90a82)) (q (w 0xd2416081e50472 0x2a8411c838b0192 0x105c212859b0ac2 0x7940f18421083a) (w 0x3241ad83490582 0x15042b042df8a86 0x126c12f82690b9a 0x101c209831f0472))) (q (q (w 0x18ac16f857d0806 0xb0416d81e303ca 0x3241a3835b0692 0xd8a16dc5ed0bd6) (w 0x125216fc65d089e 0x6943ee436381de 0x48c41b449b9092 0x1412260c8db10b2)) (q (w 0x16742bf458589b6 0x1efe0778b1e8e87 0x2d724b8c44f0869 0x132418f49f98cba) (w 0x2a7e02a8051193e 0x2a861ac8abb0c99 0x2abe006800910d5 0x2aba55dc5cd1185)))))) (q (q (q (q (q (w 0x343754aaf801e 0x21ba55ec00f0012 0x2b66004800d001e 0x2bb62e4841d0b9d) (w 0x1502578c7ad0c41 0xf244734af58a2e 0x145c29d4af791da 0x2c961e085409643)) (q (w 0x2d7611785a10afd 0x2d962288459122d 0x2d9e26884d31079 0x17225b4c4d31049) (w 0xfbc2194b6f8b32 0x2e1e23f8a4a96f7 0x2d9c41784db1275 0x2e3e306864296cf))) (q (q (w 0x22fa5c8c3c9116d 0x35c08f4b938a1e 0x2e6e2fa8c0081af 0x19125cec58b10ad) (w 0x94c55e4ba18842 0xa1c1418abc9757 0x1d0e1178742975b 0x1baa5dbc14d0991)) (q (w 0x141a03dc07500f6 0x15142dd4bbb889e 0xa4c14c8abc977b 0x16646268a9c9783) (w 0x2f4620d86469797 0x2baa5eac5590b91 0x19844ce4aeb8b4e 0x1f440d584490106)))) (q (q (q (w 0xdec42483811036 0x6ae23185a717a2 0xdbe309836f0c85 0x2e925ebca5d0bc5) (w 0x10841b74ba58cc2 0x157c53545758aea 0x2c4c3154a6b8836 0x29ae2af841b14d6)) (q (w 0x1bd44f18c5f0a11 0x9bc2e44b138106 0x206c0d78b13075a 0x1694323835106e6) (w 0x29ae535855f0cc2 0x2af453583871091 0x166432145758aea 0x2c4e3128ca094d7))) (q (q (w 0xddc4248a7d0ff9 0x214440d85a50c86 0x2c4c26f84e50836 0x157c3128abd0106) (w 0x2c022bac575108e 0x210a3fec5750836 0x16942e44a7d975a 0x190253ec57514fa)) (q (w 0xb8c3154b018c26 0x1ff453e86130c8a 0xfbc25d45758aea 0x19442c58b308ffb) (w 0x1826041860894fb 0x2142598c3951085 0x1c6c4b54bad89a2 0xfb427a87c717b3))))) (q (q (q (q (w 0x167c1a28c9510a2 0x145c42e8bdf0cae 0xb040058aaa97b7 0x8dc55e81f503e6) (w 0x145c2f585f30c1e 0x17a454f86ea83eb 0x7cc4214a9f8192 0x2a7c2f6860f157a)) (q (w 0x168c28b835b03ea 0x17b22d1c3ff192a 0x14ea54fc5eb153e 0x145c54f86250b46) (w 0x145c1ad83d907aa 0x2a7e2ae853a8b47 0x206c26a87b90c65 0x31c42889eb02e6))) (q (q (w 0x1356232884f0902 0x13523dccc710dd5 0xc7c2fa861705ce 0x2f7c3dc8481017a) (w 0x109420e859f10be 0x325432b85890842 0x145c21d83ff10b2 0x8d442140bd90ba)) (q (w 0x2de23dcc58709ab 0x2f760f0822f0aca 0xf541ec85a30179 0xf045ed40bd8782) (w 0x156c42c80bd109a 0x2af411c81f30a76 0x2f7a2d1c0550a2e 0x168c1288b3b0c8e)))) (q (q (q (w 0x15e428b80c90572 0x173412a8abc8b47 0x8e25edc55b0c8e 0x2f6c2b281e1072a) (w 0x2f7c18f86110582 0x15e459d84130faa 0x168c37583db179a 0x168e28b80bd00aa)) (q (w 0x1f5655e822f1085 0xd261a484030b45 0x168e1ee80070905 0x2f6e1ed847f0dd5) (w 0x2f6c5f0c4030b45 0x145c02a83490be6 0x103c3754349817a 0xd241ad4be38902))) (q (q (w 0x145c3dc83498a2e 0x2f962cf8bde8f73 0xd2464a851717b6 0x145c2d18be497d3) (w 0x325405e87b917d2 0x114c56445a38692 0x87c23280a10fa2 0x21642b28bdf0cae)) (q (w 0x32a4212841d0b3e 0xf742a18a950046 0xf04427815f179a 0x162442e80bd109a) (w 0x168c28b8349192a 0x2b3c0288be888a7 0xd242c385a308a6 0x15745d543498a2e))))))))) (q (q (q (q (q (q (q (q (w 0x2f845e6835b192a 0x183c05e851717b6 0xbc0fa44538692 0x94c55e855d0a76) (w 0x7d61a48517192a 0xbc0f982370471 0x145c55e855d0a76 0x210438f42378692)) (q (w 0x2ec0b9896b1036 0x21341e086eb018a 0x2cc416045a3853e 0x8c442385a3000e) (w 0xd3c42c823704a2 0x105420b841910a2 0x7d41f684030826 0xd2430780bd06b6))) (q (q (w 0x217c22985170be6 0x17b415a82da83eb 0x2aaa11bc5170463 0x324160839517c2) (w 0x114e28b85eb0bda 0x8dc22982bb05b5 0x7d42f585ed17b6 0x2f61a480bd0a2e)) (q (w 0x2af42d089d3144d 0xd1c2f682b5179e 0xd6a0fac5170c1a 0x7d405e84d50a2e) (w 0x166c2b240bd8692 0xad42f6860f03eb 0x8cc64a8539157a 0x8640028055046a)))) (q (q (q (w 0x2f44c385170a82 0x3240fc86ea8467 0x2b0c2f585ed0472 0x7e411c42378c1e) (w 0x17b406482b70dd6 0x8dc0fa42b58bd6 0x150410c8253157a 0x8cc05e89870a2e)) (q (w 0xade26884b683eb 0x27ac15b888f0e7d 0x1bac5f1847f10a2 0x1194327884303f2) (w 0x17d43088bdf10be 0x79411b82b510ba 0x261c2a185170a82 0x32541f68233017a))) (q (q (w 0x133432341f583ea 0x6ae0d585cc8467 0x150410c81f50fa9 0xd6c05e89870a2e) (w 0x14c0b040bd8a2e 0x866204844283eb 0x6cc330830717e5 0x143c4d487c6846f)) (q (w 0x17a406482c4856b 0x1e2c2dc42b785c2 0xb1605e885a8577 0xb6e32f82790f1d) (w 0x28a21a4c6bd0e29 0x114e29083b70786 0x13560d381b50fa1 0x14e6461844f116d))))) (q (q (q (q (w 0x168e1478295112d 0x225235ec4131159 0x10745e8473f8716 0x1ee624e8bf68f1f) (w 0x1ea24dc4d50935 0x1954660407b80fa 0x1f0e27b87c280fb 0x21fa3eac65115a1)) (q (w 0x193c4434841801e 0x21fe3288ac69087 0x1b9a1b1c4fb06c5 0x13d459a46e789e6) (w 0x207e27a881e910f 0x32e236dc4fd0db5 0x13dc4de44ed89da 0x1e9632787a489ef))) (q (q (w 0x2a1a447c4fb192d 0x13bc16f498789e2 0x22860e788a085bf 0x318a4d4c65d1775) (w 0x149466149bd8cc2 0x28a632e8c1893a7 0x114a33bc65f0ced 0x195c5cc44538792)) (q (w 0x2a563278b0e950f 0x28923bdc4f50ef5 0x148c61f4a258cba 0x1eee32a87ba9587) (w 0x26621d8c5230761 0x19643b349998a42 0x2b1e27d8bae8ecf 0x13b2564c65d169d)))) (q (q (q (w 0x13cc39d44ed8ca6 0x1cee277897089e7 0x28924b8c4ef1351 0x13d458a49a989de) (w 0x277632989dc944b 0x2a82567c65518a9 0x19846394aa18caa 0x27a633089e895a3)) (q (w 0x1ba587c35712ed 0x314a341c6690d06 0x13342634b15804a 0x2cd6287852c9663) (w 0x2ab25a7c4090a29 0xc5a017c02f0a6e 0x8e218bc6a10db2 0x1b662bf857d00aa))) (q (q (w 0x1d6a5ccc2e70c55 0x2eae004800d001e 0x12f25d7c3dd0a81 0xfbc2b94bbb87de) (w 0x2f6e21285c6979f 0x6aa3d6c7ad0c45 0x11b42ee41ab8b4e 0x2f8e30a831c97c3)) (q (w 0x24006800f03ad 0x2fa600781d097cb 0x1ba25f6c2410d6d 0x22c1d946e98d4a) (w 0x2fd623d85ea8767 0x190a5fbc14f0991 0x1e5c2ef4bf98c2a 0x2cc62328b3097fb)))))) (q (q (q (q (q (w 0x210e3278b811085 0x2e6e25c8b9b0c6d 0x26dc4c98bb50f6e 0x302e1e4884c9803) (w 0x215a5e3c3c9178d 0xbda05ec85b017a 0x2c743224c0d8552 0x11943618342963b)) (q (w 0x1b0e26484c30242 0x3c00680090eb9 0x3c00481d29823 0x3400488729827) (w 0x18f42e44873801e 0x1e3c2e74c198c56 0x309614b855f183b 0x1694614cbd10b99))) (q (q (w 0xe2c10e8c1c985f 0x190c2e1862a843b 0x3076091882e8b87 0x2de22e1c5c30439) (w 0x2ea42e14b798ab2 0x8741488c250716 0x170e1c58bfe843b 0x2ea610e837706f6)) (q (w 0x30725ffc60d0c55 0x157c60c4c1d8272 0x87610e8ba9052e 0xca419185a70b85) (w 0xc8c2e14297843a 0xc72191c21d0652 0xa4410e85c90c4e 0x87614b832306f6)))) (q (q (q (w 0xa5e07780df1011 0x206a191c6591339 0x22e22e1c12f0272 0x38614b87ff01c2) (w 0x173a008c00d0021 0x11ec56f429788c2 0x13f627e869a8c4f 0xbe234dc6510f8d)) (q (w 0x67c1d54ba981de 0x1040444c19860e 0x772612c33d067e 0x30d6292820705a6) (w 0x191236fc46d0dbd 0x24b448f882d09c6 0x30f600582c09877 0x10da5f9c30917e5))) (q (q (w 0x3845ab4c3f8792 0x13340b84b579172 0x310e37b89bc9883 0x2ec2622c4d70e25) (w 0x1f043d34bb186c2 0x1edc3998cb2989b 0xb4c4e947339326 0x21fc31a83ab09ae)) (q (w 0x135c3824c538b16 0xd843e08b1118ab 0x1e2c3db8ac918a6 0x314e2c589930dda) (w 0x31361698c4d0c0d 0x161a116c5f50459 0x8140f84c57881e 0x2f4e0fc8bd298bf))))) (q (q (q (q (w 0x7c2631ca1b0755 0xc0c3394c65803a 0x186c31a4c678616 0x1fc10c4c6f8b76) (w 0x116448687e318e3 0x1112639c449089e 0x1ab40f84c7580c6 0x2bbc4164c7b8cd6)) (q (w 0x133426884db123e 0x322e559856e98fb 0x2692649c4d10a0d 0x2e9c4f04c978812) (w 0x2e9e2048ba69933 0xd0437089e30a09 0xd6432a84d10272 0x198a653c1a709e2))) (q (q (w 0xd043358cab826a 0x19ec1398277054e 0x23ec3268acf1542 0xd6432a88751242) (w 0x63a65ac1a709e2 0x15643154cb78caa 0x294465b89269973 0x78c473892b1436)) (q (w 0xfd42e64cb79246 0x69c65b862b0ac2 0x78c473865509e2 0x239c2788aa087eb) (w 0xd6432a89ca8ac3 0xfd265bc1a709e2 0x239c65b82ff04be 0x24942f685170aee)))) (q (q (q (w 0x247c639899c87eb 0x18ac2af8ca7124e 0x21dc65b82ff1436 0x8bc112865507ea) (w 0x239c0d384f1124a 0x24ac50d8a0887eb 0x15de47381a706b2 0x145c504c1f3153d)) (q (w 0x4d40368a74953f 0x18d41a081870496 0x1edc33d82a705de 0x19345508acf0cf2) (w 0x23ec48689871326 0xd6432a88751242 0x32f618081a709e2 0x11740098cb5124d))) (q (q (w 0x102413582191502 0xc04653891f197a 0x2a7c4928225196e 0x15dc30788770406) (w 0x239c45c83f50bea 0x323a1fac925045e 0xaa42b04c8f8d46 0x89445c83f51252)) (q (w 0x286c4e543f5909e 0x69c27883590caa 0x28c4576456191ce 0x1a6a518c527124e) (w 0x21da653c58b1916 0xa1c14184a9064a 0x329c4938a311972 0x158611284f10ac2))))))) (q (q (q (q (q (q (w 0x213a1a6c34d0c99 0x159c28c850d0ac2 0x158646883f50bda 0x32f42c4845d0b99) (w 0xeac31a8927060a 0x1bb43db826f18a6 0x23ec4918993159e 0xd6432a88751242)) (q (w 0x21da65ac1a709e2 0x249c51882870506 0x18643078cb516fe 0x195445c84f10aee) (w 0x174c11288e706b2 0x23441fa884f0bea 0x69c4e543f58ac2 0x20c550456189e2))) (q (q (w 0x24a415482250aef 0x234447388b907ea 0x13240a68c9887eb 0x134448f84cd18fa) (w 0xd642b0884e9463 0x286c2b04b7f8caa 0x32661ff858298fb 0x100c48f4cbd8b36)) (q (w 0x166c0d387a90b06 0x31cc48f4cbf909e 0x20c0d3899d0f52 0x213c65f89270caa) (w 0x160a639c8e7124a 0x239a65fc59b0806 0x309265bc84f196e 0x2b3c11f86a30d72)))) (q (q (q (w 0x193455081a70cf6 0x195443a89210106 0x99c22146b986b2 0x9f422b899c984b) (w 0x1a8c33986c118aa 0x2b3c113863718a6 0x264c0d38cb50f6e 0x21d449088fb0106)) (q (w 0x17d449183590caa 0xc2418283010bda 0x239c45c851916fe 0x32d642785d30ace) (w 0x20b45188417069d 0x11244314a3189b6 0x69c4f48a311983 0x1f8c228886293d3))) (q (q (w 0x33042ac85cf051a 0x249c22788629463 0x1e9c3034a319462 0x1ccc3e0863509ae) (w 0x24344f489270b16 0x2b3c4f187b71462 0x21d449089871326 0x20c2e983590caa)) (q (w 0xc041848733834e 0x22e465a8b7f1436 0x27a6639884f11ce 0x1a942fe872908e9) (w 0x4c409c85df0bc6 0x2a845ca8797044e 0x28c61ac865516ea 0x2e7c37681790755))))) (q (q (q (q (w 0x29525bfc993172a 0x228407582fb0032 0x1b5c11482270262 0x2a845ca8a31034e) (w 0x21d449080830c9a 0x28c615483590caa 0x24a465b83050602 0x22e41fa8c7313d2)) (q (w 0xfd642788d111ce 0x247c4f581391729 0x120c2f949e9909e 0xfd61cc83f498e7) (w 0x2e6e50f8a2d1735 0x324e32884591925 0x2b121fac38b07e9 0x145c6544cb58292))) (q (q (w 0x1b844f185849987 0x19322c2c123067e 0x331e37b8cc58106 0x3ac3314ccb875a) (w 0x3ac0338a54999b 0x9c4180866b0cc6 0x1954567856104ea 0x8941364ccf86b2)) (q (w 0x18c669c1e919a3 0x61c179833d19ab 0x1bb434a86cf133e 0x248c629827c85e7) (w 0x1a8c66787330d82 0xc0409881350d72 0x8fc50d8309060a 0x2b3c5508561172a)))) (q (q (q (w 0x22e443a892111f6 0x174c47383590caa 0x213c1fa829f09e2 0x213c47381a711a2) (w 0xc0451886b884fb 0x9f44948cb7060a 0xfd414f88b9109e 0x9f61cc88d111ce)) (q (w 0x194c278835f0b09 0x4e426886d287eb 0x9f22c2c65309e2 0xe0443b427d8716) (w 0x156c5b746b986fe 0x28c62d38c768e67 0x86c5ff8bf31255 0x198449686b9043e))) (q (q (w 0x2e845c7421b84de 0x17d453b4aa18c1a 0x19042e4892b1436 0x197c63e4a7796d6) (w 0x183463e4ba191ce 0xd5c13e892d18a7 0x239c32f88d1105a 0x1bdc3068c6298ef)) (q (w 0x1984041864d0c8a 0x38c54e4c6391ce 0x288c2ac85190b32 0xbfc50d8bff0c1a) (w 0x86e041821a81c7 0x17d4306898d1255 0x247c271821b0c8a 0x1bc434a898312f2)))))) (q (q (q (q (q (w 0x24b433083af0dda 0x24aa10dc26f060e 0x20c2fa860d132e 0x31f60318cd0931b) (w 0x48409c84c9123d 0x20c33089ca996f 0x335e4738351199f 0x33662ae859f0a31)) (q (w 0x286c5118bff16d6 0x335e35c8cd705fe 0x4e42328661168d 0x138c31f891f0bde) (w 0x213c4738cd7099a 0x20c32d89968c7f 0x17d4306892b1436 0x17ba5a3c8e70c8a))) (q (q (w 0x2ce425c846518a6 0x213c48f813913d6 0x2d1a4f5c8e70cc2 0x24b4468863f09ca) (w 0x86c427463f84fa 0x19844bb421b9172 0xd5c59cc08312ef 0x2d1e468882d11ce)) (q (w 0x272a629c63f04de 0x239c330808301c6 0x105c4c0890c81c7 0x2ffc3f1854305be) (w 0x38c4938ba104f2 0x96c1c18b4705c6 0xd5c63186410b12 0x9f4496882d11ce)))) (q (q (q (w 0x261453b40e391a2 0x18f450d89270756 0x1984071860d18ee 0x20b4473835718c6) (w 0x314c468827d125a 0x27aa071c84f0c7e 0x1334473835709be 0x20b413e892d01c6)) (q (w 0x182a071c8d10c7e 0x1ab4335460b8916 0x3ac01e86628c7b 0x25e427b8b9701ca) (w 0x116416d463f8272 0xa1c14289270fc6 0x191c2c4825710ee 0x19ac31f8c3b0c26))) (q (q (w 0x1bdc49583af060a 0x261c3268bf30cf2 0x248447d80830cc2 0x24a4154892d10ea) (w 0xd4413781631172 0xb6e473835306aa 0x239c1378977109e 0x105c65b46ad8106)) (q (w 0x22e449482a9172a 0x1f8e47386410cc2 0x2e543cb8121190d 0x17d433089e916ea) (w 0xaa442788e70fc6 0x20c46888b91252 0xbd23f1c27d125a 0x894182826d03d2))))) (q (q (q (q (w 0x13dc5cb866b00c6 0x26dc33c81390c7e 0x1fea31fc64d0dae 0x9b445081e9060a) (w 0x3ac1128063007a 0x1a7c5cb818501ca 0x18fc48f84c70242 0x1b5c2ef85e108ca)) (q (w 0x26dc32687970cf2 0x21d449088fb16ea 0x17d433089290552 0xd441aa83530c8a) (w 0x234404186ad0fc6 0x239c13e892d1172 0x2dd231fc0e3109e 0xcfc36e86ad8106))) (q (q (w 0xaa442781231143 0x239c1ab88b91252 0x18fc4168661121b 0x18fe46880e311ce) (w 0x25de1378ccb11cd 0x27a616e82e10c89 0x249c141828710ee 0x239c49689770cbe)) (q (w 0x234450d8b7e90ef 0x25de14f88e71172 0x3245ff8cd90bd5 0xdfc35c82c1065a) (w 0x25dc3068b6b0c8a 0x213c49680830fc6 0xcea35cc27d0c7e 0x267c0c289c919aa)))) (q (q (q (w 0x29c437686950d9e 0x22e44958a1b0756 0x2b8a3f1c12311ce 0x18345b5864504b6) (w 0x1ae4416890d0fc6 0x21dc14f884f125a 0x1984468827d0c7e 0x109432446b991ce)) (q (w 0x31405d82e102e6 0x5ca161c2c70586 0x290c06280bb084a 0x191432385e7056e) (w 0xd441ab882d0586 0x24b4468863f0d72 0x24a20b9c8e704fa 0x234414f82a901c6))) (q (q (w 0x2aa41d340e39172 0xc1c42780e104de 0x306215bc8b91012 0x384325830705e6) (w 0xadc33088091172 0x86c16d42b7909e 0x20b4404884f01c2 0x86e47382b706ae)) (q (w 0x1834495865b1319 0x2024183892d0c8a 0x239c15b83511172 0x234413e80e302e6) (w 0xb1e6238b568587 0x89449181f904d9 0xd0c4f0850f00c6 0x4840a489250302)))))))) (q (q (q (q (q (q (q (w 0x131c261840b0812 0x213c4bc891f02be 0x177c2f08465058e 0x25e448f86450bea) (w 0x1b4433c86dd0f2e 0xb0c4948c0d0daa 0xd441ab882d0436 0x20240708307056e)) (q (w 0x24b445c88d102e6 0x38c42788e704fa 0x4e433089a082bf 0x213c04184e3123e) (w 0x48c5374173899a 0x3ac01c86628303 0x48c59f818501ca 0x19e40b382490cd6))) (q (q (w 0xc0419f86e10d22 0x23ec1d683ab060a 0x239c45c88751242 0x6043308123099a) (w 0x213c4738173105a 0x139441640398106 0x57c473803906ae 0x9f449688d101c6)) (q (w 0xe6473884f034e 0x1912071c5f51539 0xe6401c415f8c1a 0x1bb44cf8ab68073) (w 0x5ce20d844282cf 0x6063ac867b156d 0x155a01cc38b0071 0x86e296853107ca)))) (q (q (q (w 0x19ac124c1311955 0xade0728ccc84fb 0x178a01cc039113d 0x1444161c5df0c16) (w 0x19ac33986a90f4e 0xb6e28b8346858f 0x77428885fb0bbd 0x32416042e18ebe)) (q (w 0x16ec1f3855485e7 0xe9e123824d0b7a 0x2e6a2aac5990b99 0xe22abc4d10272) (w 0x14522f0c89f072a 0x182e2c38a9100a2 0x155e09c8a0d0aad 0x18fe12782570b05))) (q (q (w 0x16a623185a90b99 0xfec1e2844b0865 0x178a219c7150e0a 0xd44324464b8a1e) (w 0x13940af4691899a 0x1ae664085968d53 0x2d623f1c7730435 0xe6444f4809857a)) (q (w 0x27a416c1a7109e 0x1ea4474484f822e 0x208a43bc8f710eb 0x2cbc159489f8612) (w 0x259426889388567 0xeac31886209173 0x1a2c0a048d18f56 0xeec24c41418cd2))))) (q (q (q (q (w 0x2cc1594669876e 0x9d41d742b3839a 0x1c62486c3050d17 0xdaa492c0ef16aa) (w 0x19aa1b5c2cd0dd2 0x9545ea46e98602 0x1564461492b84b6 0x113c3f6492d917e)) (q (w 0x2c124bbcb650fc2 0x157429f498d824a 0x27862688c1e9343 0x11842af82990b9d) (w 0x2a0c38187fe93d7 0x2a0c56588028e07 0x286e0068c12941b 0x3262537c60d063d))) (q (q (w 0xf042794a718b3e 0x2636269898c94ef 0x2a0e3f883090fb1 0x160a554c5431991) (w 0x14a44b8440f881e 0xfbc4e84529889e 0x2b8e5d6885e9597 0x2e52582c6630f01)) (q (w 0x148430e4b2f853e 0xc244e54b478a4a 0x22ea4e5c85d108a 0x52a48fc91f01de) (w 0x17c0b84b5589a2 0x2d665d88c5496af 0x46004800f0021 0x2d5a5b2c1391161)))) (q (q (q (w 0x2e40fa4b578702 0x156c2e741f5884e 0x3ce34380f296ff 0x5c2343c3e713a5) (w 0xaa45ca41f583ea 0x6bc0da87ce93a7 0x2e6e2258502972b 0x2e8625d8c1b0971)) (q (w 0x2eb633083090c45 0x19ba609c3c90a61 0x162c48b4c1b807a 0x106c0b64c1f922a) (w 0x227e44f883a9877 0x311e45b83091235 0x2eae44b83091755 0x314e196855d0c55))) (q (q (w 0x318e1c0837f155d 0x1d2a63bc4e30c8d 0x32060068009001e 0x178a643c1af1055) (w 0x2c3a64cc2a908da 0x27b2587c661035e 0x27b64428941120a 0x24ca12ec05f04b9)) (q (w 0x5b2655c95909a2 0x19ba12cc38504b2 0x104c1a74cb7827a 0x2fc65f885c89993) (w 0xc6265bc13b196d 0x11a437d43198d3a 0x1a760cd882688d3 0xd3a666c4d3104d)))))) (q (q (q (q (q (w 0x134c4434cd58b4a 0x87c1278a1a910f 0x23644438824849f 0x21040078c7299af) (w 0xdec1bb8be499b3 0x66c0d287ce99b7 0x31ce4208c7299bb 0x337e47084f710bd)) (q (w 0x2c0e66e8b030fa1 0x23c266ec19b167d 0x200a670c8130366 0x1fda671c1a70342) (w 0x31ca672c1a70366 0x21ea639c00f17ca 0x21ee007800d0012 0x1cf639e82531929))) (q (q (w 0x307e48e8c1f0c71 0x6f60de828f0769 0x288a673c4091555 0x12345e248419082) (w 0x33a62cc86d8978b 0x33ae3738a1112f1 0x6f266fccdf1275 0x4e449d41bd86f2)) (q (w 0x105c2e64ced91c2 0x26ba678c9fd19df 0x245f44cf387aa 0xdec5c44be9801a) (w 0x2da65b488d29713 0x26a44c9862f0575 0xaee2278545150e 0x2a1c3d584551789)))) (q (q (q (w 0x15144c983231622 0xb424f83dc978b 0xf762278806805b 0x161a24fc4590fa9) (w 0x100c3c947d583a6 0x1f3c22c88368f27 0x33d643f89348f9f 0x318a61ac1c91869)) (q (w 0x13e461f437386e6 0x2dee27a8b7a987f 0x2d8a631c4f119b9 0x195c5de4b6389de) (w 0x324e2758c92977b 0x2f8a5cdc6591735 0x72c35b4be383ca 0x2fb60e58bec8d6f))) (q (q (w 0x1efa61bc523186d 0x148c64747bf89f6 0x13ee27d8b60991f 0x262235cc5230d71) (w 0x13c436949898cb2 0x16c632e85b089e3 0xfd22b0c6610ac1 0x7641d343f58336)) (q (w 0xe9e0e68a7283b3 0x2632369c65313c1 0x194c31d498d89d6 0x155e27585568c77) (w 0x2d8a32fc65f1905 0x13bc5cd49e18cb2 0x1ff627a87fc94e7 0x2fca294c65d0a51))))) (q (q (q (q (w 0x19446044b618cb6 0x16a614985a896c7 0x2632275c4eb0da5 0x6bc31d46d38336) (w 0x26361c08a308c77 0x155a27ac4f51741 0x13bc21945578ca6 0x13be27c8bc68867)) (q (w 0x215227cc2531435 0x19a447d4a319816 0x1eb63d688de9737 0xf3e2968021079d) (w 0x9862c182610885 0x24e25d0c47b0985 0x6944f34bc789a6 0x30260e9835a97e7))) (q (q (w 0x2122605c44f187d 0x200261fcce319ca 0xaa0d9c8cb0366 0x327c4d24c83872a) (w 0x133453c4cdd8812 0x29e626584c908ca 0x338e06981b9023d 0x2d5c0b7837f001d)) (q (w 0x3396069803309ca 0x315a34ec69d1091 0x6e40b54c57846a 0x333666688e882d7) (w 0x33de0d781a71035 0x69c426469d8d3a 0x138c2634cf991ca 0x23b40d3885499f7)))) (q (q (q (w 0x23a45dd88e499fb 0x69c3754bbb91de 0x5c60d46eb90de 0xd543394c1b83ba) (w 0x3406271883a99ff 0x340e0e681cf0bc5 0x192a026c0550099 0xc4c345405588da)) (q (w 0x2a4c1288be28c97 0x166c3d8468b99d2 0x264c3768a9a8f63 0x33a657b88e49537) (w 0x10fa682c26f00f9 0x8fc1584d0788ba 0x342618986be8563 0x17ca685c3990055))) (q (q (w 0x2b62686c0c5018e 0x5243754d0f834e 0x209c0d687dc9a23 0x11c423441ad972a) (w 0x1b741ac855688d3 0x102451c8afc8aaf 0xaf423f85f29473 0x344e20284c2972b)) (q (w 0x14fa68ac4170909 0x4ac3314d17804e 0x75c6044127824e 0x2f362ac8bcc8257) (w 0x15f253fcc1714fd 0x28344594c09883a 0x305e67a8932941b 0x25724e5c0831395))))))) (q (q (q (q (w 0x12e267ac64f0ca2 0x1fca68cc0830272 0xd6443f4d1b80d2 0x347e56788e89a3b) (w 0x23a2690c1a711dd 0x6d43f04d23834e 0x6d447447e191ca 0x348c4284d258fca)) (q (w 0x348669088569a47 0x305a693c4a51031 0x1ef260bc8e906b2 0x305c22787bd9862) (w 0x182260bc083126a 0x247448788e519f2 0x30c60418b108c13 0x216422787bd10fd))) (q (q (w 0x1ef60418359034e 0x113c3e189f10a05 0xfbc3de88f11092 0x305c6188d210106) (w 0x20c5978c008f7b 0x2cbe0418d0a93e3 0x20c60c80df12e9 0x2b3e0418ace92eb)) (q (w 0x21243ee84510f65 0x347c24d8acf11ca 0x126c21085cd04de 0x320a3d9c0830836) (w 0x108459d4c018106 0x347e20d888a982f 0x346609c82171a31 0x20c694c38b0055)))) (w 0x1a57 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(21,1425502),(22,13826056343),(23,128106460790951),(28,117660227911766),(38,114363102224523),(42,111829881547431942942285874),(61,932325396946477086),(62,11806479192865622065184),(65,95),(68,1342130966025822218),(70,932350685579051038),(71,113808983597131),(73,37783396492972694723559456),(92,8117414157133615882380),(94,1040418382992457758),(102,703177750965524787600633831443),(107,455616342022563348727372857480),(112,963870386016215063),(113,1139543212648267893),(121,118477903405421912725274630),(123,53199119357155448965939336),(130,120960977592403),(147,117570471193471488559898630),(148,13651113095330943262770),(149,129202415288454),(160,1825580289944514897476308764278790),(163,707150362641645626),(165,1134987379708313724),(174,981886983952629915),(175,1139547611231649980),(179,11843327642267988451354),(181,56825306493165181198278796),(185,121509928059022),(192,13023919262985399754778),(197,1121528813870399654),(198,11585118260682304167978),(199,4722911480553876996152),(200,69823804979453883109982342),(213,9335137965575863779358),(214,105563586428961),(216,9150670557827942441133),(217,864793393237540897),(222,869295894763380881),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,911232676960712175905661231149),(237,127008023109774),(238,14905419600110310195234),(239,99515601338502),(243,194621209362531),(247,1324087979945549830),(248,1324114368224616454),(250,39216688545572549826014866463673000076),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(260,38690238436155800974491680),(267,1562782060006162458),(268,1058466322915647630),(269,891425031574052344718489354278),(270,139104932995265),(277,1751932143837470730),(278,133605830336563),(280,9187577560622870315189),(281,139104060145757),(283,423374102792110105),(284,837765199746654346),(285,1053944578930204810),(292,117570471193471488694116358),(295,128105185681579),(300,41875144472763757057525538908229812372),(302,71333560125763489681875089),(304,71335294263840300300902575),(318,16616688732437931716369072554770653190),(331,1085495067438088337),(343,11289668611578937106450),(344,2312442299146564760276648040136722),(345,282270278373146871828672757766),(346,38689869460746878073749542),(347,117570471175457090184601610),(349,38690238458684245210284111),(352,837769598330101906),(353,921139219441970303187357696050),(354,1058472916629209118),(355,4125806661722910743014263376384913609589063714),(364,126034796609696959604080660),(365,9335174031210683621558),(367,508966138500735008),(368,549957784193497929607120731413282958934050),(377,950361788171845811),(395,2028399433919380983149711151349784),(396,2434136759790973803798492227059736),(397,38690090848692410603995168),(398,1139544862318100653),(399,1099011914909565142),(401,66526762369056),(407,1116998273120780461),(418,139103993348315),(419,9335174031210683580598),(420,2711851),(422,4722789854223926640666),(423,1121528814205984976),(429,15772434602),(433,1540278906819895327),(436,16980541628),(437,2515266397298923009767857142906908),(439,1139547610761617589),(441,1139514620849135674),(457,1612398074918617126),(467,2028404386284037923462673126735878),(472,2535600817311215543840439949131810),(473,1040445326933483655),(479,129206508986510),(487,59485062437019639940397353020015837255),(488,132506722107595),(489,1139547611097432272),(494,927825093705998360),(501,846853145309238580850876645446),(504,1121528813870309583),(506,562982392370028573),(507,1486237360290619402),(508,1486246156383641610),(509,1486246157188947978),(519,1062978719373934731),(533,86441553801713007995387935),(537,67797402372312751034125638329254297610),(541,132506923581647),(553,36271648796553706618806312),(563,851282596369686674),(564,2332724718724998235238793394339846),(570,12470404365078758055954),(571,12470512451469814947858),(572,12470512453668838203410),(578,1089992070801309898),(589,105563720646689),(591,13577366650333239312401),(592,1666447868322136114),(601,1139547611231641815),(608,8855274911783164182555),(618,86871082803233),(628,827018908498869183998549639238),(629,68727262109756),(630,1585335794150318160),(631,465561775529117575924014466722377843097634),(632,38689020788883260604366870),(633,1540294300586926150),(634,57491443542417847953778846112267059206),(635,10551947470165694996494),(636,130304208887976),(637,3210048751038095417370),(638,23879015370781403396653070),(645,316932297315501115712523730970),(648,194620672491619),(649,194621209395299),(650,986402131404865678),(652,15705358563),(653,16242229475),(654,16242262243),(660,4169432585602442068000),(668,1080977172481056822),(676,2974031),(681,1058466873409249419),(682,1139543212648169648),(683,126039482375444899868139551),(688,35738154893343),(689,1117025214578606288),(698,9335174030106943537182),(699,562985691509047338),(706,37782289530698984778358806),(713,1639371844329750572),(714,1639378441399517228),(715,1639378441600868396),(721,7121262966551994310710),(724,16174653585),(728,4169432586699873189905),(736,104575551798932480008347677),(737,711654509138894875),(752,14362820694),(760,9003105606938620502163),(771,13724918087124272185396),(772,623987673857923992202624065584),(773,8670987648569691422859),(787,133605361377434),(797,563001634830352413),(798,10884029392041627942946),(799,129206173704365),(805,96718788480624495413166097),(806,28992077918),(815,4237577169922119083631047376055497164277121058),(817,14351864145614343323654),(818,132502963200081),(819,14499438098204019736582),(820,1540282755446235158),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,3449143),(827,309519165923712737481087778833),(828,3514655),(829,3547451),(830,21270183513565901537836806884918157372),(833,193138594659002634868287946758),(834,3481873),(835,297140974715045566830726365236),(836,3514649),(837,626472622208528154501192302766),(839,3318043),(840,1139544861981777981),(841,3547421),(842,3383583),(845,233104854622302),(846,105563720744993),(847,4722789838828884672534),(848,14499591230488700059682),(849,14647165183078376472610),(850,14794739135668052885538),(851,1769969634775728194),(852,1139547611231387805),(853,3468402252761268617248),(854,3408000),(856,67963555842068352477073370509482319890),(858,3350823),(859,30225285546889652440727562),(860,37480832969646964994277410),(862,15772295338),(863,277328793864097631546246447120),(865,544759813427198308464242081834),(866,3186995),(869,3350835),(870,3187015),(871,3383607),(873,576510782163099670),(875,3547447),(876,8707921672960638042284),(877,10551893412126692425745),(878,3416379),(879,111829918476942290041921591),(881,2596381189803045151770248386699281),(883,1540294300586926102),(884,960671696029278924051612762146),(885,7084261373319203307553),(891,3547457),(892,3219787),(893,247613397955916365074981273606),(894,3252579),(895,1787984033285210178),(896,3252597),(897,1116992773347090489),(898,1837523629186285634),(899,3285329),(901,3318091),(902,3187019),(903,3318099),(904,7674759853358191853704),(905,1824012830304174146),(907,3383631),(908,10551929453568162258970),(909,3481935),(910,3514703),(914,1035908187906162790),(915,3187027),(917,1089951383434608754),(919,9150679567226556440774),(921,9335137998015349260457),(923,3514711),(925,1504264403250921486),(926,1094503917571096749),(927,12953501750),(928,118211392684167),(929,1085496717980590253),(930,307039356319764441765111152668),(932,4722888963654916227154),(933,1080944184179867760),(938,100067437764751),(939,1878064824006098994),(941,1116972981198831736),(942,1053922586415644778),(945,3383655),(947,4464634540575400001568),(948,123615100291544634567647238),(954,37783396492999086157127754),(955,3416427),(957,32342381650910976496230442),(964,11806479192865622130736),(966,936862532081139847),(967,16980254908),(968,27808651491856696322809878),(969,1090000317608321238),(970,8892389116448727556303),(971,3416435),(972,35063092006408789468790858),(976,576504185093308433),(978,11806479223652350337056),(980,8389353504),(982,5030498134089692000425592370954272),(983,576508585757302815),(984,1117025214511497423),(985,4888607949871474802586450868019259),(986,1044962122311327951),(988,14631461015),(989,114859759342597481028821024),(990,39881586497194622075508374291788455995),(991,26296202859679909463449614),(992,123616834470152191827386402),(993,12765561280205473407007),(994,819750800968704143),(995,28455207006),(996,1089992070801252439),(997,139104597410001),(999,1080949682140225564),(1002,8670987639219748421766),(1003,122407096840658888262115334),(1008,927847086018904097),(1009,1010267275345448851108805279782),(1021,11437499272096421175334),(1022,12765628834750780792858),(1028,1094498968963309715),(1039,100949254004974105169363023),(1040,139104395591825),(1046,117653516066849),(1056,76473745663672969002844328),(1057,4612231017210527318076),(1063,62870046267198069988769932),(1072,129206509232273),(1073,193519415730207),(1075,819735405792378934),(1077,837749804301860922),(1079,864771402066083904),(1081,927840490828922958),(1082,981890280272166944),(1083,1135026965750218784),(1085,981883686357368922),(1087,14020088508102268911676),(1089,96718788228419618752167965),(1091,12765628834200219279389),(1093,132505983910064),(1095,10551929453568162258958),(1097,1135006073687965820),(1099,819754099772031030),(1102,118211661652110),(1103,9150404801458388541468),(1104,576493741612089370),(1105,13651113095330338922551),(1106,100067302621214),(1107,12215115830),(1108,932356186829086859),(1110,129206643671210),(1111,32039412249651836778307590),(1116,1135043460169924701),(1128,8357145077019869316715450512900128),(1158,96718788228417418722279441),(1167,8043744286519219970071),(1170,26296202859679909463449626),(1173,1121528813870096557),(1174,9187527987483609186358),(1203,1288059732078305294),(1204,1504246261309063238),(1205,1504264403250921542),(1206,196819561537603),(1207,196819561537571),(1208,1585329197416046624),(1209,2629919),(1210,316932297315483092517182980121),(1211,131955220938833),(1212,10551947470165694996502),(1213,708176663915671796788658446358),(1214,139103993290962),(1215,113813010653326),(1216,113813010899089),(1217,3449209),(1218,3088705),(1219,28723126303),(1220,4464634535076902141984),(1221,1139547061341700304),(1222,139104395567261),(1223,8486484160886587252763),(1224,12214255646),(1225,27717009502),(1226,3088695),(1227,576527280542302264),(1228,299613227610234528381664591906),(1229,132506923425990),(1230,70375053066272),(1231,3383611),(1232,1121523314097201318),(1233,1080950781651853342),(1234,120960977551507),(1235,3481959),(1236,7584055375),(1237,576527279736995896),(1238,1058466873409683663),(1239,1117024664487215302),(1240,1044962121573064870),(1241,3547423),(1242,1080983767806247005),(1243,28723642462),(1244,86441553801716306798895135),(1245,8855139778499468304443),(1246,1441187618913452057),(1247,10551947473466041819150),(1248,13893157006),(1249,98416425255046),(1250,15200662103973998108704),(1251,1094477525801844870),(1252,11437526296992653131814),(1253,614073271440088705760091176990),(1254,14020088512500382261301),(1255,313091682872998208164800610350533086134406),(1256,1558314196654440474),(1257,38689869402176441069002778),(1258,2629947),(1259,37781330205429911647502367),(1260,1139543212648366288),(1261,1139547611231568050),(1262,37782916783059432370339869),(1263,13355924648406880313355),(1264,1585333594590093344),(1265,3514721),(1266,2892097),(1267,1585329197549879313),(1268,139102986346675),(1269,1121528812259319953),(1270,72539681625892216029675560),(1271,3383643),(1272,601677549331022881359477039130),(1273,1139544860908757149),(1274,2580767),(1275,105565599572026),(1276,1657386792527921231),(1277,119859653386330),(1278,1040449725382910154),(1279,28186771550),(1280,120960977592474),(1281,139102919450778),(1282,106115086336030),(1283,132506990280849),(1284,1121523315976298665),(1285,2629943),(1286,9150449851754151936057),(1287,3449175),(1288,2810143),(1289,28412966809682179250143254),(1290,3383639),(1291,2547999),(1292,2810191),(1293,98967590625448),(1294,4722758340022389440534),(1295,3416445),(1296,1747451636638875714),(1297,1139547611231699122),(1298,4722848418613416312911),(1299,1094504467595583658),(1300,13577366650333239771215),(1301,2892111),(1302,3416411),(1303,4722726814275510779936),(1304,8486430102296889712670),(1305,100059853537310),(1306,16644571265),(1307,1085494517078286505),(1308,1058466322848465050),(1309,1134992872366907451),(1310,4612109392529710120989),(1311,13208413754460270542886),(1312,8486470663288824971407),(1313,8966135548799832473746),(1314,8633787858466026315806),(1315,8929278060856559296542),(1316,114852675792886373519163437),(1317,8486470663288824971398),(1318,1058470171138973869),(1319,132505111175335),(1320,9150670557827942449320),(1321,8486340030308973068315),(1322,4722789838828884639758),(1323,3481969),(1324,129206173802669),(1325,1040445877024571527),(1326,3449203),(1327,3383667),(1328,1044962122311000233),(1329,1094498968963571890),(1330,3039543),(1331,968387732895285383),(1332,37783396492972694656450592),(1333,1139544862318485692),(1334,113812742193233),(1335,9335174031210079535318),(1336,139103993192618),(1337,1585333595462557769),(1338,2028404384168011861222355525255174),(1339,1540340481685938263),(1340,542278793643060786316869632022),(1341,9298275992726473170974),(1342,4612194984016132948048),(1343,916142128071627735384957280306),(1344,8486466158039661658246),(1345,9150404794861318774800),(1346,1094498968963571893),(1347,544999334170386526),(1348,73450582456316567458594962),(1349,13208413748962376736809),(1350,129207784136843),(1351,1058466322848465038),(1352,129207784038539),(1353,1139543212648317098),(1354,563016481593081912),(1355,96718788228419618215272465),(1356,139104060407925),(1357,626464155521392693809531781152),(1358,1139544862318485724),(1359,9187573052624927580329),(1360,139104933011644),(1361,7084261359569871495198),(1362,13651108582383788974135),(1363,139102919475402),(1364,132502963167313),(1365,8670987639222433071242),(1366,1049465169229701254),(1367,837768498281513018),(1368,1040455773166624934),(1369,3481963),(1370,139104060407989),(1371,11585073225236054728730),(1372,13355960682153647882282),(1373,8707800051580771631158),(1374,810742502202261534),(1375,132506722107441),(1376,601707171482019217629267410998),(1377,2535581007851665260734022372622370),(1378,1058466323049865370),(1379,8296213655892576140887563882840074),(1380,1657386792527913033),(1381,12765709907790410670106),(1382,12886204480),(1383,562985691509030944),(1384,5050916748228279681007576045543456),(1385,3449191),(1386,1040449725315760270),(1387,114363102093451),(1388,864790096045736000),(1389,7084252354570109820987),(1390,12885426206),(1391,14698561690),(1392,968389382498336903),(1393,1135026963468754974),(1394,8634112159971199967296),(1395,1914089222441615402),(1396,138555110105277),(1397,1139543210836074669),(1398,16175136944),(1399,1094495670428213395),(1400,38690090862203211298045984),(1401,16913006721),(1402,1094503917571063974),(1403,8486466149785069477952),(1404,132506923630737),(1405,139103993290906),(1406,1058466322915647686),(1407,1089992070801309903),(1408,1139547610761887925),(1409,86871888756769),(1410,13466420430076284846086),(1411,1117010919182352567),(1412,4722789871818260496410),(1413,2842911),(1414,2535533952831065964220534805897230),(1415,423374103060545565),(1416,70375053164576),(1417,1139547611097538780),(1418,118211594018951),(1419,68725584314442),(1420,1099011915513651410),(1421,1292566082363932698),(1422,139104597278893),(1423,232749654376493142173167042574),(1424,1094503917638443174),(1425,7505387856700126030729720984199195),(1426,127008760971335),(1427,13356005721448725102666),(1428,1121528813870252208),(1429,968388282986668167),(1430,247615514129579594972783525894),(1431,159),(1432,120406858768467),(1433,34458149440711615975153682),(1434,13208386729564038815782),(1435,16175136989),(1436,35738154827808),(1437,1094504467595583709),(1438,4722726788434101485590),(1439,86441664356061815668711446),(1440,1040449725517127830),(1441,1044962121035858055),(1442,1562819445750726688),(1443,206716776947813),(1444,127008761233447),(1445,1139540462862180509),(1446,139103993348303),(1447,1058466322848104590),(1448,1139543761330290895),(1449,11584848044704326213661),(1450,9297816614570505773147),(1451,76472675437228434505547921),(1452,2535548816574497813508442351271970),(1453,1035948325181456591),(1454,1139539913509036205),(1455,576512435457097757),(1456,4464535439940503601184),(1457,4612194984015461744688),(1458,6863008500583537827867),(1459,138553096110173),(1460,981886983817895994),(1461,1139547611231781084),(1462,1058472370632261839),(1463,1139543212648366256),(1464,38689094625413994817773590),(1465,1873567820039290912),(1466,27918336094),(1467,576529478088654877),(1468,75264524642109965081100456),(1469,12322906976431257542726),(1470,921139219441970303187357958226),(1471,1085494517749383337),(1472,25569525854),(1473,4722929496601989464156),(1474,15200693646216236204092),(1475,73450730012249808406995078),(1476,1139544861915488429),(1477,1044962120431968425),(1478,1040449725315375251),(1479,1139547611231781052),(1480,7600878270131204579382),(1481,8486321992267675230262),(1482,1094498968694874259),(1483,4722789853673566847002),(1484,1121523863249158325),(1485,1540348726613663766),(1486,8633787863964255625246),(1487,4722789852024635015190),(1488,1094495670428688586),(1489,113813010128967),(1490,51683221053465),(1491,1058466322915647623),(1492,11437373169657520111647),(1493,74960116241692341310070841),(1494,1693419987324641335),(1495,8523413693231168536710),(1496,123617277192009961460531234),(1497,8929282601847367581903),(1498,3514715),(1499,990912328102027403),(1500,11437373169657520209951),(1501,7018293144695921616952871096942618),(1502,13577348635934797389872),(1503,1035945575999725770),(1504,8892141388778314014750),(1505,307044495029306091031178526772),(1506,21270163250965454835942612282580156448),(1507,1117012562409136157),(1508,13208413754460270772294),(1509,1139543212648267957),(1510,9187564043226314358990),(1511,13355924648408021327914),(1512,139104060317884),(1513,1040455772629491847),(1514,1121528814205984944),(1515,1896078671618916402),(1516,1914091969341636678),(1517,132506722107533),(1518,614090803705735664514888999083),(1519,1135043461848514770),(1520,13651113095330339184727),(1521,9335169527061702738093),(1522,124806650757288),(1523,2028456387322359815825276063072266),(1524,98967590600871),(1525,120410080518298),(1526,30225396254380090508771338),(1527,12322934004626561294410),(1528,109416679050727388246532170),(1529,1585329197549871121),(1530,1099011914909573335),(1531,990912328102273181),(1532,9335169527061367193780),(1533,123616539322239865447612450),(1534,1878064824006230066),(1535,1139547611231748280),(1536,183),(1537,134156726722611),(1538,17780452892579304667063722362439794722),(1539,1121528813870358736),(1540,129207784579274),(1541,12322934004626561294350),(1542,11437499272096421175318),(1543,15200693613226860347424),(1544,1053941280395296874),(1545,13208332681419566997542),(1546,120410483581070),(1547,133606435250397),(1548,96718788228420168440864793),(1549,16616688715104353277841031299877453839),(1550,981870484633411611),(1551,7707939643711617773674649356976188),(1552,14020592919508079771740),(1553,15975456864322930016288),(1554,936862535503978671),(1555,940873120095320660024565923891),(1556,1139543212715114672),(1557,1139544860908806301),(1558,846849518089057877544720253000),(1559,139104395690160),(1560,8590688288),(1561,2028466291749552967052931537059858),(1562,1819518574713471015),(1563,33853944816845430396043308),(1564,2271889873848535090615370251567138),(1565,7711459685072970612876),(1566,837769598330101899),(1567,105563720712225),(1568,6936696433977169379421),(1569,1950094376806318105),(1570,14942425704639981224002),(1571,9150512902143969075257),(1572,96718677800186443045756969),(1573,1139539913106604205),(1574,19940793260981850140194676532354359330),(1575,1139547061408858332),(1576,3039579),(1577,1121530463137374361),(1578,15053106169082238533698),(1579,1058470171944280203),(1580,1139547611231781083),(1581,1139544862318485723),(1582,129758144512221),(1583,1324114368828596230),(1584,901329760961728956335557001259),(1585,1288061931101593622),(1586,1324114368224616471),(1587,123617129618052973334986786),(1588,9298276039463637147858),(1589,931039717589282765553613455432),(1590,9335169526511544615120),(1591,63145794043468081231188187460934246448),(1592,8670956117324985655441),(1593,8966099522201434030248),(1594,114363102445583),(1595,1139540462795194525),(1596,15906595026),(1597,252569993078367505851036745734),(1598,792729752825061391),(1599,139103993299132),(1600,1080962878159519856),(1601,1499230),(1602,1139547061408899292),(1603,927827290380312609),(1604,120960977158219),(1605,1914089222441812010),(1606,1040451924875935951),(1607,33853944816827836330737698),(1608,132505110683753),(1609,12987070839973459787793),(1610,1094504467595583690),(1611,1058466873409659027),(1612,111829881506892948957519927),(1613,132506923434160),(1614,576522881019273248),(1615,129207784677578),(1616,139104597450972),(1617,262473513392650549699564290058),(1618,8117553798961654456474),(1619,4612194984015730294826),(1620,132506923581659),(1621,1135035763588415581),(1622,968389381894381703),(1623,827043686533885362014318616646),(1624,120960977551443),(1625,576512435524599840),(1626,8670956118424497135763),(1627,122407096840672632358789126),(1628,1121530463808970936),(1629,96718788498638895130804256),(1630,132506923425962),(1631,132506923524266),(1632,193528072773663),(1633,1094507216374653147),(1634,3539072),(1635,2629760),(1636,1121528814205984971),(1637,576496490458251296),(1638,981890282352779328),(1639,35738154893344),(1640,792729752825872427),(1641,792729751214448679),(1642,1139547611097522384),(1643,856725236208822013031818412063),(1644,73450582451812417672675496),(1645,1139535513248047272),(1646,1058470171944542355),(1647,708177872841491411418101317646),(1648,1080969473886650401),(1649,55616380669045303061651592),(1650,626446022704158281875865084041),(1651,71032730817082911062605962),(1652,8486466157489234174016),(1653,34759975013187609233186838),(1654,9298140900131283918875),(1655,132505111453872),(1656,8892371093253386789040),(1657,9150666051479267893455),(1658,136355549028477),(1659,86871888109601),(1660,927847086958428193),(1661,1139531116342124698),(1662,1035933478015516705),(1663,1012665177679282912195445588002),(1664,9335169515515353694236),(1665,203417369329699),(1666,11806713413031996907552),(1667,132505044336838),(1668,20106845313730116569565395107298164752),(1669,1302622),(1670,133605830647955),(1671,7084360466806669058079),(1672,542275771476216340261331058721),(1673,120960977617035),(1674,1090001416717295830),(1675,1044962120431689863),(1676,27808651527886044909617183),(1677,9297807599670978142223),(1678,114852565058373786924490811),(1679,16175046832),(1680,1053947876525031457),(1681,981890282486972449),(1682,981890281547448353),(1683,1135044009724444696),(1684,1581150),(1685,193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34b620d84210ac5 0x34be20a863f1a3d 0x307e4728359183d 0x18da33ec0830cf9) (w 0xbe2116c33f045a 0x32ba698c30b03d6 0x774498870b078a 0x16242c886031676)) (q (w 0x197c31c8637089a 0x1bdc50f871d1892 0x13343268b75136e 0x21e449788fd0ace) (w 0x33d40418359121e 0x1d722c8c939126a 0x2e7442c464d80e2 0x1c2e64188ba8cbf))) (q (q (w 0x222c1378d0b0c11 0x2e0460f46098106 0x2bcc20d84cd0c12 0xe6a304c083182e) (w 0x320c19887b3051a 0x20c20d888b165e 0x1ecc59787bc8f67 0x305c57984cd0c12)) (q (w 0x155c0d38b728c13 0x26aa3d9c8f510ba 0x158c60f47bd8612 0x20c5798b75143e) (w 0x254c15d89489677 0x19f25c0ca250106 0x257447a895706b2 0x19f657985631702)))) (q (q (q (w 0x17b4038807703a9 0x18dc09085f50326 0x6546918d25045a 0x2dd458886dd143e) (w 0x2cec33e88e906b2 0x2f7c23287b908fe 0x8b60418af30a32 0x1c403b847f0255)) (q (w 0x4843f081931482 0x2bcc26689f11622 0x3e404188e506b2 0x155c5b94077836e) (w 0x239403b884d19f2 0x1de0418af3099a 0x1c411e82390b05 0x64c3f68c370732))) (q (q (w 0x6d4300863914e6 0x241450f89e30242 0x26dc4f88b1109d6 0x159c19889a916ea) (w 0xaec476423d8106 0x2bcc11e863791e2 0xd6431b423d8106 0x8f60418af3047a)) (q (w 0x158c11e89a912b9 0x12ac26681b701f2 0x6de176853081f3 0x216211ec0830f65) (w 0xaec5ba88f10aae 0x8f42b187a919fa 0x1dc07c808315e6 0x1054210841b099a))))) (q (q (q (q (w 0x158c2c840778956 0x1334116807711d2 0x1824210841b09ce 0x3e61ca88b280ef) (w 0x12945978c3f1621 0x20c2668af300ee 0xcc05340779a56 0x243c2278934845b)) (q (w 0x139e69588f6847b 0x171c46485430f79 0x155e0418965072e 0x20c0d38b450f85) (w 0x155c4d4895e8b23 0x25641f7859110be 0x24ec47b8af3123a 0x26a42b1895e8aaf))) (q (q (w 0x24742668557182e 0x155e03b84210836 0x13342528ba51031 0x20c03b88f70aae) (w 0x20c01540779a56 0x213422788588aaf 0x1646188866a8ac7 0x23c2304c0730dd5)) (q (w 0xcfa31bc65d0cc2 0x28d4618467d8b86 0x1ece26683990d3a 0x34b23decc8711c9) (w 0x1ecc01547e1982e 0x139403b47b38106 0x26ec47847b38f66 0x20c69487b29377)))) (q (q (q (w 0xe0c12a888a8f67 0xd3c28c8a2305ba 0x1dc30683690662 0x27c63d984210836) (w 0x140c3de844f19c1 0x1ef604186370a0a 0x170c33e8c030971 0x1d344f787590cf6)) (q (w 0x1ef401583990106 0xd4425289f10973 0x1dc3d9860d06d2 0x20c6948083099a) (w 0x1aac1378d1e93e3 0xd44266882f0352 0x202c03b860d06d2 0x20c47487b3094a))) (q (q (w 0x26f4183870a94e7 0x1414385c7590dee 0xd4426688e913f6 0x6a403b860d06d2) (w 0x27c4252880b105e 0x24d24dec0830f66 0x243c4de821d1352 0x1dc3d984cd13e2)) (q (w 0x17024dec07709ca 0x1aac413812f042e 0x1c40288193032a 0x15d412f829d0472) (w 0x17bc23287b91a32 0x9bc5f2822505ba 0x157c2be858314b2 0x183419889d90aaa)))))) (q (q (q (q (q (w 0x183425c808306a2 0x1c60418351094a 0x1c2c3de41939a56 0x202c1a888e914e6) (w 0x108420a8193094a 0x26f430683690836 0x20c3d984cd00ee 0xf340938164842f)) (q (w 0x1c343518caf01a2 0x92c2ca87810f06 0x295c2a189f90a52 0x1d4c5ff86930e2e) (w 0x80c19487590e9a 0x24d443d844f12e2 0x85c10e8b8906ee 0x202c41789310352))) (q (q (w 0x23f44978879121e 0x108420a83510326 0x133460b83690836 0x129403b860d0c5a) (w 0x20c4de85670f66 0x1b8a03bc07709ca 0xe44469412788a2 0x49e04181268327)) (q (w 0x211a10bc7a911c1 0x232c10b81a70732 0x1dc0c9839100ee 0xa6455741938aae) (w 0x34a40c943778526 0xe442ab41938106 0x17060f989a08973 0x1aae1ed81f90a81)))) (q (q (q (w 0x221a093c1a5024d 0x20c1cc8847168a 0xd441838c428dc7 0x14141b488010eb2) (w 0x20940d784cd094a 0x1b8c015470b8106 0x234c2668825035e 0x139404189f71196)) (q (w 0x1dc46c88cf0326 0x15143d6402b9a56 0x196426687e111b6 0x235c41281af11be) (w 0xac0418077182e 0x237c45888cb0612 0x13940c946e380ee 0x1c2a371cd2b0dc6))) (q (q (w 0x13944fb88cb0c1a 0x3440b2470b9162 0x1e0c33186a3025a 0x92c2ca81ed0f02) (w 0x150c29482df0a5a 0x334101832917fe 0x336c0d486930ec6 0x20043ac874d06a2)) (q (w 0x2094252850306d2 0x234c434862d099a 0x143430688cd11aa 0x236c227865d11ae) (w 0x1c2c2728083043a 0x159c371834705b6 0x1dc46788b10056 0x1e0a015c4b90326))))) (q (q (q (q (w 0x69c42e40cd8dfa 0x4b60d3884481a3 0x21020c9c0831611 0x300401541a997ca) (w 0x18c0f4826c8057 0xebc0c382f904de 0x20c37b89b30dae 0xb7e0418af0843b)) (q (w 0x61a0c1c0830305 0x20c24941878106 0xd1e04185088653 0x612249c0830a09) (w 0x20c0c441858106 0x12ee04184ba8313 0x141a25bc083096d 0x20c28145058106))) (q (q (w 0x125e04184968a07 0x125224cc0830931 0x20c25e44958106 0x141e04189c4897b) (w 0x10da21ac0830869 0x20c21c44378106 0x14260418a548873 0x2c7a294c0831479)) (q (w 0x20c58645958106 0x1b8e04189e68d47 0x2cfa37ec0831529 0x20c5cf470b8106) (w 0x1d8e04189928e1b 0x27fa3d6c083132d 0x20c4db47b38106 0x1ef604187c68f73)))) (q (q (q (w 0x2e5a358c0830d61 0x20c1f547c78106 0x1a7e041869e87d7 0x27723f0c08315a1) (w 0x20c61648418106 0x264e041899c910f 0xad24cbc08314f9 0x20c3a442b58106)) (q (w 0x1d9e04187668e93 0x8da4c4c0831311 0x20c65942378106 0x26860418a86933b) (w 0x210a4dbc0831705 0x20c2d848438106 0x26f60418b608b63 0x1a6a191c0830645))) (q (q (w 0x20c653469b8106 0x27760418b62938b 0xd3231dc0830c75 0x20c334434d8106) (w 0x279e0418b0e8cd3 0x2f124e9c08313a5 0x20c0c749f18106 0xaee04182ba831f)) (q (w 0x2dda4d5c0831355 0x20c5cd49ff8106 0x29560418bba947b 0x3272104c0830411) (w 0x20c18d4a598106 0x284e0418a128637 0x29e2539c08316e1 0x20c5f94a798106))))))) (q (q (q (q (q (q (w 0x2a1e0418b5e94fb 0x22aa041c0831535 0x125a54ac8f30716 0x183c66c4a9b8e6e) (w 0x18fc2e64ad1863e 0xa0c2ab459d8b3a 0x2bc612f85568c7f 0x22fa584ca110931)) (q (w 0x1efe49188550f7e 0xe2491c3ed096d 0xe644554b0d8712 0x30044624b0f90b6) (w 0x2a5c4b981849623 0x102c3954b1f8246 0x16c62a185b08e57 0xd1a59dc1230309))) (q (q (w 0x1bea59fc6950e9a 0x1bea5a2c489016a 0x2d02247c48f0156 0x28ac28246fb88fa) (w 0xd3c12b8b289457 0x43c055818284af 0x69c58740ab81b6 0x1ee44f18502961f)) (q (w 0x2c3c54a4b5f8cb2 0x26604c8174961f 0x6245b0c9b31989 0x2dc650f86ac96c7) (w 0x1840b6811b014d 0x2dd637388e896e7 0x12f250cca190871 0x64a5bbc5e318a2)))) (q (q (q (w 0x2c240c44b8188da 0x2e2623684bc9707 0x12f25cbc2870aad 0x2c142cb4b0b9616) (w 0x1c7c4d98184960b 0x2e6e3308ad88e3f 0x32841cd84151849 0x2e76198863715e6)) (q (w 0x190c1ca8aeb0539 0x171c312855f173a 0x18dc579845d0b9a 0x18dc57985a5165e) (w 0x190c1b88b9a973b 0x27da1b7caf306de 0x18942af836f173a 0x18dc22e85a50b8e))) (q (q (w 0x23b21b7ca3515e6 0xd3c5b64b9d8cc2 0x19844774b6d88ba 0x2ad45758b9a973f) (w 0x236a5d2caf30c8e 0x19844794bbb8552 0x28465088494978b 0x27ac57985a51749)) (q (w 0x27ae51a836f0c6e 0x2e961b784610c6d 0x222c5f9c28d0aad 0x18dc1b78ba513d6) (w 0x222e17e839a86df 0x27ae1b7866111c9 0xb0c19c84ff0ff9 0xa0c3808b9b0592))))) (q (q (q (q (w 0x89c2cb85570f06 0x1ddc3cb8b7b179e 0x1dac3b2871d176a 0x1864579862d0a56) (w 0x27ac31b85af146a 0x11cc25e43398a1e 0x1e043c28663196e 0x72c11482270b2e)) (q (w 0x1d945da8777179e 0x2dda27fc3ef0ed6 0x2c12239c473055a 0x1ff2380c229044e) (w 0x2ed4348c3410d22 0x2f3c3bf877d0cf6 0xfbc31684730e02 0x297424685dc8ecb))) (q (q (w 0x2f3c23587790ef6 0x4ec33187011442 0x13fc4b78765027a 0xce41db83c5079a) (w 0x16bc579862d0a46 0xce628789eb0c6e 0x12c45be848d0f31 0xf362b6877914ba)) (q (w 0x1a4227fc66111d5 0x11ca2eec13d0452 0xf3425b413b8276 0x1e9c382846b097a) (w 0xf142ee813b0ce2 0x25bc296852b0042 0x19ec5698bb512da 0x15b43bf87790efa)))) (q (q (q (w 0x150c312855f0672 0x143c2d285cd0b8e 0x186431b8af30c5a 0x27ac1f784ff146a) (w 0xc7c03b8ca08277 0x27ec09d8bc50c1a 0x18dc51a836f15e6 0x1dc26f83d280ef)) (q (w 0x28d45798b9f0a32 0x120a03bcb9d0c6e 0x146c2f7800b00e2 0x27ec16e825f0472) (w 0x190c1c185830afa 0x139420a84df1a5e 0x15541e98625099a 0xcc403b859913b2))) (q (q (w 0x18dc51a836f15e6 0x1c425c89f680e3 0x1de131855680e3 0x28d45798cd500e1) (w 0x2c045cd40718c6e 0x28d45798283050e 0x2c4c2e4413b8c6e 0x106c2ab841d0276)) (q (w 0x2bcc51a863700e2 0x934122834080e3 0xc7e3818a0c8277 0x10d219ccc011165) (w 0x169c5a5436f8e3e 0x4e458584f6878b 0x11ae3b18c0e879b 0x2f42239c63f0b99)))))) (q (q (q (q (q (w 0x104c2be44838b32 0x34bc128864689ff 0x1eca128c5a71526 0x14122eec5df14ba) (w 0x67c4ba4637899a 0x1c7e52b87bc8d23 0x2223b2cc4711c9 0x90402283f90692)) (q (w 0x2ed41a1833f097a 0x178c3ce879b0cf6 0x1cdc24c43498272 0x1d5e3ab86ac8ed7) (w 0x1de60e581cf0ae5 0x12f40c484310931 0x1dee23085cc8863 0x2923becc231989))) (q (q (w 0x2c323bfc0790062 0x1e0e41688e7070e 0x124a3c2cae70f79 0xfbc093479989a2) (w 0x18423180a6824f 0xb8e1718b988ffb 0x1ef201cc4b90071 0x1d8c5c2482d9566)) (q (w 0x30524b6c58b0ca2 0x1164282497588be 0x27de166866c93d7 0x12f24fdc44f068d) (w 0x184c1b44a0d8bb6 0x127e13c849e946b 0x86a573c2111871 0x1c743dc4af385da)))) (q (q (q (w 0x2c2e3aa8444960b 0x131a3c2c3ef0f09 0x12f21a5c5e90696 0x2dc431c45e987de) (w 0x2c4e5e488ec961b 0xf400b822714e9 0x19e434f81850682 0x2d2e35686dd0f72)) (q (w 0x1cec01d801b0cdd 0x2c1440f4b7192d6 0x194c26d899c903f 0x2a6e54d87b896ef) (w 0xb5453a4b7d8792 0x43c1078015048e 0x61c08883af0156 0x83e1ac8b0c8157))) (q (q (w 0x164216ac5f7136d 0xeb41d5827104ea 0x26de59683288b23 0x110a53ac4571441) (w 0x6644414b0d882a 0x2ae05583aa9107 0x15ca596c0710d59 0x247c4284573905a)) (q (w 0x232a416c4f3092e 0x21225c2c8df0612 0x236a5ccc07108d6 0x177a5cdc9350272) (w 0xfc3314b9d8bee 0x7842d38a50973f 0x2e9615487c694a3 0x32ea328c6510f71))))) (q (q (q (q (w 0x240a505cc0d1416 0x2f161dc83bd0ada 0x2c3c4b083090635 0x23141c588f300e2) (w 0x29cc49b4bd1872a 0x129440a83fd01be 0x2c3c5e8845f0886 0x23141c5807100fe)) (q (w 0x216c1c888dd072a 0x15e411d4bd18732 0x8ee136804d04a6 0x173c2e683d5155a) (w 0xa345958443088a 0xe445e8895b08c2 0x155c129c07f072a 0x197422c89928af3))) (q (q (w 0x15e62bc87ef161e 0x131c4b184cd1a39 0x864232895519f6 0x48c49b84991072) (w 0x1c6421580ef0242 0xe541cc88c510b6 0x126622283c1161e 0x158241cc40317d5)) (q (w 0x216c2528815060e 0xd641ca88c5165e 0x2056455838b11e6 0x11242278b2912b5) (w 0x1d3403e826f068e 0x2df44a687630dda 0x231440a892901de 0x22ac1c5839511e6)))) (q (q (q (w 0x20565878b2f10b6 0x181a4a6c59b16d9 0xd641078635091a 0x30c2556c7630f6e) (w 0x13341ce8071161e 0x2db620d89fc9657 0x16f23e4cb2b0f91 0xd443238589089e)) (q (w 0x1d8c66589630f16 0x23745878919159e 0x2cae595839d00e2 0x15e459547c98f92) (w 0x1f263e489290af3 0x26cc49487191621 0x24dc09c8cc50af2 0x2cbc42d8b0f0f92))) (q (q (w 0x15e61ce807111ba 0x1fc4948cc10931 0x94e597885b04a6 0x241c1808b7103b9) (w 0x1c3224cc8891286 0xd4c19a866b056e 0x13241f684990756 0x241c09081350262)) (q (w 0x216c58788891286 0x1c743b186ed165e 0x12661ce80710f72 0xcfc3e4c35303b9) (w 0x3ac03583a70cde 0x26cc34f818501ca 0xe740388cc50cf6 0x126426689709623)))))))) (q (q (q (q (q (q (q (w 0x24645888139126e 0x1edc4d9873704a6 0x1d8c66287b90e9a 0x2c3c4448943120e) (w 0xe740388b2f10b6 0x22ac3f78395118a 0x15e413b827904e6 0xbc11d425391ba)) (q (w 0xa5c3bd8443088a 0x11841ca828d00fe 0x94c4ad8557005f 0x9f613e81848477) (w 0x3ac180830506aa 0x14242358ccb1366 0xa5e1ce8071198a 0x1d0428a847d0e55))) (q (q (w 0x24a449b812115be 0x26cc07784f7030a 0x216c5878cc50a12 0x12661ce8071165e) (w 0xadc19f83530cd5 0x924374457982fe 0xe9c2bc869f0e1a 0xe740388cc50cf6)) (q (w 0x9c41aa8cca8af3 0x1d8c376890d0af2 0x194033839d00e2 0x22244a189070932) (w 0x1266597885b161e 0x26cc07582490309 0xd4c3358cc50a12 0x241c1d783ab04e2)))) (q (q (q (w 0x2cbc42d88891286 0xe740388b0f121a 0x3ac138827c8dd3 0x331428482971366) (w 0x22244a189070602 0x1c4597885b161e 0x2c3c48686e9073a 0xe54462839d00e2)) (q (w 0x231424c8063198e 0x1c446e8557072a 0x8ee11d87ef073a 0x9f620682350b0d) (w 0x258224cc0ef092d 0x313a374c309102a 0x160c2098415069e 0x1cae549851b0b32))) (q (q (w 0x16645ea851b09fd 0x316c49b477b8aaa 0xd0430f81390bea 0x1bb4378899f1306) (w 0x1dec4b083090756 0x15542a1848306a2 0x1cac112825f16de 0x1c4597885b161e)) (q (w 0x1cae1ca88c5073a 0x2c3c37686e91975 0x258c3b1839d00e2 0x1c41ca88c50e56) (w 0x155c48c895b073a 0x48464489368dd3 0x92c1a087850ae2 0x331433d8247047e))))) (q (q (q (q (w 0x15e22b8c6ad0eee 0xd54182806b00da 0x1bb41d683af052e 0xa5e1ce80710ec6) (w 0x1fbc65d882112c5 0x1bb458886db041a 0x1c466289b30ec6 0x216c14b826f073a)) (q (w 0x250c4448b0f165e 0x104c677472b920e 0x48409c89370992 0x1c468f85710e56) (w 0x216c14b826f073a 0x250c4448b0f165e 0xccc1d54571920e 0x1c4102820d05ea))) (q (q (w 0x15c4462472b873a 0x1ba44aa88ab072a 0x94c4ad823b1232 0x182a11dca9511ba) (w 0x1aec04442538812 0x15c620987108113 0x296a305c0df14e5 0x26c04c46bb8892)) (q (w 0x26e0df80a68133 0x1ba60778b09111d 0x27722eec50f0bb9 0x2cc424a4711889e) (w 0x1dee3d98a0f1862 0x24ca3c2cb7511cd 0x27424d41298252 0x2ff459647ef832a)))) (q (q (q (w 0x205642d8855148e 0x49a42dcb6109ed 0x3004463412789a2 0x8be11785569113) (w 0x16e2462cc011161 0x111246ec3e307ca 0x1194194490780fe 0x11fc08084a29233)) (q (w 0x154474492987aa 0x23bc47688e711e6 0x23b42ee88f2926f 0x111a2eec07111de) (w 0x23ce04583d707fa 0x173a4aac28d0b9d 0x1e42ab455f8abe 0x2586045855692b7))) (q (q (w 0xed2523ccfb0d39 0x17aa54ac295064e 0x34ac0384b0f8c1a 0x6fe0df8a949623) (w 0x32ea54ac4df1909 0x19744f54b2b8caa 0x1e66329879893d7 0x34524fdc65d13f5)) (q (w 0x196c32544218842 0x82632982088c97 0x328a16fc65905bd 0x66458f4b318396) (w 0x2b9e2908ae6963f 0x27fa505c6551415 0xeec5a246538ca6 0x2d160dc8b7293ff)))))) (q (q (q (q (q (w 0x11a2416c4911059 0x197415d44698776 0xc6e330831a8577 0x30c2380c1cb0e01) (w 0x6bc5434b618cc2 0x20e32d808296e3 0x196e1ce80710759 0x2dce0c386950dda)) (q (w 0xb520c7c657031d 0x195410742d58c9e 0x193e32e8a58841f 0xe232bc66116e1) (w 0xec447465d8e32 0x107459446618282 0x2a8c4224a5997aa 0xeac4f284929547))) (q (q (w 0x10742214b719092 0x29261ae8a4896eb 0x12f425b81211881 0x2f4668d885e896f) (w 0x2092420c58b1081 0x133426d84c9028e 0x4340b24147895a 0x173412785c6821b)) (q (w 0x5961ad859b09fe 0x93e40580df1175 0x5840ae804702e9 0x57612c816e808f) (w 0x21344878139119d 0x13fe09c85e884b3 0x17ca5fecc3d0471 0x58215fc47f057e)))) (q (q (q (w 0x13c2084c038096 0x694228899c981f 0x6540b8869c982b 0x34606888f4982f) (w 0x22c260fcaa310b9 0xc244ae4b85970a 0x2572611c8c311e2 0x96c5b54c258c9e)) (q (w 0xc24595425b82be 0x10d261bc939185b 0x1f422a4c56d0a92 0x21243e8c85904f2) (w 0x2cfe59f81849873 0x1f74465806910b5 0x30f603888e911ca 0x2122620c2791995))) (q (q (w 0x70c06b4c3d987a 0x70e268891c81af 0x32a621c06312cd 0xd9c4704c4781ea) (w 0x27ca51dca3b104a 0x11c0b74c498c22 0x70e0e1890e808f 0x160a628c3c90651)) (q (w 0x1d3c11c8a1f1842 0x23dc3cc81e109a2 0xe5461f81ff0bea 0x40417e85ef13b6) (w 0xe3c49482bd072e 0x11fc00388e500e2 0x13e42c3410191d2 0xaa44b141ff8afa))))) (q (q (q (q (w 0xbf61a0834306b2 0xe5e45f80ef10a9 0x30fa27ccb5d0aad 0x113c4724929965e) (w 0x113c46d496391e2 0x157e143855e96bb 0x7fc118c60f0461 0x31c06289da9843)) (q (w 0xd8c5c8839698b7 0xca451884950652 0xd1c2258c549723 0x92c3354c838926) (w 0xeac10686390f76 0x8fc59843ad875a 0xcfc19e8041190b 0x206c1ab867c990f))) (q (q (w 0x13942d286468cfb 0xa041428abc9913 0x1e401880f6993b 0x329e3e88cca9947) (w 0x10e2657c39910b1 0x2092659c7bd0e36 0x307446981250b86 0x20ac1ab88e4824b)) (q (w 0x23c40c788ec8b87 0x202c18388e8983b 0x2d965b288ba996f 0x212265dc2870e65) (w 0x20da653c071194e 0x14aa660c8590332 0x309448d43cf879e 0x331e3a68492984b)))) (q (q (q (w 0x1c5c34cd98d2a 0x84c103852c970f 0x14b628b8d0c8427 0x137c20a89fd0055) (w 0x1e3e3c785a50c8e 0x1c41d787890365 0x236428788d68367 0x2e4e5c988c099b7)) (q (w 0x123a670c3911195 0xf544cd43e987d2 0x123c25287b0891f 0x9ac2ab448f91ca) (w 0x266e38e84388f63 0x2bde0388af71965 0x3382043c0870aad 0x1f7447287a10272))) (q (q (w 0x212403880790116 0x32ce2ab88e9010e 0x2c52670c071167d 0x256c3ee4b1588f6) (w 0x21240318ce108a2 0x33864b088e5010e 0x1c541fd8a1918a1 0xe3c4658769026a)) (q (w 0x21b447186e91166 0x10e438b8cc69433 0x132c26383ed099a 0x33840908a1908ca) (w 0x4c038856700c6 0x239c25680871092 0x2c5467488e511da 0x9c0148af51966))))))) (q (q (q (q (q (q (w 0xfb457b496192c2 0x33144d98b3a9433 0x25844ad849a9967 0x5244374087810e) (w 0x18c57b49618096 0x132c1f68ac511ca 0x155a57bc08712c2 0x1ba424d8cc780e6)) (q (w 0x2124674833900c6 0x155a670c5270922 0x21bc6708cef810a 0x21c57b84650902) (w 0x2bde2938491159a 0x1a7409183fb09f9 0x39c07686710e2a 0x21b447181231706))) (q (q (w 0x13f64138849095a 0xe3c459869d0dd1 0x239467484fd1196 0x13c265846519de) (w 0x21242b38063006e 0x2bdc2938491159a 0x132c50c88e4809f 0x13c4378481158a)) (q (w 0x149c248808700c6 0x232c0388cb2809f 0x209c42480630d3a 0x13c025886f02ae) (w 0x13e566808715ee 0x7a417d86d71989 0x22cc5d7829f01de 0x14b44048ac50be6)))) (q (q (q (w 0x145c548886f0902 0x1c4248804f11da 0x13e5668849010e 0x2a44437852d0c4d) (w 0x13c47380870a2e 0x13c31388e6871f 0x23dc1af820889fb 0x26b434e84df099a)) (q (w 0x232c2f78a410bea 0x209c0ab80c5017e 0x13f4025896110de 0x239c23d8acd010e) (w 0x2d8a027c38f009e 0x212425c88cb0272 0x1c403180d901fe 0x21c437804f11d2))) (q (q (w 0x1c40ce850881ff 0x82603f8556833b 0x18c0ce835f8fba 0x21c437847f1482) (w 0x18a4080419d9006 0x11fc15e85ef0956 0x200c0ce80df1166 0x290421484a3087a)) (q (w 0x21c437847f01fe 0x269c51f4101809e 0x30745b187bd05e2 0x300424788b311e2) (w 0x4e408084a511ea 0x23b4474807100c6 0x290421484a30782 0x21c437847f01fe))))) (q (q (q (q (w 0x2904046804f1196 0x21c437847f01fe 0x1c43d040878972 0x232c09c87dd11ca) (w 0x1cc25c884911d2 0x21c02780850102 0x166462e40738aae 0x21e24189d88103)) (q (w 0x12f2046c4d116bd 0x2f8449040ff8272 0x149428f892f1286 0x214402a88568203) (w 0x943c6419d90aa 0x1f7437188f0857b 0x41e0838ae0871f 0x160a21ec27d0aad))) (q (q (w 0x15a206c40d009a 0x2b5c200805d009a 0x16d4107404d80ea 0x234202bcacf133a) (w 0x17639c8a150dee 0xbbc45e88b51695 0x9d416581cb015e 0x1df41a688a10d3e)) (q (w 0x1d632a8359159e 0x2172165c9e51655 0x2f940c5448f965e 0x171458544fd97d2) (w 0x17161ea87b51562 0x2ac40c887c50e81 0x173413082388323 0x32f41ff859b0b3a)))) (q (q (q (w 0x11fc2f8423988ba 0x17b423f84668b3b 0x119e0af860d161e 0x17b61ba8379001d) (w 0x17bc29980c10945 0x32422f5c6250bd6 0x2f3c44045f18892 0x2ab2314c1cb039e)) (q (w 0x1f042eb86558f4e 0x162c0c6856f0aee 0x331433d869b1566 0x19523c6c35912da) (w 0x5e417b46558f82 0xc041508b2b1142 0xd6466286d70dee 0x1f0422a870482f3))) (q (q (w 0x16ea468c1790f8b 0x15dc3c685d70d0e 0x2acc52b818d0ade 0x1234662867b0d36) (w 0x162c107835912da 0x6341f38c04831b 0x1e244ee85bb060a 0x331437b869b14ae)) (q (w 0x83c1ac896d091a 0x33cc2f0418d8b16 0x25a4194891b0d0f 0x1cdc38e856b0baa) (w 0x10dc00b84968ad7 0x2d41fb84750cde 0x15ac2f18b27095e 0x1c141f28547129e)))))) (q (q (q (q (q (w 0x1c744a28909111a 0x1a6c55987b90e6e 0x16bc67a86ad0f2e 0x83c1ac896d091a) (w 0x1c5446f82290b16 0x19543e085b70e5a 0x237c2d78cf50b16 0x9dc446827303ba)) (q (w 0xe6442e43e5928a 0x14741f2899711a2 0x155c2e982a9156e 0x22340c6878d0caa) (w 0x331433d89451212 0x25b424685af19ea 0x255c2c5820f06b2 0x5e424743e591be))) (q (q (w 0x237c2d78cf507ca 0x60c033824882f3 0x73c2b743e5830e 0x16d43b343f78396) (w 0xe4411d448f8b66 0x12be1298ce68477 0x264c267844b0e09 0x2c425e45479862)) (q (w 0x1ee45da81330d3e 0x133451584348ad7 0x175626584c707da 0xfb43a686370985) (w 0x4840c2836f0d2a 0xcd417b436f8baa 0x331436b80df0d3e 0x8ee11d88aa8bab)))) (q (q (q (w 0x10c231bc44f16ed 0x1df2218c46f01ce 0x1f045d8896d05a6 0x2ec4184877c88df) (w 0x1e361f38ae68ecf 0x115c0ee8c451861 0x1bb43d2864b04e2 0x120c2aa48ab8ec6)) (q (w 0xf5c04584468907 0x87c5c543d78812 0x1df419a870c8aab 0x23461ce80710d3e) (w 0xe74038861b0ef9 0xe241ca889880e3 0x1df60978826873b 0x132444cc3ed1645))) (q (q (w 0x48467d84e308ca 0x198633081829243 0x26ba4a1cc01063d 0x17dc4b649618a1a) (w 0x26be5828b7a932f 0x285613c81a3159d 0x1d5a1a0cb310681 0xaa442189d30962)) (q (w 0x2bd411d4a198bee 0x29062678a209457 0x83a548caa10475 0x298c11d4aa18b12) (w 0x1f6403488b694c7 0x1fc4034891a955b 0x196632c8346959b 0x8ea56bc76d0435))))) (q (q (q (q (w 0x276c11d45f38be6 0x2bd60158b6a93b7 0x2e6257bcb870475 0x1f4660f88490fa2) (w 0x23c44dd8cc11995 0x309a582cb1111b6 0x1d8c45081930f6e 0xe944d541939622)) (q (w 0x1e2c2a7844d0b7e 0x31ba226cb110ec6 0xea418883131586 0x1f0638287c11622) (w 0x3272561c55f0aad 0x2c2e14082851a1e 0x212442f8789108d 0x2c4438f85be8f13))) (q (q (w 0x1c7e1258c8e8b7f 0x2c4423685f70e91 0x10c609984309647 0x10d2589cb1311e1) (w 0xc0464344359866 0x21025bbc20d0552 0x289c11d48418336 0x2dee28b8230944f)) (q (w 0x8ea23dc47b0475 0x183c11d42b98572 0x1846308823a8c1f 0x8ea2f7c5ef0475) (w 0x174c30a45178a2e 0x271e4e3823a8c2b 0x8ea28ec5d30a39 0x179411d45e78bce)))) (q (q (q (w 0xebe58883ae8bcb 0x121a1d4cb110751 0x2c441a344878ba6 0x124e5888492868f) (w 0x1882306c60d0475 0x2c4431146219622 0x1876588861c8c47 0x8ea30fcb110c3d)) (q (w 0x11fc11d44818902 0x16f658885bc88ff 0x18ca2dccb110b71 0x2c4431c46339622) (w 0x16ee58885ba8c73 0x141231acb110c69 0x2c4428145059622 0xeae58883aa8a07))) (q (q (w 0x146a284cb110a11 0x2c4450e451b8ba6 0x2e0e5888c30943b 0x28ba5c3cbdf0475) (w 0x2c443d04a2f9622 0x1c36588870c8f43 0x2cf25b5cb6b0475 0x2c443d74b3d9622)) (q (w 0x2e2e634823a8f5f 0x1d8a5ccc5d3189d 0x2c443d647639622 0x2f7e5888c6a8f5b) (w 0x1eca5f0cb111989 0x2c4435647b39622 0x1ee658887b88d5b 0x28923decb110f79))))))))) (q (q (q (q (q (q (q (q (w 0x2c443e34a259622 0x1a7e588869e8f8f 0x8ea5f4cc950475 0x174c24244b38966) (w 0x1cbe397823a890b 0x8ea5d9c5d31765 0x2a2411d4aef95de 0x2a16542823a9513)) (q (w 0x2a5a4c9cb111325 0x2b0411d4a979622 0xad658882b49583 0x8ea3a4cb110e91) (w 0x2fd411d4a239446 0x2676588899c97eb 0x2f8a278cb1109e1 0x2e3c11d4be38ba6))) (q (q (w 0x2fe62e98bf8971f 0x8ea5ffcbff0475 0x316411d4a439486 0x228658888a0980b) (w 0x8ea60ccb111831 0x57c11d46278c4e 0x1aa6354823a82bf 0x76216dc2db0475)) (q (w 0x2a7c11d41d99622 0x272e58889ca953f 0x1b4a5a3cb11168d 0x2c441a646d39622) (w 0x2436588890c869b 0x274a39ec73d0475 0x2c444f849d39622 0x2c6658c823a93e3)))) (q (q (q (w 0x1e4a4d5cb111355 0x2e5411d47938ba6 0x2026404823a972b 0x29ca345c5d30d15) (w 0x2c4453c4a739622 0x10862e9842094f3 0x8ea54ac5d31529 0x2c443484c1d9a1a)) (q (w 0xae015823a8d23 0x8725d0cba10475 0x2c445c0421d9622 0x309e639823a9703) (w 0x8ea235cb1108d5 0x2b4411d4a6f94de 0x2c3e587823a95a3 0x2c7a441cb111105))) (q (q (w 0x2c445d24b1f9622 0x2d2e5888b4a974b 0x2aa305cb110c15 0x2c8411d40ab9622) (w 0x164658885909643 0x15ca5becb1116f9 0xd2c11d45739622 0x2a1e5888a868697)) (q (w 0x207a57fc5d315fd 0x2c443bd481f9622 0x2d8e5888b628ef7 0x24da54dcb111535) (w 0x2c445b849378ba6 0x17762e985dc96e3 0x2d4246ecb1111b9 0x174c40a4b518ba6))))) (q (q (q (q (w 0x1d5e5888756902b 0x2cfa524cb111491 0x96c11d4b3f9622 0x30c662d823a84b7) (w 0x8ea093cb11024d 0x312411d41a98352 0x8c6118823a9867 0xbf2620cb111881)) (q (w 0x2c4442d42fd8ba6 0x31265888c8290b7 0x336215fc2bf0475 0x2c441d64c4f9622) (w 0x3086610823a875b 0x8ea3c7c78f0475 0x167411d446788ce 0x14b6296823a8b3b))) (q (q (w 0x15a027c04f0475 0x2c4460a40579622 0x636588818c982b 0x151a080c5d30201) (w 0x2c4432a45479622 0x176588805c8ba7 0x8ea2f5c5eb0475 0x2c442ea407380e6)) (q (w 0x195658a823a8bab 0x15aa1b7cb1106dd 0x2c44285456b9622 0x11be588846e8a17) (w 0x22aa3b3cb110ecd 0x2c444d748ab9622 0x2c56661823a935f 0x8ea50ccb111431)))) (q (q (q (w 0x2dec11d4af595ea 0x2a0e54187dc8477 0xd5419d823f0cb5 0xc1418082ef0cd6) (w 0x236a19dc67b0dee 0x143c5e74b119376 0x31661838cce96f7 0xa1614282810019)) (q (w 0x316e3de850f1915 0x18e262ec3590c69 0xad446b4c69943e 0x5840b84c6b91b2) (w 0x151459a4c6f8172 0x29b60318a6c98e7 0x2e0c1a984cf0f89 0x320e2358ccf1326))) (q (q (w 0x322e45982a90bb9 0x233a517c44f145d 0x1c32648c8db0c9e 0x66c42b4c958552) (w 0x1b40c44cb3906a 0x66c0d78a328313 0xf6c0fb853e9467 0x1f1454a88c2997b)) (q (w 0xc4426984d91176 0x333c4f38b831326 0x22d443288bd118e 0x208c0d788b106ae) (w 0x11241e988c29987 0x279c4c9830f0f8a 0x22d443288bd199e 0x136426681af06ae)))))) (q (q (q (q (q (w 0x12943ff88231162 0x318a187c4b91986 0xeac4528123021a 0x1d6437b89b30d26) (w 0x12943ff830f0926 0x208c1ab81af1986 0x23242ab84b91162 0x208c0d78652821b)) (q (w 0x1cfc459410d821a 0x230a086c10d061f 0x66c50246938c9e 0xf4c08684a68e7f) (w 0x13341a384491186 0x27ec57f88b6914b 0x22ec266810d114a 0x1212086c82309a6))) (q (q (w 0x1d8c3a648a58806 0x208c519810d13cf 0x208c39f8b82821b 0x137c242473f821a) (w 0x6bc5c14a058806 0x434411873f1166 0x208c5198652821b 0x1eca086c10d1192)) (q (w 0x28ce373873f941e 0xc3a57fc11b013d 0x13345c14cc3834e 0x330e4228cc3198b) (w 0x1d24443850d0d0d 0x19cc38487050912 0x22dc32d83550d42 0x26844fd85b7117e)))) (q (q (q (w 0x22d443288bd1186 0x1d8c3a686ed1162 0xf9c5c187b90e6e 0x231c30d83130622) (w 0x1c1467f865a8b6f 0x22ea343c4550f8a 0xcf409c85d71242 0x175e1138355069a)) (q (w 0x18c2f081db1315 0x12b44df88b7105a 0x1c1426e844b07c6 0x175c35286730e8e) (w 0x1a1c4618a9d1182 0x17d42fc85f71192 0x188c30e83110626 0x58c45a8865117a))) (q (q (w 0x1bb446388b1021a 0x1ee439b86790f56 0x2f8433d87b314ba 0x2e0c22487bd1566) (w 0x69c3b1874d10c6 0x2fec23544dd908a 0x1c430d870506aa 0x2e4a038c5f90bf6)) (q (w 0x2324293874913b2 0x1c1462a8bdf0912 0x22f435086730ede 0x1d8c3d588b510ca) (w 0x2afc32d45d78b5e 0xc4c2db85d706aa 0xf9c03887ad0622 0x2e0c22484dd0a86))))) (q (q (q (q (w 0x1d3418781a710c6 0x22f446387630dda 0x22c442288b510ca 0x2aea038ccc30972) (w 0x13764c984490c9e 0xc3a2dbc4131741 0xe12096c8a7025a 0xa7c2f7430f84aa)) (q (w 0x1a1e2018ba08baf 0x120a384c9b317c1 0x13444ce474786a2 0x1f162248b5e8edf) (w 0x48438c8b2f0355 0xdec1e281ad0992 0x118c2098ba10072 0x191c12a82eb15d6))) (q (q (w 0x2f844d985a709be 0x6b631285c88357 0x172426f86251639 0x169c26f864704aa) (w 0x169c26f8b988c4b 0x1a720d5c1ab0c4a 0xdc45fc4625965e 0xa4461441e583ca)) (q (w 0x2cbc24d42918b4e 0x281a453c29106e3 0x229e2d388a70526 0x229c1c0837b0c49) (w 0x2f541418b788c4b 0xdec14848a783c2 0x2ea43fd88468523 0x24862a1862286f7)))) (q (q (q (w 0x1e8c3b98af30585 0xc0418286a50ce6 0x6b43e585cc9577 0x169c2ab82830362) (w 0x227c1378bd4835b 0x23a20d8cccf1672 0x21c28e42838efa 0x169c45385591256)) (q (w 0x229e26685048efb 0x278c30f85f50c82 0xeac37886f51306 0x150c46f8b851196) (w 0x278c282492b8b92 0x4bc0c04abf8dea 0xeac47488270a0a 0x4bc49c4181957e))) (q (q (w 0x2adc141889f0612 0x60428287590cf6 0x112449584cd05d6 0x2f8c1a8825515d6) (w 0x6ac4c6877d03ca 0x169c3128291035a 0x26141d5412f85d6 0x4bc5cc41818c3e)) (q (w 0x169c17581ad0efa 0x6061848180825f 0x33340c08bc70361 0x18940d582eb133a) (w 0x17242a18291131a 0x169c52885cd0892 0x169c5758b8e835b 0x4bc0d6825b0836))))))) (q (q (q (q (q (q (w 0x18944c9412f8c7e 0xc7412a85cd0892 0x4be09785f50b4e 0xd44323841b08e5) (w 0xbd2097c5a7025e 0x21120d6c2f718ca 0x6c645888bb10b6 0x1a74581829b1a3d)) (q (w 0x34ac49441e589ca 0xa46695869c8507 0x189a18eca11030d 0x2fd2239ca89183a) (w 0xd2e2398a630696 0x27c05085a30381 0x128c5708023155a 0x60c0c280d900c6))) (q (q (w 0x55434a8845025a 0x108c25284930e9a 0x53c0ac8ac10836 0x4b45c386270242) (w 0x13342398a8508f6 0x1462011c34b09be 0x128c1ed814f8806 0x5565d0802308f6)) (q (w 0x4b4081869f1089 0x131c090815501b2 0x28bc461410388f6 0x22dc1ef85330b8e) (w 0xf042098c7907fa 0x40c43380bf0946 0x2e8426383ed00a6 0x8e011847b025a)))) (q (q (q (w 0x2e0a081c5f50bad 0x8e01184cd025a 0x1ac401f871507f5 0x22d4432896b086e) (w 0x5562278567095a 0x5560aa871b0f79 0x11242318aad086d 0x14ac2a185c70852)) (q (w 0x2b4c654859b0a1a 0x22fc3dc87b30e3a 0x39c0aa88c3162a 0x30120aac0230072) (w 0x4b432741c18b32 0x22fc28b8ca91186 0x8c01c81550792 0xd2e224899282ab))) (q (q (w 0x13721fdc46d110d 0x191c1bf88970532 0x113c46183c50b4a 0x108e08684e5025a) (w 0x219a26ec28d14b1 0x1dfc299c149029a 0x1f6414681b9168a 0x133432784511186)) (q (w 0x4b44c984491706 0x1c1407687688b47 0x135c22b8497030a 0x23243ec83c100c6) (w 0x2d444c0843f0886 0x22f42d188b707fa 0x225408688b510ca 0x12a425c88b1108a))))) (q (q (q (q (w 0x19e43d98a0f1706 0xe44c984490f72 0x2e7c5c445a3825a 0xf8c00f80e71442) (w 0x28cc42d84cf0272 0x28b42d188bb105a 0x1ecc3568993141e 0x219445e80391706)) (q (w 0x22c4422812d116a 0x15cc460401f8972 0xd0c25e83bf0bb6 0xf401f87d9116e) (w 0x1b7409c806500d6 0x216c03186ad145a 0x29d43414343825a 0xd0c33886630a8e))) (q (q (w 0x29cc26780dd01b6 0x22f45c1899310b6 0x211409688b510ca 0x12943ff84b91162) (w 0x312446440dd803e 0x2ab403584230ce2 0x4c47980db116e 0x48429981850306)) (q (w 0x43445a8865117a 0x12943ff8845112a 0x264c06e88bb003e 0x19e43b1874d025a) (w 0x105c5f540db8f72 0x26021a1c28d0b9a 0x230c32788b707fa 0x10fa1a1c12d0686)))) (q (q (q (w 0x114445b83fd194a 0x112406d83430fb2 0x37445d84e11326 0x2254086812d003e) (w 0x7e44a839900e2 0x1c60968693116d 0x1ab206dca5d0f65 0x296425340dd945a)) (q (w 0xd0e18483aa821b 0xea65f086f70751 0x33628880cd0b25 0x108e51d8adb11ed) (w 0x274c5c086310ead 0x1ab221fc2a908da 0x124a299c87f143e 0x187a2a3c34313ca))) (q (q (w 0x27941d745938a9a 0x175e184831a8b47 0x5b2312c73f0929 0x1ee2024c04900a6) (w 0x189401c40538ed6 0x1896600846501b2 0x108e2118a3b1195 0x2332318c4cd1339)) (q (w 0xfb422346938722 0x1c5618488d08d63 0x1260ca80490d39 0x143c3d982a917ad) (w 0x1dae3ae872510d6 0xb0224ec49d0c49 0x123462642c193d2 0x25b42998ccf1672)))))) (q (q (q (q (q (w 0x220c4b9870a8c4b 0x276a0ccc19901de 0xfa4088477d88ca 0x10d421b410f821e) (w 0x212461c865a87d3 0x23ec0778a3c886b 0x25a43328bc48fff 0x1ee4356871d0eee)) (q (w 0x19962b383b9076e 0x212c3dc80691335 0x1f7c1dc83b70732 0x23e42ab8665051a) (w 0x221e1cc884a8ccb 0x1e6c39b866901de 0xeec1de82a90bc6 0x1c6419a83aa912b))) (q (q (w 0x225e4718bb9034e 0x242c0d38d050219 0xc24484855917fe 0x26cc36b889705fe) (w 0x3bc33487390dee 0x124444a8b2f1096 0x155c4668d2b11c6 0xf3447e410d8972)) (q (w 0x27040d38c8d00c6 0xf541dd83b908ba 0x12e4466810d11f6 0x221c69588e30cca) (w 0xc041a0410d8aae 0x2434441835704e2 0x1b7437688e3152e 0x2cec34b86950716)))) (q (q (q (w 0x65c1c888cd0246 0x600088ff00d2 0x118c0868c9b1205 0x20a400087df051a) (w 0x89468c4001821a 0x23f41ac835b09a2 0x145c1c5847311c6 0x65e1c888cd0776)) (q (w 0x1f21a0c38b11c5 0x19961ac8b2b16ee 0x1bdc33d838b11c6 0x65c15485e30f3a) (w 0xbac1dd88ff077a 0x4344818391119a 0xd3c12f86bc832f 0x1d1a44bc59917aa))) (q (q (w 0xc241d7834304de 0x139407181808e8f 0x1724241854306a2 0x2a9451340e38b32) (w 0x1bb452f80e304be 0x238c44b89090e8e 0x65c48585990716 0xeec1de8391119a)) (q (w 0x6000810d1206 0x2a92071c1a70681 0x23340c0c3bb077a 0x233421588fd162a) (w 0x1cc44d987970722 0x23ec07786690e72 0x43448180e30002 0x38e28b843a8003))))) (q (q (q (q (w 0xd2447d879511f9 0xef407182a9112a 0x23e408689030776 0x3fa000c6930002) (w 0x226a071c3bb0772 0xe6444d40018002 0x6000884b01ff 0x4362cc83f11731)) (q (w 0x65e23d84e11359 0x2d3c466842b11f9 0x60c03181210722 0x3bc1dd83b70dd2) (w 0x19a622e82188693 0xe4446680e311fa 0x6943ef47959096 0x28b41a4879500fe))) (q (q (w 0x28f439c87311366 0x23ec1cc884b01de 0x1cc64aa87de8693 0x14ac03484490a86) (w 0x1c6c4d3843912d2 0xedc0778a3d0e6a 0x240447d83bd0772 0xd2447c88870002)) (q (w 0x1a422487308693 0x65c47c843912d2 0x38c44188fd1052 0x1ee45f08bb50dee) (w 0xee41db87bd0e36 0xe2c47183991096 0x150c1a48391119a 0x65e5168b2c80d3)))) (q (q (q (w 0x14ac1a4c9a70f79 0x24041de83b700d2 0x38c44340698002 0x60606d81808873) (w 0x2332034c69300d2 0x1a444d41818302 0x1a4e1c8889a80d3 0x14c417884a51479)) (q (w 0x242440287b315a6 0xef41db8309060e 0xd04178c0011202 0x1a644d80690e7e) (w 0x14ac4b485f10ad9 0x1ef4569871b1566 0xef41dc83b70f66 0x1a448180011202))) (q (q (w 0xbc40da83ae8683 0x9bc5f086f7141e 0x171c23087df0b92 0x1ecc569852b0a86) (w 0x2acc2b68589076e 0x1a448183bd0f7a 0x23e41dc80011202 0xa2c47142f18682)) (q (w 0x150c2c485c905e2 0x2b4c559852b0ada 0xee41db87b30f7a 0x24040348903077a) (w 0x212a000c89b0002 0x38a034c8e3034e 0x38a06ec8fd01ba 0x11cc06e40e3976a)))))))) (q (q (q (q (q (q (q (w 0xbac28c8391119a 0x22c3a040dd9136 0x1d8c3a68a7c8517 0x241444d88610fbe) (w 0x226c44380dd0002 0xbc6077805281bb 0x37447d80ff1096 0x60206ec3bb076e)) (q (w 0x37606e80ff8d26 0x1ef20c0c7ff110d 0x23e41dc83b717b2 0x376000890501ba) (w 0xd0c414835118ed 0xe6442581a71106 0x226c1c588e30612 0x2ce42da899c8683))) (q (q (w 0xe641a884cd00d2 0xd044848b8f16d6 0x2f141c5858911c6 0x2f843de86f71566) (w 0x241444d8693119a 0x38c42540698002 0xe441cc87b9119a 0x23f4239818081c7)) (q (w 0x1ee45da87370872 0x3fc1c888cd0a2e 0x376175889b01ba 0x242c03480e311f9) (w 0x240c3de8ab3164e 0xef41dc80ff01ba 0x644d8001120a 0x1a628b839108e5)))) (q (q (q (w 0x226c00083951169 0x3763068ca08003 0x155a071c41d17d1 0x4dc0c240ff83f2) (w 0x2b942b9418180d6 0xac06e43418ace 0x60c4b983aa81bb 0x9e40d1846a876f)) (q (w 0x6144b983ae8347 0x18842fd8ae68773 0x30245d343bb8c46 0x26940ad43bd8812) (w 0x2c6c0c1415b8992 0x14c64ff84948873 0x6d60da85a313d5 0x168e00084cf1785))) (q (q (w 0xf041ea87af0071 0x172628b83448b8f 0x145c2f8c6ab0aad 0x1b640f98a1a8d27) (w 0x7ce29b89d917ba 0xcf42748b850c3d 0x1d4433d87171306 0xd441a387590e9a)) (q (w 0x8940508c7f12ee 0x9445ee40a186b6 0x65413580a084a3 0x88c10f8221023e) (w 0x1b6450d838b0ab6 0x7cc590854304a2 0xae405d83c10bea 0x17cc2518b19053e))))) (q (q (q (q (w 0x12ac23f82bf172a 0x101c20a8af503a6 0xfb420983ff0832 0x17241ad859f17d2) (w 0x2e2a050c6930a2e 0x8d42ab40bb88fe 0x1a4c05d81d303e7 0xd6a05dc51706b6)) (q (w 0x2ff20f9c51703e6 0xae413481fd03c2 0x2e542f585f31642 0x7cc0e9847f057e) (w 0x145c1ad86930176 0x152c30e40a18142 0x2060408bca8177 0x21f20f9c38104b9))) (q (q (w 0x7f60e481cf1826 0x112c0c082b71481 0x1ee44c98b830cf2 0x2040b2421f8002) (w 0x8860008be68103 0x88e17b8a170305 0x23c2128c4a519e5 0x157465e425d8512)) (q (w 0x9ae60088c284d3 0xae64788b11199d 0x8fc1068c1b1675 0xae45828679054a) (w 0x1ee434f88a1069a 0x236c42c8941110a 0x23c46608b11106e 0x3bc34f42bf8002)))) (q (q (q (w 0x20dc0cd885889d3 0xae417788a08a6f 0xae658888db0d3e 0x34ac2ab83951186) (w 0x14dc42c81570242 0x21620a8c1510292 0x54456f4157965e 0x17ba2a5c4810a6f)) (q (w 0xa242ab45c98c2e 0x10bc4c94289876a 0x2b7a217c5091536 0x19ba064c1510192) (w 0x2ee417d8c3503da 0xafa2f5c00101de 0x12fc28a42bf8982 0x54403184bf9402))) (q (q (w 0x12fe0a884be8c2f 0x1fb430b81a50a11 0x230c07784bf00fe 0x249c1cc8859072a) (w 0x1ab21ccc55708fa 0x69c28444bf8dba 0x1ecc33a82fb0032 0xc14180866b0492)) (q (w 0x23c442c8941110a 0xaa464a800111b6 0x236c5628953044e 0x36425f833f067a) (w 0xd64597854b0552 0xe6467d895f11e2 0x282a25fc8db02a2 0x67e18380df033e)))))) (q (q (q (q (q (w 0x12fc06580d31026 0x216446d854b11e2 0x33ec4af80c9165e 0x155c1c581510732) (w 0x3241c582be8193 0x155c2a580a9165e 0x3262ab839104d6 0x32e0d38d2b11e1)) (q (w 0x3bc0648917085e 0x2d4a0a8c859124e 0x320215fcc6313ea 0x9aa1ccc3270642) (w 0x11f429b415182a2 0xfa20a8cb2f02a2 0x2c32135c7b90e3a 0x3bc51943e98836))) (q (q (w 0x2e6c1548222897f 0x3bc1db453791b6 0xfbc6308bce8a97 0x230c611854a8c2f) (w 0xa7c3be454b91e2 0xd4446d833f06c6 0x257c306815f1856 0x24d426689b509a2)) (q (w 0x1a6450786970dba 0x1c6434a874d0926 0x5440658693924e 0x2cbc42c8c011186) (w 0x30c06085c88197 0x6fc019837d19c6 0x32c25340c183c6 0x1e6416785a28187)))) (q (q (q (w 0x260c3a686210926 0x249434c869507c6 0x3bc38c84fb167a 0x23c461181a70197) (w 0x78e4ae88c31282 0x1e6416783e70b45 0x1d3431086230926 0x88c34c86951306)) (q (w 0x236a167c183167a 0xa7c4e382d7067e 0x17d41f385ef0b46 0x1d343108623068e) (w 0x1a6434a86dd1306 0x250400580070d2e 0x13444ae80c308fe 0x116a14fc151126a))) (q (q (w 0xadc391818100ca 0x42678a410dfe 0x168c1f389aa8b47 0x24d44a08885068e) (w 0xb3c14f818513ce 0x25040a8893512ba 0x30044618b2f10b2 0x6ec2128c6e853f)) (q (w 0xdf43238813070e 0xa7c4af8c23061a 0x2e0c26689b509a2 0x2cbc0a889350016) (w 0x6ee600895d1186 0x105414fc9810aad 0x1840a880b90056 0x20dc06181a50fda))))) (q (q (q (q (w 0x65459788590336 0xe64060430d8376 0x20dc18683790bda 0x66c47888130fda) (w 0x6ec0d381a1034a 0x23c2060cb2f10b2 0x57c1a8837d0d22 0x124c3cc84cd12be)) (q (w 0x1b4c34a88370e9a 0x6ee0d080df0306 0x6ec186c4a51025 0x230c06180c10377) (w 0x21640a889351802 0x400140c1965e 0x30e000866e8007 0x2b1a1c3c0010ce1))) (q (q (w 0x43a243998002 0x172600086fe884b 0x28822f6c0010e25 0x438245ef8002) (w 0x19c600086a68cdf 0x199a331c0010cc5 0x43eb46678002 0xec600083b08d4f)) (q (w 0x2662369c0010ed1 0x462246ff8002 0x13be00084ee8e0b 0x10ca389c00118a9) (w 0x415b44338002 0xe9e00083a6856f 0x502124c0010491 0x415941418002)))) (q (q (q (w 0x1c5e00089f08567 0x2d2a380c0010e01 0x42bc471b8002 0x2ae00080aa8af3) (w 0x1a0a14bc001052d 0x462446838002 0x636000818c8e47 0x22aa1f2c00107c9)) (q (w 0x433047318002 0x1cd60008b588cc3 0x1f0239cc0011481 0x464147458002) (w 0x6000810e8ed3 0x2d0423f8cef0e95 0x2143a5410f83b6 0x1eb4081870c88ff))) (q (q (w 0xcc619885e08207 0x492017c391005d 0x66c543412582ee 0x1e56091834c8efb) (w 0x2dd455a89cf0c8d 0xe2c0a6839109be 0x102c56a8c0100a2 0x1c6a3e0c085000a)) (q (w 0x2114460812d117a 0x274c0e682a5055a 0x80463582031142 0x8061e0800503d2) (w 0x80e46589d31165 0x804136826f1672 0x484454851b04a6 0x1a741c887c10846))))))) (q (q (q (q (q (w 0x2b5460080510716 0x5340a980850816 0x80420d8ba08403 0x1454042840b0886) (w 0x284a100c0850816 0x1f6206bc0d701c2 0x22cc45888c90cee 0x1c62070c8c31182)) (q (w 0x384129c0ef1612 0x106c2618465194e 0x112445483c108be 0x80460080390886) (w 0x1a74090840b010a 0x5640a6842302a6 0x214221845d0716 0x2d4460240e18816))) (q (q (w 0x21422180e1083a 0x35a070c2010816 0xe0c0f0832f006a 0x117c55a86470fa2) (w 0xe4084844316ea 0x22a41e084df08ba 0x48420580850886 0x1a74002800b02b2)) (q (w 0x3840a681530716 0x110a01acc010402 0x35e205808508ba 0x2dc2136ca1d0071) (w 0x14cc464432f983e 0xcbc2a580ef1182 0x2322136c03904da 0x230445888231082)))) (q (q (q (w 0xbc6211854b05e2 0xbc460f8ccf1091 0x9b426684c308ca 0x38401a842301ae) (w 0x110c22488a90782 0x80401c840b010a 0x1a740ac81211802 0x22b40a681530716)) (q (w 0x14420580850886 0xd620580850a2a 0x23bc46c8c2d12ad 0x1102028c9591182) (w 0x1ba2042c3e10836 0xd42ab40d788ca 0xd464b87d4806b 0x3864d2803503ae))) (q (q (w 0x112c16b824715cd 0x1eb44d5856108d6 0x22440a9c1a71326 0x131a0acc8c90612) (w 0x198c2f7420188f6 0x217c0d384e684db 0xcbe1a48b3485e3 0x11742cd840d0471)) (q (w 0xd261f189fe8473 0xc2431085d905ed 0xe0e60088c885ef 0x11ac1b283130cd5) (w 0x1d8c37687a51672 0xe461f989de8717 0x181406782a305b1 0x19c435083530622))))) (q (q (q (q (w 0x33e0f786af0cce 0xd4c33582b7195d 0x7be442894111b6 0xa8e19e8041067d) (w 0xb6647881a710b1 0xcfe45082ef0d3d 0x130466081670cb5 0x59e46d88f11622)) (q (w 0xd544d38a5d1575 0x1ef43d9846b0a1e 0x254c4de8acf1672 0x14da1f0c8851282) (w 0x1782205c30701be 0xaa4492840d83b6 0x2cc2220cb9b11b6 0x2e9442d8355007a))) (q (q (w 0xc0418282a91142 0x152e25285e089cf 0x1cac2bc46058e32 0x216c37686d70452) (w 0x18863b18be1174a 0x22144a0894b07c2 0x188414b467192a6 0x25043388251122e)) (q (w 0x188628e8953110a 0x24d43108355199d 0x14dc075840b1026 0xaa45cd89250bc2) (w 0x274c46d453791b6 0x1c2430246219736 0x102c35446059736 0xd644af86051026)))) (q (q (q (w 0xd4446d88f11622 0x5409b80008817 0x60c4b38493068e 0x1a2433c89e30222) (w 0x19aa000c0df0342 0x102407040158cc6 0xa3412e4111974e 0x97628b8a428307)) (q (w 0x211a03cc0790c11 0x23da302c8cb034e 0x262304c85f034e 0x26634e8b0b06fe) (w 0x19de02f838102e9 0x1baa374cc010259 0x654051877f00b6 0x126c03c869d187e))) (q (w 0x7fe5f281fe80f3 0x20fc60f86fd09dd 0x1ee43d7871d0e6e 0x1e2384c3c9011a) (w 0x1ff203cc49b08c6 0x126c61f869d0066 0xdba3bfc195050e 0x36f889e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1062182780209906294825939099673),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,247603725516224686323537100806),(15,12214755382),(17,986406528108871734),(21,995415378846400626),(22,13826056343),(23,132505044115601),(26,14698537099),(28,14362787926),(35,4462669911486872350414054800654482),(36,66498410321676530493775905),(38,114363102011531),(39,8670956108524597166144),(40,6490995069910369124448569723273248),(41,47834259308566),(42,111829881547431942942285874),(43,4612194975767178207264),(46,103670001262959565684015136),(52,71032915284528045936205938),(56,131955221250102),(57,71032878373012853006155840),(58,3691708065215589379378009461702673),(59,1450151),(60,72844864974235464532901921),(61,932325396946477086),(62,11806479192865622065184),(64,139104396075234),(65,9335043359739870642208),(66,69521389052605890435334278),(67,1139543212648366268),(68,1819512526527094794),(70,68727597654096),(71,113808983597131),(73,37783396492972694723559456),(76,42041298014327739239642242684191645729),(77,62871263855890825760309384),(80,1058472920454709362),(85,3568508561317665510629469065947051408496967690),(92,8117414157133615882380),(93,1693419988130259017),(94,1040418382992457758),(96,1080944732324888602),(97,1823976541990764550),(100,1080984320984899696),(101,20106885878557182997556400210248458266),(102,4132561623151285133356),(103,38091735754146079547223765975945909532321244069894),(104,1116998271308333089),(107,63774047033422727061168142),(109,371),(110,76473745654661374050680946),(112,8670960626971927199878),(113,1058472920052482162),(121,118477903405421912725274630),(123,53199119357155448965939336),(124,105564860842038),(127,15503515783),(128,1666451723256750181),(129,7748177509188844838934),(130,120960977592403),(131,968389382498607239),(134,626470506330044367624853905523),(135,594281042256097556076757401712),(136,1058466873409667279),(146,981886983817388059),(147,4612167953620597465105),(148,916146359274931756155043266610),(149,129202415288454),(150,12214255649),(151,139104395567159),(157,1414190210337841178),(160,222846737750257574251306500102),(163,66196141946249932333359162),(165,1134987379708313724),(167,126459072700619),(168,131956093378672),(169,299615343193502847287676911647),(170,581898013867880926772034002967),(171,16107044894),(172,5111617867775685849833351393320991),(173,66499000662538279307149450),(174,5111711971772808855189187672096916),(175,1139547609687883890),(178,132506923581620),(179,4868253730072366973605221719531568),(181,56825306493165181198278796),(185,121509928059022),(188,614088988508747883508341940279),(192,10551947481160811274251),(193,797233351043711040),(194,1288047087694594062),(195,1288047087694561294),(196,10551893411576601034759),(197,1121528813870399654),(198,170161124172583240076370522944585802842146),(199,66528037625912),(200,69823804979453883109982376),(201,37783175028475312430604314),(203,2842816),(204,26296534919090934823247901),(206,7505070978810781734718419558088734),(207,37783174906860529969782809),(209,508942495779119121),(212,9335173996571838972018),(213,1139543211574140983),(214,93702598165047054264844328),(216,65893320177534707198853134),(217,792339660444858289422978187312),(218,4169378527561963143185),(219,108202661326179745518772275),(221,5050914267512092084483130803871770),(222,869295894763380881),(223,869298093518168209),(224,9335174030111171895410),(225,1135026966689980494),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,111234457600773039487164461),(237,127008023109774),(238,14905419600110310195234),(239,99515601338502),(241,41210936123061253877660359395373211674),(242,1139543211708235809),(243,194621209362531),(247,326701980344701923074022205257883479891978),(248,1324114368224616454),(249,76473265746556739791331473),(250,39216688545572549826014866463673000076),(254,1612415116274950179),(255,1058456975187476648),(256,990912328974418034),(257,58035302350015978734583834),(260,13892722831),(263,563009333223759931),(265,1612345298024603689),(267,1135009366786129952),(268,1058466322915647630),(269,891425031574052344718489354278),(270,8782716688776668839248514517295126),(271,247615513834305568113009352727),(272,247614305093061500953086279690),(273,16926990841650492131721238),(277,1751932143837470730),(278,62870636635070971071570060),(279,15772000427),(280,1121525514999603314),(281,139104060145757),(283,35737819283481),(284,132506923425978),(285,1121525515335147634),(286,1080983771161509969),(292,14351832620417824284678),(295,8043600154838469697559),(296,8855477611153751400601),(297,26297162157928485549760538),(299,1121528813870252205),(300,8043708259925788049435),(301,1139547609687761010),(302,71032915243979706371031154),(304,71335294263840300300902575),(308,1121523315238051975),(309,2028466291749552971558727704526862),(310,30226244867647978648715270),(318,1058470171138973835),(321,1245217),(322,810745251450986635),(324,869298094524858513),(325,118211392954503),(328,10604478497),(331,2028436574538595664740951072702495),(335,13893189777),(337,1414163272303001611),(343,11289668611578937106450),(344,2312442299146564760276648040136722),(345,34456525915544701768908806),(346,517972787932479526),(347,14351814606019314769930),(348,4868253730072292988437552559284250),(349,563016481458937935),(350,114363102060679),(351,2398342469450127876118),(352,9335043395481851289746),(353,921139219441970303187357696050),(354,1058472916629209118),(355,4125806661722910743014263376384913609589063714),(357,13023964301730452537376),(359,20106885878557181853853751396178018326),(362,563016481593196636),(364,1080969474289303585),(365,9335174026812368273522),(367,544999332760715296),(368,549957784193497929607120731413282958934050),(369,136904768463029),(376,138549069316129),(377,950361788171845811),(379,931024605758256125914135322646),(382,777502511240898437642916806682),(390,1121528263039909912),(391,9298023808194401697969),(395,2028399433919380983149711151349784),(396,2434136759790973803798492227059736),(397,544997681681334304),(398,3210102781589172961294),(399,1116998272919207993),(401,8120827936),(404,188022327492678),(407,517972787999858726),(408,14362001467),(412,12885426230),(413,589433529093262897542433812401564720250903),(415,18136064266755552825303066),(416,69520318695538267999698986),(417,11806461178467179749408),(418,139103993348315),(419,23622975520),(420,2028471242300673572443619741220870),(421,1712160),(422,32989308600346),(423,1121528814205984976),(429,15772434602),(431,932350685579051024),(433,1540278906819895327),(436,16980541628),(437,2515266397298923009767857142906908),(439,66196436765362096076742670),(440,12886081569),(441,1139514620849135674),(443,8892168412026620747834),(445,767579045237236939775961128998),(449,16912449590),(451,1841990940500246534),(453,960679253881880512021227913248),(455,12987588797364873723936),(456,13355924648407215857675),(457,1612398074918617126),(459,8486322015906839584791),(460,1012721393541430119660534218762),(462,1499200),(467,247605841542286926641138581510),(468,35738154893360),(469,1441187618913452064),(470,64475265903537215234865257122017591328),(471,1441187618644951072),(472,309521584144435491191459741730),(473,1040445326933483655),(475,19647258430245742634549270),(476,19647110820264355939172366),(477,62476170258213150600646983293805625378),(478,1058470171944542343),(479,129206508986510),(482,1139543211641249949),(486,27506087995559712257204238),(487,7261360160768999016161786257326152),(488,132506722107595),(489,1139547611097432272),(491,8670956121173276352647),(494,927825093705998360),(496,39881586242154793436902133908132724768),(498,963203790936997240536834424849),(500,14832754830),(501,103375628089504463476916294),(504,1121528813870309583),(506,562982392370028573),(507,199018853261347),(508,1486246156383641610),(509,846849518568709254457546358856),(517,41377089686910275375493276264953020447),(518,1040445325859471446),(519,1062978719373934731),(528,130306826485875),(529,1135012671697158205),(530,37480390175752495332655132),(533,86441553801713007995387935),(535,391856600438267926),(536,856757880895007686586643243027),(537,8276050094276458866470414835113994),(538,792354167776081625900378226718),(539,1504246261309030414),(540,18136064199188913963876374),(541,132506923581647),(542,129207784562827),(543,37783175023969513712836634),(544,2676403880956371528608055507274922307856105503),(550,4464621016031213133857),(553,36271648796553706618806312),(563,626472923849592661209804882034),(564,284756435391235136135400341510),(565,35737886392352),(567,67959316865511071794822338479277752352),(569,8338914727845095194738),(570,12470404365078758055954),(571,12470512451469814947858),(572,12470512453668838203410),(573,120410953375858),(575,72543186917134474973069424),(576,120410684416114),(577,1139543212648005808),(578,990912328907702387),(579,119860928594035),(583,4464634545524208705568),(585,23623073824),(586,188022327492630),(587,188022327394326),(588,1540278906014588959),(589,105563720646689),(590,1728663),(591,13577366650333239451665),(592,1666447868322136114),(599,8670987648569691291822),(601,1139547609620996210),(603,856711332602670283501880361034),(604,187),(605,1558296054712582170),(606,1558295504352788506),(607,517963990765592607),(608,8855274911783164182555),(618,86871082803233),(622,1121528813869981841),(627,156547503083042128428006817740758154731546),(628,391843406298734618),(629,68727262109756),(630,1585335794150318160),(631,56831271426894235342286922207321514018),(632,3394561215127013769238),(633,1540294300586926150),(634,57491443542417847953778846112267059206),(635,10551947470165694996494),(636,139103993348269),(637,3210048751038095417370),(638,9187564043223227007144),(639,104576031409769848825667615),(641,23623073872),(642,193520221159456),(643,1855549572299366432),(644,17594266599438),(645,19647258443765338347929626),(648,194620672491619),(649,194621209395299),(650,986402131404865678),(651,129208120270962),(652,15705358563),(653,15436898419),(654,15705333875),(660,562985690770702365),(662,1058472916428152946),(664,56826525291048662833821779714289778694),(665,563012083009683516),(667,326709956585003475765550050731639445913631),(668,1080977172481056822),(675,4464526432741584461856),(676,32644945174223510810738702),(677,136901681160278),(681,1058466873409249419),(682,127006882013353),(683,174),(687,1121528812326477993),(688,35738154893343),(689,1080977170870444062),(693,409868250168680467),(696,914318695018381448),(697,58830449360938),(698,9335174030106943537182),(699,562985691509047338),(700,1115125743146102711470055765401584230054576134),(706,37782289530698984778358806),(712,7870367244415686452791706793541649),(713,13872496542763081728041),(714,16926990841650492131688462),(715,1639378441600868396),(718,9003029039695694815346),(721,26125590745149408267513019398759465249525490442255),(724,16174653585),(728,1049400838805782545),(731,990912328974868594),(732,1657386792527921232),(733,1657386792527921200),(734,1657386792527724592),(735,62129386946608),(736,1121523314097250473),(737,7600923335263932358715),(738,72846304045475188767637681),(739,8523328116590299766815),(740,218259769688136),(745,170161124192880507379636556270046649131042),(746,18438295717155610491609113),(747,544997681681326112),(750,70730646814484620961644594),(752,14362820694),(754,134705409843314),(755,134705409581170),(756,12765628834200420999194),(757,421969577030705656456758333513648002187274),(758,222657816199240),(759,213311967363144),(760,127008761372807),(761,124258908258418),(770,864793393640194081),(771,13724918087124272185396),(772,1135012669817847841),(773,3357573164031870754841),(774,139104933027954),(775,136905640812658),(776,139104664068210),(778,136355884990579),(779,901329760961728956335557140559),(782,206716307144808),(783,1693419988130267192),(784,594277112176858300195380060191),(785,206716307046456),(786,20771621605576233774097302412956287008),(787,120410952908914),(788,1630431714076123171),(792,14831714336),(793,1711436585663037532),(794,1711436585663037500),(795,563012081130143773),(796,1711436585126035516),(797,68723839270941),(798,10884029392041627942946),(799,16174686381),(805,11806461178465904492561),(806,70728027169676516144496746),(807,7583948832),(808,28723617905),(809,8388870173),(810,986406525491798130),(811,6107439133),(812,193522167316512),(813,1441187618913386528),(814,86446092128594904578514970),(815,8855491084563197567006),(816,3189129079498501617188107814150684140422447110),(817,1751918947952836614),(818,53175488817531951890484530488921219104),(819,1769933346462318598),(820,1085496717511090318),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(823,224307083640904),(824,179610698221409561374890615317449401709117292385878022),(825,15089887040847405711394),(826,3449143),(827,76472675437228434505498769),(828,3514655),(829,3547451),(830,777474102996887604790609461278),(833,23575307942155871548686342),(834,3481873),(835,1058466873409724530),(836,3514649),(837,626472622171607639805522198643),(839,3318043),(840,2398346975798534291481),(841,41377089686916921811170006811160076314),(842,3383583),(845,28455182449),(846,105563720744993),(847,17594266632214),(848,14499591230488700059682),(849,309504657042854804172140847118),(850,14794739135668052885538),(851,14942272545964605792262),(852,1139547607540146290),(853,1040455773166362759),(854,416),(856,113812742193227),(858,3350823),(859,30225285546889652440727562),(860,37480832969646964994277410),(861,1040445322906624081),(862,15772295338),(863,277328793864097631546246447120),(865,544759813427198308464242081834),(866,3186995),(869,3350835),(870,3187015),(871,3383607),(873,15089702383366206349318),(875,3547447),(876,8707921672960638042284),(877,10551893412126692425745),(878,3416379),(879,111829918476942290041921591),(881,193521630052369),(883,1540294300586926102),(884,442401),(885,7084261373319203307553),(891,3547457),(892,3219787),(893,8523382168583599734931),(894,68727597850680),(895,36573880323514956138250274),(896,307042983687595643459164323846),(897,1116992773347090489),(898,1824026575273435208),(899,3285329),(900,2765553771718734384636165637805048505731506231),(901,10551803340134145040406),(902,30790016974870),(903,3318099),(904,563012083009577008),(905,1837537374155546696),(906,36572404385814731508932630),(907,37481165033591828967620640),(908,10551929453568162258970),(909,145657469609199642671983077534381105168402),(910,3514703),(911,33853944816827836666282018),(913,15054128499942016802848),(914,1035908187906162790),(915,3187027),(917,6491138615640113003696900110884896),(919,9150666053678626553970),(920,2535600812172100020686518409756689),(921,9335137998015349260457),(922,309515236398254127075517857826),(923,3514711),(924,1747451637243011144),(925,1504264403250921486),(926,1058472919582482546),(927,343),(928,118211392684167),(929,1085496717980590253),(930,34714767659307675242682296609782993418094194884642),(931,792358098593123057195991621664),(932,63779392733266),(933,1080944184179867760),(938,100067437764751),(939,63779392602162),(941,1116972981198831736),(942,1053922586415644778),(945,413),(946,9150512907648506642489),(947,8295815049477050233384640035700768),(948,279804675381586495686838599712),(949,4746653355892999837050313785360439),(951,68725584298016),(954,37783396492999086157127754),(955,3416427),(956,199018785882147),(957,986372986628210710),(958,6107160605),(959,8892195430875069136929),(961,14362001441),(962,103371201321342812893478934),(964,792357794553666578273781809182),(966,277330306866190676790396420130),(967,9335137995815252361330),(968,27808651491856696322809878),(969,1058470171944599667),(970,270248416054075421),(971,3416435),(972,193522435842080),(976,43432789884945),(978,11806479223652350337056),(980,8389353504),(982,8121122872),(983,47833453879327),(984,1400975),(985,420),(986,1044962122311327951),(988,428),(989,114859759342597481028821024),(990,424),(991,4665484102188652763256395961466894),(993,12765561280205473407007),(994,14026743900),(995,32438948806682),(996,1000285777286429109445917474850),(997,139104597410001),(999,1080949682140225564),(1008,616566985867709920896671506464),(1009,1010267275345448851108805279782),(1015,58034933307062961994530849),(1021,11437499272096421175334),(1028,1017933924591100018),(1034,579425458704447166655320440862),(1039,3948067152569081397327),(1040,139104395591825),(1046,103371201177208933120139334),(1052,129207314391194),(1057,563016481593065532),(1063,62870046267198069988769932),(1069,409860003831472142),(1072,129206509232273),(1073,193519415730207),(1075,819735405792378934),(1077,837749804301860922),(1079,864771402066083904),(1081,927840490828922958),(1082,981890280272166944),(1083,1135026965750218784),(1085,981883686357368922),(1087,14020088508102268911676),(1089,11806208973589243486237),(1092,16643981366),(1093,475425196925401661345327464598),(1095,10551929453568162258958),(1097,1135006073687965820),(1100,7505387883296789250697935456788507),(1102,118211661652110),(1104,32989308665882),(1105,13651113095330338922551),(1106,1058466873409716339),(1107,193528878202912),(1111,32039412249651836778307590),(1116,1135043460169924701),(1122,12482723894),(1128,19647221536770239666315286),(1134,1657386792527667271),(1145,986406529787093127),(1155,936862535235526801),(1158,11806208971389213605905),(1164,188030649032774),(1167,8043744286519219970071),(1168,206723823378488),(1169,1558357077675171922),(1174,9187527987483609186358),(1179,7505070978810781986962331767668786),(1185,136352327991353),(1190,1121528814138736847),(1197,9731956871),(1200,1117024664486985827),(1201,1080977173152145472),(1205,1504264403250921542),(1206,563013732679901244),(1207,196819561537571),(1208,1585329197416046624),(1210,120410415964302),(1212,10551947470165694996502),(1213,708176663915671796788658446358),(1214,139103993290962),(1215,113813010653326),(1216,113813010899089),(1217,3449209),(1219,28723126303),(1220,544999331955408928),(1221,1139547061341700304),(1223,8486484160886587252763),(1224,12214255646),(1225,655392),(1226,3088695),(1227,4612231017211802509372),(1229,1932087675817869326),(1230,6174670880),(1231,3383611),(1232,66528239034471),(1233,1080950781651853342),(1234,120960977551507),(1236,7584055375),(1237,8121024568),(1238,1058466873409683663),(1239,481935193277063238),(1240,1044962121573064870),(1241,3547423),(1243,6936831699963000815044237310640134),(1244,86441553801716306798895135),(1245,8855301932278463569979),(1246,544971292731113504),(1247,10551947473466041819150),(1248,13893157006),(1249,98416425255046),(1250,563012083009732650),(1252,11437526296992653131814),(1253,74960116142554318387806238),(1254,14020088512500382261301),(1256,1558314196654440474),(1257,517946946456313882),(1258,2629947),(1259,37781330205429911647502367),(1260,1139543212648366288),(1262,563012083009585200),(1264,1585333594590093344),(1265,3514721),(1268,139102986346675),(1270,72539681625892216029675560),(1271,3383643),(1273,1139544860908757149),(1275,2312442301262406305528384630046738),(1276,1657386792527921231),(1277,193521630437408),(1278,1040449725382910154),(1279,247616118444865889210602700806),(1281,139102919450778),(1282,1139539913039593587),(1283,132506990280849),(1284,1121523315976298665),(1285,309519768837001462063827255318),(1286,104576326593708772664172570),(1287,3449175),(1290,4612194960923368349713),(1292,37783396492986988374745143),(1294,391857152744226838),(1295,3416445),(1297,1139547610090455154),(1298,481935743771099215),(1300,13577366650333239771215),(1301,1058472919313989746),(1302,3416411),(1304,8486430102296889712670),(1305,63228026216470),(1306,139104932561077),(1307,1085494517078286505),(1308,1058466322848465050),(1311,13208413754460270542886),(1313,8338874179505261527154),(1314,8633787858466026315806),(1315,76472638710391065552306209),(1316,14020088509751536082989),(1317,8486470663288824971398),(1318,1058470171138973869),(1319,132505111175335),(1321,8486340030308973068315),(1322,856725237389638869256136818714),(1323,3481969),(1324,136905372786864),(1325,1040445877024571527),(1326,3449203),(1328,1044962122311000233),(1329,1017933926738837618),(1330,3039543),(1331,968387732895285383),(1332,37783396492972694656450592),(1333,1139544862318485692),(1334,113812741693455),(1335,9335174021863693795442),(1336,139103993192618),(1337,409860003831472150),(1339,1540340481685938263),(1340,8080583716077746520086),(1341,9298275992726473170974),(1342,193521630044177),(1343,916142128071627735384957280306),(1344,8486466158039661658246),(1345,9150449851753615007760),(1349,13208413748962376736809),(1350,129207784136843),(1351,1058466322848465038),(1352,139104932561010),(1353,1139543212648317098),(1354,1139547061341610099),(1356,139104060407925),(1357,5839044630),(1358,1139544862318485724),(1359,9187537021625127215218),(1360,1067421837338091579),(1361,7084369466306188484638),(1363,139102919475402),(1364,132502963167313),(1365,8670987639222433071242),(1366,7600878292668978028559),(1367,837768498281513018),(1368,1040455773166624934),(1369,3481963),(1370,139104060407989),(1371,11585073225236054728730),(1372,13355960682153647882282),(1373,276899572657911084732245871725231149004965029429477410),(1374,810742502202261534),(1377,136905372598441),(1378,1058466323049865370),(1380,1657386792527913033),(1381,12765709907790410670106),(1382,9150512881256066441231),(1383,562985691509030944),(1384,75263971181234360897831026),(1385,3449191),(1387,960749673774033640112840310822),(1388,864790096045736000),(1390,12885426206),(1391,14698561690),(1393,1135026963468754974),(1394,8634112159971199967296),(1395,277330306866150144393750085666),(1396,138555110105277),(1398,16175136944),(1399,990912325082046578),(1400,1450155),(1403,8486470661086043594866),(1404,132506923630737),(1405,139103993290906),(1406,1058466322915647686),(1407,62870046267196970477142156),(1408,1139547610761887925),(1411,1117010919182352567),(1413,58035080966602087740874785),(1414,121509995208846),(1415,1139547610090717298),(1417,886437612163876186140134916160),(1418,1085496718316494962),(1419,68725584314442),(1422,139104597278893),(1423,19647221500728248306376718),(1425,4612231017210795745367),(1426,127008760971335),(1427,13356005721448725102666),(1428,1121528813870252208),(1429,11806479192865622130720),(1430,3408064),(1431,159),(1433,34458149440711615975153682),(1435,16175136989),(1436,35738154827808),(1437,10551803340134145040398),(1438,360305564456271894),(1439,360305564456271886),(1440,1040449725517127830),(1441,1044962121035858055),(1442,66498594717059124198318225),(1443,25233924197),(1444,127008761233447),(1446,139103993348303),(1447,1058466322848104590),(1448,1139531116610969715),(1449,11584848044704326213661),(1450,9297816614570505773147),(1451,76472675437228434505547921),(1453,1035948325181456591),(1454,1080966170586767418),(1455,8120926288),(1456,6174548000),(1457,17044175241230),(1458,8043618185727237677083),(1459,138553096110173),(1460,981886983817895994),(1461,1139547610761887858),(1462,1040453024387555530),(1463,1139543212648366256),(1465,19647258394216945615552526),(1466,130306021081230),(1467,52174531574135881825911143057186021425),(1469,109412029908202684592807978),(1470,56630687948822),(1471,1085494517749383337),(1473,753696),(1474,9150449853955188408377),(1476,12765664862997775466522),(1478,1040449725315375251),(1480,103371644007166290231484498),(1481,8634112154473641828406),(1483,16174686377),(1484,1139547061006073971),(1485,8855419042361449373723),(1486,13651153631026661310514),(1488,990912328974811250),(1489,113813010128967),(1490,517946396431958042),(1491,1058466322915647623),(1492,11437373169657520111647),(1493,74960116241692341310070841),(1494,1693419987324641335),(1495,8523413693231168536710),(1496,123617277192009961460531234),(1497,8670987648570161225843),(1498,3514715),(1499,990912328102027403),(1500,11437373169657520209951),(1501,8855274888140710928435),(1502,13577348635934797389872),(1503,1035945575999725770),(1504,8892141388778314014750),(1508,13208413754460270772294),(1509,1139543212648267957),(1510,9187564043226314358990),(1512,9297870661063897899023),(1513,1040455772629491847),(1517,132506722107533),(1520,432),(1522,124806650757288),(1525,120410080518298),(1526,30225396254380090508771338),(1527,12322934004626561294410),(1528,109416679050727388246532170),(1529,16174686353),(1531,990912328102273181),(1535,1139547610493157490),(1536,183),(1537,8043618172539877081231),(1539,1121528813870358736),(1541,12322934004626561294350),(1542,11437499272096421175318),(1543,1053962173398212751),(1544,1053941280395296874),(1546,50582836731921),(1547,66498004475292510776819745),(1548,11806208974138932191257),(1550,124255217016946),(1551,9150449851754554531870),(1552,9187537018878160076914),(1553,9150666030035837517881),(1554,1117024662808625184),(1555,8043744285425212391538),(1556,1139543212715114672),(1558,96718677800160054364004384),(1559,139104395690160),(1560,1139547605325471858),(1561,1139531664151781490),(1562,1819518574713471015),(1563,6490985157319089344654892337651744),(1565,7711459685072970612876),(1566,539804123892523433964757057568),(1567,105563720712225),(1568,508942496047562769),(1569,1288108112200589337),(1571,64987511238522682488291475),(1573,1139539913106604205),(1575,19260997664),(1576,1540287703248683087),(1577,1121530463137374361),(1579,1058470171944280203),(1580,292766964819165209),(1581,517973337956999210),(1582,14020088509751603241019),(1583,1324114368828596230),(1585,1288061931101593622),(1587,123617129618052973334986786),(1588,1878069771338743868),(1590,9335169526511544615120),(1591,4462669911486872350414054800588938),(1592,8670956117324985655441),(1593,108203325485551235583762470),(1594,114363102445583),(1596,15906595026),(1597,252569993078367505851036745734),(1598,792729752825061391),(1599,139103993299132),(1602,32040223802816536584192010),(1603,6368939089060312379133258705018920),(1604,139104395690141),(1605,579425458704555253046377447483),(1606,1040451924875935951),(1607,33853944816827836330737698),(1608,1080977172749303840),(1609,12987070839973459787793),(1610,517946396499173398),(1611,1058466873409659027),(1612,111829881506892948957519927),(1613,132506923434160),(1614,6641625099887354978334),(1615,129207784677578),(1616,139104597450972),(1617,435807790716356108556700885127),(1619,72542633438249964938723358),(1620,132506923581659),(1621,1135035763588415581),(1622,968389381894381703),(1624,120960977551443),(1625,1053929184693141537),(1626,8670956118424497135763),(1627,8043645190834743615543),(1628,1121530463808970936),(1629,9335137998015349252265),(1631,132506923524266),(1634,1810464),(1635,9731956875),(1636,1121528814205984971),(1638,981890282352779328),(1639,35738154893344),(1640,792729752825872427),(1641,792729751214448679),(1642,1139547611097522384),(1643,856725236208822013031818412063),(1645,8634112156672665083962),(1646,1058470171944542355),(1647,708177872841491411418101317646),(1649,55616380669045303061651592),(1650,626446022704158281875865084041),(1652,8486466157489234174016),(1653,34759975013187609233186838),(1654,9298140900131283918875),(1656,8892371093253386789040),(1657,9150666051479267893455),(1659,86871888109601),(1660,927847086958428193),(1661,1139531116342124698),(1662,1035933478015516705),(1663,1012665177679282912195445588002),(1664,9335169515515353694236),(1665,203417369329699),(1667,132505044336838),(1668,20106845313730116569565395107298164752),(1672,542275771476216340261331058721),(1673,120960977617035),(1675,1044962120431689863),(1679,16175046832),(1680,1053947876525031457),(1681,981890282486972449),(1683,1135044009724444696),(1685,193),(1688,11437526317883373985814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f061e4899b0f71 0x230a207c235081d 0x191c57147d19776 0x1d344fd47d5899a) (w 0x1f7e01e86828faf 0x1fb655b89d50685 0x6044f082b70e71 0x22444a3867913c6)) (q (w 0x278c24947fd89a2 0x2b9c30f47ff89a6 0x20a61bf8c88900b 0x13d2420c4cd0105) (w 0x232a27ac18500da 0x13d2425c8e90272 0x13d634f81850b46 0x1b4079c66701e5))) (q (q (w 0x168e0c084f712f2 0x13d2443c4d105a9 0x2ed433c844b089e 0x81435f44f58f72) (w 0x26f44e4835306aa 0x9fc24d48958686 0xa3403c427f8502 0xa0623e8cb480f3)) (q (w 0x19de0698677001d 0x2faa3abc2a90ead 0x1c140ee4897880a 0x1a1e27086869137) (w 0x27244fc47b18f1 0x27a052c0a5083e 0x126c018806112b6 0x2cbc69581950d3a)))) (q (q (q (w 0x22a65978d2b187e 0x2cbc455cd2b0935 0x22b40188c3e915b 0x16fa456cb2f1a56) (w 0x29467e826f0a8a 0x11240ca802907b6 0xb6425280d1115a 0x22a424d8c3f08c6)) (q (w 0x30fa014cd2b165e 0x22d66958b2f195a 0x129406882bb05e1 0x118c16c845f19f2) (w 0x2cbc454849b187e 0xfbc69148cd9a56 0x159429e850d0a92 0x2940f08063004e))) (q (q (w 0x3542c5830f070a 0x584050816d1a42 0x22b42248195090e 0x33e420f84a50d3a) (w 0x126c23182d908be 0x233467e800505e2 0x22a420d841d0c82 0x3ec01488b5000e)) (q (w 0x9e6958b2f187e 0x2e842fb89610e91 0xbc44668cfd004e 0xa445a84650c82) (w 0x104c25280d10836 0x126c61f8463083a 0x9e5978d2b1152 0x150c3b187ab0c39))))) (q (q (q (q (w 0x129406881f70a7a 0x17945978d2b187e 0x268467e83db0946 0x2ba430a83810012) (w 0x1a7401385f505ce 0xb6425280d101f6 0x22a424d8c3f08c6 0x9e25c8d2b165e)) (q (w 0xfbc3dc8bb5096d 0x119424380e31a42 0xaec67e83db0946 0x191c5fb82f11a46) (w 0x129406880fb000e 0x118c16c841d0826 0x9c24d845f19f2 0x22a420f81950836))) (q (q (w 0x34ac5978c3f0d3a 0x4b43ab8b84800f 0x14fc45a81fb08ca 0x187467e854307b6) (w 0x1eac37e85f70576 0x1854324876305e2 0x3540038c6f1742 0x33e416c802702ea)) (q (w 0x117c209841f083a 0x106c25280d108c6 0x22a461f869d0936 0x34ac0ca8005165e) (w 0x11f40a484c4800b 0x1c5db86ea800f 0x9e695869d000a 0x9a014c0790aad)))) (q (q (q (w 0x9e695869d09c2 0x11f40a48a4705e1 0x155a03ccd2b0d3a 0x101437540a5850a) (w 0x9c695800500f2 0x5bc16e815c80f3 0x34c23e8c4709c2 0x140ca84050dd6)) (q (w 0x18b4695869d187e 0x38c0a68d1081c7 0x34ac34e802700f2 0x2592013cb2f000a) (w 0xe8464a407982f2 0xdfc00640e393a6 0x26bc690400d8702 0x34841fb874481f7))) (q (q (w 0x1bb43c587b71566 0x149430186010b66 0x1d8c3de844d0142 0x28643d689ab0752) (w 0x30fc25280d10612 0x33f437483591a56 0x348c30482d90576 0x34ac61f84a501a2)) (q (w 0xc2454c87ac82bb 0x1294068815d0dd2 0x107424d84630836 0x1fba0aecd2b187e) (w 0xd4460183a904de 0x4b4023816d0612 0x45c07e80f5022a 0x1a74013819502ba)))))) (q (q (q (q (q (w 0x12940688cf90c0a 0x2cbc61f841f0836 0xe7410140fd9a56 0x57429680fa82bb) (w 0x112400283c107be 0x9c4258cf91a46 0xd440b680fd1092 0x65420f841b02ea)) (q (w 0x34ac34e8c3f01a6 0x5b406384a3165e 0x3d4069841b083e 0x34ac34e8c3f032a) (w 0x35430a40c7965e 0x18241a880470c92 0x26a458384d10406 0x348c34e8195090e))) (q (q (w 0x129442480271096 0x3ee6958b2f187e 0x46c60180a50fdd 0x6540238c1701aa) (w 0x126c34e805b187e 0x1cbc0cb8a54808f 0x8fc0c483a682c3 0x16fc10682ef0cf2)) (q (w 0x4b43dc88a1069a 0x33f46008545031e 0x2643f7416f81a2 0x13442ab80630c12) (w 0x45c08a89a916c6 0x58423284a301b2 0x3ec023835102de 0x23ac69186050892)))) (q (q (q (w 0x23c442480271096 0xdc67c80fd08c6 0x1406386eb00b6 0x129420d849b0d3a) (w 0x34ac5978c3f083a 0x155c11a86bc808f 0x11c1e089af1a42 0x33e40138d230892)) (q (w 0x1459780c70dd6 0x117c24d40479a56 0x11e0238b2f1a56 0xb6204cc02f0aad) (w 0xb9c2ce86090eea 0x9fc637800f06fe 0x14641f68033051a 0x27c0518b0d1a42))) (q (q (w 0x155c03f88611302 0x140ca804d0dd6 0x1840688cfd004e 0x34ac34e80471156) (w 0x2cbc6958c3f165e 0x177c15486e8801f 0x2cb43cb8d210a1e 0x13669580d10bee)) (q (w 0x174414682930db1 0x18744d0854305b2 0x17dc24d851b008e 0x344443804d0b12) (w 0x33f43b187ab0c12 0x34ac30280271a46 0x19cc337404d965e 0x104414280a2818f))))) (q (q (q (q (w 0x7d4213837f181e 0xfbc2b685890aae 0x348c0ca8d210a1e 0x1a7424d806119f2) (w 0x3ec2cf8b9881f7 0x2cb43bb804d09ca 0x9c695869d19fa 0x1360078047165e)) (q (w 0xb6207dc0f515ed 0x167c2cd86090576 0x3f60688407084e 0x2d1460f826f0751) (w 0x21241a881211802 0xfbc27f84b7097a 0x2ed40ca80fd1a42 0x126c02d8cfd0f72))) (q (q (w 0x11c52584651a56 0x9c69186050056 0xa0c07d86eb19f2 0x13434e8005001e) (w 0x29a07ecd2b165e 0x16c06a8113014a 0x5b4601884e814b 0x1bac02d80fd014a)) (q (w 0x11c00281950936 0xac5978d2b0d3a 0xa0c02680fb004e 0x129461f400f801e) (w 0x3e0078d2b165e 0x26a416c828d1a3d 0x34ac5b68cf9099a 0x29620a804d8aae)))) (q (q (q (w 0x2cca07dc00f165e 0x12ec25e856d0912 0x1ee45968bb50eee 0x10441f784270b12) (w 0x2c293852d1a42 0x33e469181210152 0xe544e9812c8017 0xd44302800b0aae)) (q (w 0x5b40ba8121171a 0x65424880fb00c2 0x11c59780271a56 0x34ac24d80d3001e) (w 0x2cbc695869d165e 0x2a658585568017 0x305c0ba8c0315fd 0x3ee24d869d032a))) (q (q (w 0x34ac20a804d0935 0x9c007804701f6 0x1400586eb00b6 0x34ac597849b0d3a) (w 0x2c66386ea809b 0x34ac597849b000a 0x109c5f985ac81f7 0x16c01580a10092)) (q (w 0x3f6695849b0d3a 0x109a089c589110d 0x126c34e805b0092 0x182407e8113014a) (w 0x45c08d8255001a 0x76c04f80a30066 0x34402d804d01f6 0x1a7424d8d230dd6))))))) (q (q (q (q (q (q (w 0x34ac0ca800b094a 0x11c5978027000a 0x34ac5978c3f001e 0x193c40940058972) (w 0x2e00284a5100e 0x128a006c59f16d5 0x91c31c400f913a 0x16e42dd81dd0a02)) (q (w 0x9e30083b10bda 0x11545af862f0b71 0xc2c181861d004e 0x26ac50f878b0f56) (w 0x3482013c6ad0ec6 0x2fc61d4047965e 0x422024c0d319c6 0x26a2012c0250c9a))) (q (q (w 0x24544a984c91956 0x5a422f84630826 0x124012811f0836 0x141c4809d014e) (w 0xc9c14a803306fa 0x11c1bc83751822 0xa22019c061032a 0x65402f8c110642)) (q (w 0x1260238033037e 0x1112012c025109d 0x25c42b80850b8e 0x9408f838d0062) (w 0x9620a83891182 0x106c01289a91229 0x3544a98175099a 0x6f41da8c110536)))) (q (q (q (w 0xcc0df8005032a 0x26a012c049008e 0x5d4018c41b023a 0x30441478049032a) (w 0xcc0df80250642 0x345c3ae404d808e 0x5c421b804b0782 0x1ee44a484cd0e3a)) (q (w 0x254c2b2818f1352 0x112422f8463122a 0x46407b80a700c6 0x255c608828f009a) (w 0x9417f832b0642 0x11c01981bf032a 0xa3c01840258092 0xc60df83211822))) (q (q (w 0x129c1748a330c1d 0x3bc01881bd1822 0x52406288571266 0x34c05c816b0286) (w 0xcc0df8049004a 0x23040028783032a 0x215a012c0470712 0x20440d08031871a)) (q (w 0xc2012c047004a 0x11c01287eb034a 0x941c68cb2804b 0x30c0444025808e) (w 0xce10f8a728063 0x1c4c24b83e3068d 0x12603686d2808f 0x12e4c98aa91355))))) (q (q (q (q (w 0x13600c801b0569 0x10602080430ae5 0x155a02dc2a905f5 0x2df4498405f8b82) (w 0x2261ac8c58810b 0x2aa04bc6e71271 0x21045c1409b8076 0x27e1658798813b)) (q (w 0x124a052c5170101 0x260c5a340a7899a 0x25e409c8699059e 0x283c17b84948157) (w 0x61205cc9830cea 0xec29840418082 0x2e0c39b83e30036 0x1ee454d869f0a12))) (q (q (w 0x28cc43c892f1326 0x24444388348817f 0x6c2178b831326 0x125434f85090076) (w 0x2a6c062c7b90e6e 0x19e4376809a81a7 0x1a7c2848cb70d12 0x23a445d87b90ec6)) (q (w 0x11a04dc879125e 0x12c443c892f070e 0xec4f18b8319da 0x6c34f8495016a) (w 0x14243dc8737092e 0xfec3668738808f 0x264c39b84f307c6 0x2ca206ac7b91706)))) (q (q (q (w 0x17ba07bc44904de 0x112c1f580fb8e4e 0x2e0c4c98a0f09ae 0x60c59440fd8f66) (w 0x28c454d410991e2 0x10c3e0411381a6 0x3144234806b030a 0x3b44d98a0f0896)) (q (w 0x2df45f087b31326 0x45e3d48818822b 0x4660f880c30d65 0x19e45c488af0309) (w 0x2dda08dc7b9176a 0x47e606811d873e 0x199c035813516c5 0xbec18581f10d5e))) (q (q (w 0x2f8436b82a9181a 0x7741aa85908287 0x61c07680c30cc6 0x1d6437b89b30c96) (w 0x1e8432c8131026a 0x22f455687d908a2 0x25a0b0c8b710ca 0x283c3c28a0f0172)) (q (w 0x30b43a3893a812f 0x25c49c88e90de2 0x25e19880ef19d6 0x150c31189950ff5) (w 0x16e077805a82d3 0x12a0b5c0ef085d 0xc6c42c404b84de 0x5b6424885d183e)))))) (q (q (q (q (q (w 0x3bc4328115116d 0x252a08ac0ef117a 0x44a0b7c9130c9e 0x198c3b64171822a) (w 0x44c08a816e82f3 0xe8c0bd88488227 0x4561548ba5067a 0x1b743b186ed0cc9)) (q (w 0x10ac470416f8d5a 0x3520bdc93b1192 0xe435687970202 0x260048bae8203) (w 0x3bc48f877d1045 0x60e09285e10d3e 0x20bc49c83090331 0x313c21541899176))) (q (q (w 0xc24065419789a2 0xf8c01089fe8343 0x125c1b182f90cb2 0x17409a86cf13c6) (w 0x151c1db86ed0dea 0x1761848359185a 0x22fc45e8717118d 0x6f61ac8624834b)) (q (w 0x14ca0dfc545004d 0x21243048ae306b2 0x7de571805683c3 0x268c4ce41fb90be) (w 0x18441bf8a6a8407 0x9561468a06846b 0x22cc4588161118d 0x3143d741618bc2)))) (q (q (q (w 0xd644e540c581de 0x217435187f084ff 0x6f4461428391be 0x22f443288b11182) (w 0x55445b42859166 0x18f40d6415581de 0xa3e22889928513 0x217a149c0ef0fb2)) (q (w 0xe1c3b0427f84fe 0x2d1c4a242958a26 0x208c3be88ba8537 0x267421684ba8577) (w 0x20c444a883a8597 0x2da426982a9103a 0x1b5c37b82cb199a 0xd5c3f642cf97c2))) (q (q (w 0x234c4748939105e 0x1b6c1ca82bb059e 0x155c5168679030a 0x1a742d78b2d0f72) (w 0x20d2167c12502ee 0x133c269847709fe 0xc165872916d2 0x19e431481850302)) (q (w 0x3ac0728a2d0eee 0x1a7c59687b901de 0xaec09281770d3a 0x60c06c80a085cf) (w 0xd0a174c1250d3e 0x24e441786f706ae 0xb9c5f088d311d2 0x5dc34e82bb05d2))))) (q (q (q (q (w 0x11aa167cc01059e 0x4e45c288df0096 0x2ad45f242e79096 0x20465d84e5078a) (w 0x87c45842e98b32 0x87c46342f191aa 0x185c49f42f7928a 0x87c187c7810a3e)) (q (w 0x19e40c0801f056e 0xc86314869f0f72 0xc82193c2a91129 0x16bc31682e705d2) (w 0xb3c1ca8b2d0eee 0x27841b288048643 0xd0c2fb87a508d6 0x33b44348b8511be))) (q (q (w 0x278c425813916ca 0x1eac5f086f70f72 0x1ff4464432b8ec6 0x1a7c16588b909a2) (w 0xcc63dc8679030a 0x16bc29383210656 0xc861ca8b2d145a 0x27841a182470775)) (q (w 0x24e445d82970612 0x21e449788d311d2 0x16bc29383950642 0x2f8437b87b913c6) (w 0x332190c7630f56 0x18244438b230276 0x4e427f8d2105d2 0x348c30280d108da)))) (q (q (q (w 0x149c19080050f06 0x28b436e82cf0b5e 0x3362ab8177165a 0x198a174cacb11b1) (w 0x23042f783ef0ad6 0x1ee433c8181117a 0xcc15b830e8643 0xbdc26789e10642)) (q (w 0x60431489e30596 0x19e40c2806d0d3e 0x1a7c17882f78f72 0x18b42d7839505ce) (w 0x2cb43bb8629145a 0xc3e2ab80cd014a 0xe54198839505cd 0x155c1878b2d145a))) (q (q (w 0x155c5f88a60861f 0x309c1f7855b0532 0x29461983c51a42 0x1ddc24d800503ca) (w 0x232052c177165a 0x3bc5b189d1085a 0x2cb45168139025a 0x143c1817701a2)) (q (w 0x2943048557072a 0xb3c0bb830f0c0a 0xc24025408d819a 0x300445d80a5937a) (w 0x5dc69188e91272 0xd6455b408d811a 0x33647a88c712ca 0xa220f2c8bd1909)))))))) (q (q (q (q (q (q (q (w 0xd643f64299840a 0x3bc05085e0859f 0x29a449d430f81b2 0xcae03181da8643) (w 0x239448d8747116d 0x43420a8b6c8663 0x149c1988101021b 0x30045f086f7011a)) (q (w 0x81411485788663 0x2e943fd80eb06aa 0x29cc42d87ed137a 0x246c48a88b70eca) (w 0x244443888cf04b2 0x2f8436b817711ca 0x17141a58cf08693 0xd2428e85270202))) (q (q (w 0xcc60468c010662 0x246c45b8c2d1239 0x23821bac8e5119e 0xde646f8b850dfa) (w 0xde41bec32b10b5 0x2f8437b83750202 0x23429383311802 0x192c1aa87c88663)) (q (w 0xe1633180c30b22 0xd44077878f0bc1 0x22dc3b28ccf11a2 0x233c47283311802) (w 0xb341594389811a 0x1a7c386806500ce 0x33c2166cccf0a12 0xf5422e844504ce)))) (q (q (q (w 0x99c272818284cf 0xe2460081770736 0xe8e1438b7e871b 0x30041cd82670305) (w 0x309a1d8c38902ee 0xe8c1d88829078a 0x5dc1cd8267071a 0x117419883891802)) (q (w 0x1d9466743898712 0x233c48e83591802 0xe361c4808d11ca 0x117468384170b95) (w 0xebc311826f0a86 0x1d643a886f71306 0x237c4708b850f32 0x2d543e143b19196))) (q (q (w 0x1a5c5a08a2d01ea 0x22c1e684f708ca 0x12ac20083ed00c6 0x11741ea89fd088a) (w 0xe341c483d50762 0x84433640f59802 0xd941d78bb9175a 0x180c37b86d71306)) (q (w 0x1d643a885470266 0x1e6426880cb05be 0x237c43488d50bc2 0x232c47088b1170a) (w 0x32e60083890662 0x25944a381a11191 0x23da0d0c1390f52 0xe240d088b3032e))))) (q (q (q (q (w 0x3d40658c010bc2 0x25a065c5570662 0x234c046890f021a 0x25e0658c011176) (w 0x2ac43da81e902d1 0x19641f383ba81eb 0x24e41848879175a 0x1eac1a183af06aa)) (q (w 0x1b5436789e30dda 0x147407a85e11772 0x243c2d78527012e 0x23a449c8309011a) (w 0x234c60088bb0552 0xc2446983210196 0x23a449c8c011176 0x112450e40978196))) (q (q (w 0x28dc1438b7f0782 0x6242728c3310f6 0xe6c13385e1123e 0x2344878177025e) (w 0x300445d88e911a6 0x172a04bc0970196 0x27f4222841704ca 0x155c1a389b10892)) (q (w 0x4361ea86230a86 0x4342f0891f00b9 0x1bc437a898313c6 0xc2404b893b185a) (w 0x23a449c8c011176 0x21e4497890f11a6 0x33e202ec08d0196 0x126c046809902ee)))) (q (q (q (w 0x19aa02ec05d02ee 0xf413b808d856e 0x216c539835506a6 0xaa445087c7052e) (w 0x251444688c712ba 0x250401940978272 0x193c02e88c3110a 0x4363b2831a8197)) (q (w 0x324406589171236 0x24d2065c05d1802 0x32c0b4c90f0c9e 0x116428340cb80ba) (w 0x65e0318b3e8313 0x308c220806310b5 0x32c02e88c311b6 0x2e1418d41a19802))) (q (q (w 0x4041be826591be 0x300406584290a4e 0x175c45d41a18342 0x1740d08939126a) (w 0x11b41b141a19802 0x6860d381a084cf 0x239460080331165 0x23a4143c8eb10da)) (q (w 0xdf408042df9196 0x76a080c4290a4e 0x30040804197832e 0x40616f88cb11d2) (w 0x1e0a190c1a10739 0x4b407780051466 0x40400287830642 0x2aa080c1a111d2)))))) (q (q (q (q (q (w 0xcc46141a1861e 0xcc603f81da8643 0x1741a3c26511b5 0x308c0d043899802) (w 0x300402e895d1186 0x1fc20d0c3890202 0x1a543a688610dc6 0x231c187855712f2)) (q (w 0x32c0d083891802 0x6e4672438d8202 0x3644648a8319c6 0x29cc3d482bb0312) (w 0x1c0c18482ff0ec6 0x300418488670a5a 0x2f4c1c681a10712 0x40428b80cb04fa))) (q (q (w 0x6841c6831b0aae 0x364045810e8343 0x25741ea80ab1382 0x1782055c5571186) (w 0x17461180ab03c6 0x4e460080cb0202 0x3bc20640ab8712 0x40642d8a7300c6)) (q (w 0x33fc38d410f918e 0x133c22a80e70cde 0x23045c1899314e6 0xc4418988bd10ca) (w 0x178418d81390612 0x32c055810f06fa 0x2ae1c481a11802 0x1f92087c08b08fd)))) (q (q (q (w 0x68c2ab891f0662 0x24d445d830911a2 0x300405588d31272 0xb7c055c05d0196) (w 0x686055839c8197 0x32c0d081011165 0x2ae05588e91196 0x21842ab40cb834e)) (q (w 0x125a0d0c49b0203 0x9ac0be806b0442 0x1d342278503099e 0x1cdc5da84310ec6) (w 0x1e0c5f089b30f72 0x23ac43688e5000a 0x32c02e88f111d2 0x18c4e0405d8156))) (q (q (w 0x3bc5b185c702fb 0x143c1839d025a 0x2ac065884b00ba 0x278c4538bca80bb) (w 0x32ec0d586f5155e 0x17dc4c440ab8e8e 0x11445c288df11c2 0x2ac2ab40cb919e)) (q (w 0x22c43ed84510196 0x300402e88cf11be 0x32e54a805c8157 0x25433f824300b1) (w 0x267c34282b7067a 0x2dcc37686f3026a 0x2c7c1ac807d0506 0x2b344b282a908a2))))) (q (q (q (q (w 0x5dc44688c70fe2 0x2b3c4de88c880b3 0x246a02cc059012b 0xf9202cc059012a) (w 0x19ac33c81e3856e 0x9c408e83010dc2 0x3ac018424384ea 0x4c41218a0b13ae)) (q (w 0xaa41388283026a 0x231c3f88acd12ca 0x90e0bb8945111a 0x1acc1708a650359) (w 0x30c09a87a084d7 0x165407280eb04d6 0xaa4184827104ea 0x232444889470fe6))) (q (q (w 0x300400f42758a4e 0x9f4184809284fb 0x164121827506b2 0x159c60080ab0196) (w 0xb3c0bf8a0a8127 0x24c5568bd10612 0x32c02c824302ee 0x1662b38c010156)) (q (w 0x244445b816f1239 0x2ac600856700b2 0x1ccc55740598196 0x6ac26f8bcb06ee) (w 0x300402e88b106f2 0x159c0b7409380b2 0x2ae4638965128a 0x4841dc8c7d05f9)))) (q (q (q (w 0x2d4c0f4883d1072 0x1bb4367899f1392 0x6ae18482a9075e 0x278c3d589e10775) (w 0x8143fd86d50d9e 0x149c1aa83530d7e 0x224418480910b5e 0x30c1354243928e)) (q (w 0xcf400e8205047e 0x1b3c4cf89c9181a 0x4c412183430dda 0xaa42b38527026a) (w 0x90e4a388910612 0x61417e806b0061 0x1b5436886790dba 0x3ac35f82050ff6))) (q (q (w 0x88c1aa835301ca 0x251c0d582430fda 0x2442d785671122 0xc241548557051a) (w 0x2ac00f830914d2 0x300402c8093152a 0x29a448e405980ba 0x2a5405580590eca)) (q (w 0x16602e8c010126 0x24646d8c0104c9 0xd4c667409380b2 0x19ec3cb811d058e) (w 0x2f84596827304ee 0x231c4ae82a9052e 0x14fa055c945111a 0x2ee42f083db1242))))))) (q (q (q (q (q (q (w 0x155c367898303f2 0x154c37686f10e96 0x5dc0b383af09c6 0x317c4e4416782a2) (w 0x14442f1879d0dae 0x1b4c06187610d66 0x154c232874b0026 0x4c42608cfb09c6)) (q (w 0x159c0bb8121026a 0x31fa0d5c151110a 0x1fb41a889bb09c6 0x230c61181670356) (w 0x18b4055805d0fa2 0x300432785270ace 0x432055c09300b2 0x245c48d8557072a))) (q (q (w 0x2592055c0590156 0x59e4a288c702de 0x59c6118a6912bd 0x164600864f0ace) (w 0x22da02cc0ab0126 0x24742ab839502de 0x159c05580591222 0x9dc14440598126)) (q (w 0x172049c35506a6 0x55421740ab962a 0x1ac03685788357 0xa5c284827304ee) (w 0x11cc0d585e083f3 0x16428b805d1802 0x30042eb88b68357 0x6ac48d80ab122e)))) (q (q (q (w 0x3bc05c405980b2 0x2e61d985568157 0x1642048cc501c2 0x1384413405980ba) (w 0xaa426f88f707ea 0x2e620d5c8cb1166 0x89465f42238b32 0x88c47b85f70d86)) (q (w 0xaa447a805d0356 0x1641ce88cb1166 0x17458a805d0806 0x88e32788f08357) (w 0x6ae02c88e50356 0x28e42248121032d 0x65e20483d513fa 0x48459e8ba309f5))) (q (q (w 0x65c2f080ef14f2 0x102402c8c011166 0x1c5202cc05d0356 0x100c555419781de) (w 0x1620d5c3950a2e 0x13842424243834e 0x11c40a142658812 0x3bc3d783630796)) (q (w 0x1cdc1ce812d0287 0x21b429388e50f72 0x23d400287831196 0x17413280590486) (w 0x5dc02c869d000a 0x119439f83628487 0x2bbc0d5812d04ba 0x1a7402e84e10aa6))))) (q (q (q (q (w 0x164002878302ee 0x5ac46340598486 0x20ec1548b528357 0x1afa121c8df118e) (w 0x8341808227051e 0xaa414b8b2b0aee 0x223446f88c712ca 0x1441ba85af128a)) (q (w 0x300402c87630dda 0x22444a3832684bb 0x219468442659192 0x2cac3d28a49117a) (w 0xa3c13285f7185a 0x19d43b187b70dda 0x9741bc80950f66 0x17454a837500a2))) (q (q (w 0x30043b186ed0b5e 0xd4c14c425d80b2 0x26f41a187fb06aa 0x25044618c230fa2) (w 0x19d43b186ed110a 0x148c4fc426b8f66 0x193c13542758a42 0xaa404942838a4e)) (q (w 0x1d9445b8561075e 0x1bb4141891110e2 0x9ac3d986750ec6 0x24c1a1426b8a4e) (w 0x30941358c908127 0x9760d3825d1802 0x187c3fd820b0359 0x292439186b518ce)))) (q (q (q (w 0x23da0d6c2a90bee 0xe7445981ad0196 0x1eac3db87b30cea 0x23bc47287630e9a) (w 0x21b447588cb11ea 0xada065c52700b2 0x17bc59d870b00d6 0x32c11141ad884a)) (q (w 0x50a065c25d11ca 0x143c187b90e6e 0x50c1ce812c8287 0x232c47a88e50196) (w 0x32e293825d10da 0x2f4c06c86fb0eb5 0x156c0f4819105f6 0x231c01a87b51562))) (q (q (w 0x50e113833c825b 0x64182857906aa 0x1c644478bb9026a 0x19ec09685e100b6) (w 0x2f8415486790cea 0x300446387b90f66 0x251444688df12ae 0x4b602c851d00ba)) (q (w 0x26ac12385fb0f19 0x264c4de83430f5a 0x149c43488b1170a 0x7c18480f48323) (w 0x1784055801e81eb 0x6443d9851d01ea 0x4b45f086f71802 0x3d606580590b5e)))))) (q (q (q (q (q (w 0x1c64096c1210ef5 0x19e4463819181de 0x8244ba425d8f72 0xa0e0c487d904d7) (w 0x1d8c3d980ab1186 0x33cc2f08c0104ba 0x16428e805d01ea 0x5c59d40ab8196)) (q (w 0x1a540ee80c318c6 0x142c37682270452 0x2aa07ac1230cb6 0x112464640ab834e) (w 0x31d215dc9930533 0x264c44784490b8e 0x2f844d982bb0bc2 0x2ac45980cb00ba))) (q (q (w 0xf0403180d68577 0x13846838443098a 0xaea06bc3fd08ba 0x126a15dc0ab073a) (w 0x5dc15d82c78132 0x2d2402d42bb8196 0x1b5c60088b30b8e 0xaec67985e117c2)) (q (w 0x147406580ab1196 0xcfc44140ab80b2 0x1d8c376812306ae 0x16942db85cc8197) (w 0x48431342bb89c6 0xd6459582cf867e 0x1d8c37682bb12ca 0x2514446829704de)))) (q (q (q (w 0xaee065883b1236 0x17415d81ab0bc1 0x237c0bb80d10156 0x309448d8c01118e) (w 0x2cf20d5c17701a2 0x80214cc1230532 0x2e0c34f84cd0242 0xaf622482bc8577)) (q (w 0x8043ad8121167a 0xa6441d84e115de 0x237c23d8b4101b2 0xc7214cc05d006a) (w 0x774033870f08f2 0x3d426c86bf074e 0x313c18282270452 0x66421c82a70542))) (q (q (w 0x48c1ab82bf18c6 0x4b434f40f581de 0x296a0ccc0ef025b 0x2bbc3ad808b08ba) (w 0x3d441d855709c2 0x12b42d782990bc2 0x255c46f888d128a 0x17401a88c700b2)) (q (w 0xafe06588c68533 0x1d6c59e86550d75 0x138c67d8aef0242 0x11ec5a080d9006a) (w 0x19e40c885e085bf 0x20ec03c87b905be 0x6ac14c895d057e 0x34446f8c01118e))))) (q (q (q (q (w 0x174055805902ee 0x7540eb8a628323 0x11ec2718aef1a26 0x233c5c281528357) (w 0x30040c8852710d2 0x227c61441538b5e 0x26f42b0826f06a2 0x26aa14cc0230612)) (q (w 0x247444889e115ce 0x91c1ac835313c6 0xc2404a8561130e 0x3ac0c342bf8046) (w 0x149c14c82be85bf 0xa3441042998b5e 0xc24188816105c3 0xa645c184cd0106))) (q (q (w 0x2ac0c88c0102a6 0x1b4c38d416180ba 0x1e9438988650626 0x39c07683591656) (w 0x10bc0ac844b01de 0x1eac1ba80510536 0x2e0c4c987630dda 0x6442f08c010a4e)) (q (w 0xa640b0815980b2 0x644055805d02a6 0x17820a9c5af1802 0x54c2ab41618c4e) (w 0xae214cc09102a7 0x4841ed831b0356 0x234406c86270946 0x6ae011830908f6)))) (q (q (q (w 0x6ac2f0819700e1 0x644055805d0532 0x236a0d5c1531802 0xafa14ccb850636) (w 0x1c215cc0230bae 0xa6415c81590bae 0x2ac02e85270356 0x69c0a98c010322)) (q (w 0x5665c2809c82a7 0x2720d5cc010322 0x2eaa14cc0230612 0x191c32285a70c22) (w 0x1c6c12485908573 0xc441d182b906a2 0x23043ec84cd0626 0x39c076844910ca))) (q (q (w 0x65c249809d0536 0xa642f0812d1326 0x1d8c376874d0f56 0x1641cd81ab005e) (w 0x30040a9819102ee 0x40a0cbc05d0156 0x11ec1848b4101b2 0xbc3ec41ab8046)) (q (w 0x232404a87310aae 0xa6c07788b110ca 0x6ac2f0812d1326 0x2ac0cb87630f56) (w 0x30040a9819100ba 0xd5c6448822805f 0xaf40eb419786a2 0x3640908b8d167a))))))))) (q (q (q (q (q (q (q (q (w 0x11cc23d8b410c4e 0x1d8c14141ab806a 0x54c600802f1186 0x17840cc819100ba) (w 0x2ac60081530356 0xe74017c1a700ba 0x646170839a82a7 0x12628480490d3d)) (q (w 0x12407580e5070d 0x23dc0c882228357 0x1f741c881ab0e46 0x21b4239828f0a1a) (w 0x22cc47788cb11d6 0x23940bb8b2d0eee 0x17820c8c7630e9a 0x2394459819102d6))) (q (q (w 0x138457780288323 0x644014c49b0d3a 0x164055817702a6 0x1092111c02f00ba) (w 0x290c1f6850d164e 0x13342448aef0986 0xf0c11188f11352 0x66c1b187af08ca)) (q (w 0x64400287830d3a 0x1ee459687370eee 0x17405584ad11ca 0x16447788eb02ee) (w 0x64601781531166 0x11ec25180d90575 0x6642f0419b87aa 0x54c45980ab0336)))) (q (q (q (w 0x88e02e8191005e 0x4845b1806312e9 0x1194077805d148e 0x1e0c3dc873706c6) (w 0x88c24d88b3000a 0x5dc01781530322 0x292444d863280bb 0x162c01388dd0c36)) (q (w 0x264478805d11ee 0x1194081830b0606 0x1e2c3db873706c6 0x2ac3b187b90f5e) (w 0x23bc46588eb10da 0x5dc24d819100b2 0x143c180ef11ea 0xbc0a988b30446))) (q (q (w 0x1766008378805f 0x2ae4698cd7119d 0x22ec45b8b6505ed 0x2ed43bb88c51802) (w 0x146c04087b9165a 0x40e2d7862d005e 0x40a0a9c3570f29 0x146c0404103952a)) (q (w 0xca111c02f0323 0x170c0e5882f1062 0x2ac55b8ba50196 0x19ec3dc8bb5024a) (w 0x8fc1b540ab97c2 0xd0c5bd8a8b0e1a 0x235c66d82f1137a 0x233c46f88d9170a))))) (q (q (q (q (w 0xbac46988d510d2 0x1ecc56987630dda 0x58c0178b2d0eee 0x4e417b40ab8156) (w 0x3052092c7b9176a 0x22544f085f9035a 0x24bc49c89310252 0x1bb4175812510f2)) (q (w 0x1ee433c87630e9a 0xaa43d98a5d0cea 0x6b61a4890e824b 0x1ddc17580ab024a) (w 0x2a54055c02f165a 0x16bc31681030446 0xbc28d843a8207 0x12c4de41258206))) (q (q (w 0x237c60088b1170a 0x56660081588097 0x15cc2b6856b0e01 0x88e539885b002e) (w 0x88c1f6834b0885 0x143c59680630eee 0x24e44a7895710b6 0xc8a141c5af005e)) (q (w 0xfb422182998892 0x18c59687770446 0x22ec4608b930362 0xbc0bb82831802) (w 0x49408185af0c5a 0x33442ab42238096 0xaee5d280630573 0xa0a15ec13910b6)))) (q (q (q (w 0x494081862d014a 0x1322025c04b0446 0x29609081231a02 0x2262025ca950095) (w 0x12c048410388ca 0x12c60080708123 0x24e404b891a824b 0x92413a866a812f)) (q (w 0x88e0bb82591736 0x88c0c28c7d1749 0x7a40e4801d040a 0x9bc468835306aa) (w 0x26f418483431392 0xbac1548557012e 0x1e2c376804b024a 0x19d43dc86790ec6))) (q (q (w 0x39c08d40978f66 0xf41aa80308237 0x231c5d289d301ca 0x4e442d80171802) (w 0x5dc446893912f6 0xf3a092c7b90cf2 0x133c2ed85d90176 0xf43e184bd0f8e)) (q (w 0x2ed43b187ab007e 0x88e3d98ad30f72 0x15ac34086f907f1 0x46c111868300de) (w 0x216c5398189002e 0x22ec5b288c30a8a 0x1d8c45f88bd10ca 0x24bc335406f805e)))))) (q (q (q (q (q (w 0x61208dc1390492 0x74102811b0576 0xd4c1aa81e90392 0xd0c4e4826f11a2) (w 0x1bc15489bd0612 0x1d8c37681251802 0x1ecc33a87b90cf2 0x159c02580970852)) (q (w 0x1ac0c2401d8122 0xd4c33582b70492 0x9cc13b80eb199e 0x231c14b81f9023a) (w 0x22344a2891b1802 0x1ee433c895d11be 0x2222037cbe10cf6 0x161c0528225174a))) (q (q (w 0x146c46f806f0812 0x12c648406f8ace 0x1f6c2248c708123 0x25e3c581890b72) (w 0x25a052c2790369 0x10242be85890ec6 0x235c2a28091095e 0x74037851b11b6)) (q (w 0x7ba048c02f0096 0xd540f586db026a 0xd0c46887fb112a 0x230c61187d10aae) (w 0x22144a0894b1802 0x19e43b186ed122e 0xbc3d986750f72 0x3ac1a98c7a812f)))) (q (q (q (w 0xd0c4e4827304ee 0x22fc15489bd03f2 0x1bb4489893d10fa 0x4763d986750ec6) (w 0x25c600864f0219 0x244025801d00de 0x24642f04097805e 0x2a3c5338aa70782)) (q (w 0xd4064810f0e96 0x4845a7410d8812 0x1fa45d2807f024b 0x138c3e741b5917e) (w 0x112410c811100fe 0x30040da85450b72 0x8940a9810d0312 0x10242be85870b12))) (q (q (w 0x1e2c39b8097095e 0x146c04887630f72 0xbc025801d00de 0x18b405588c2803b) (w 0x6b4327801d0096 0x15e2037c01d1802 0x89c1148683121a 0x216c07580e5174a)) (q (w 0x255c4bd88c70272 0x5dc4a2888d1272 0x1ee433c87630dda 0x308c29b88c28123) (w 0x2f241e0817c812f 0x5dc45f8b930362 0x24404b87b315a6 0x1bc2148c01068e))))) (q (q (q (q (w 0x175c025802f003a 0x30041a38091012e 0x12c00e806f0852 0xe441aa81ee80df) (w 0x143c4688ccf1516 0x252c4a98c231186 0x1ddc3d98ad3122e 0x2460178557165a)) (q (w 0x9cc13b8021019d 0x113c2df8bc90722 0x22f45c98c7313c2 0x1d8c3a688c1116e) (w 0x2b4c2a2896f0eee 0x24408e85d70f66 0x2cb46008c91184a 0x86017804b003a))) (q (q (w 0xaa427181050bc5 0x255c46382430a1e 0x19ec3d98a5d129e 0xc24049409197c2) (w 0x21f445f82a9137a 0x1d8c376894b127a 0x1782049c7b30cea 0x155c5dc808b0e82)) (q (w 0x308c3e888c30e96 0xd43d986750192 0xd2c48385568117 0x1f645c98bc90782) (w 0x2b4c04987630312 0x22c2eb802f0f66 0x8460083470122 0x1bc017804b003a)))) (q (q (q (w 0x2e142c98766803b 0x17dc3918c011162 0x237c47088d7119e 0x1eac3a688d510d2) (w 0x86017801d0ec6 0x1b6a025c71f0c69 0x81435f866b0492 0x27241a9835503da)) (q (w 0x251c44882a90686 0x1c7a037c9511192 0x1e9431a88650626 0x17dc61683591656) (w 0xdd40b3809500de 0x1bb42d780211802 0x1ee433c87630f6e 0x159c00e87b30cea))) (q (q (w 0x4e40c94021805e 0x1be4b289391172 0x12bc0b78395118d 0x237c4b2835900de) (w 0x232037c567128a 0xd4c1aa803d0e56 0x254464834305fa 0x224466f8a731802)) (q (w 0x5dc49d8ced128e 0x1ee433c87630dda 0x2f8433d87b30cea 0x92c43c8c8e8117) (w 0x1e9431a84eb0626 0x17dc1ac8acf1656 0x1d8c3db86ed0116 0x25e124866a8123))))))) (q (q (q (q (q (q (w 0x192c138835301d6 0x9941a1811f05fa 0x2ae4a388911192 0x89405585f718b9) (w 0x15f42c380950b12 0x17404884091802 0x1bb42b3851b00de 0x1ecc33a87630f6e)) (q (w 0x740178be10cf6 0x2682010c0210b5e 0x236c47088d70bee 0xf5c095405d91be) (w 0x33745d984af006a 0x257c327891d0116 0x1be02e851b12ca 0x22e4a2816f1111))) (q (q (w 0x333c04989a11845 0x22c60085f706b2 0x74017805d00de 0x116a010c0210ace) (w 0x1c8c1c5899d0e62 0x1b2c36287070e0a 0xde2037c6c70d92 0x2dc03782af05d6)) (q (w 0x29743d280bb0bbe 0x16bc37b89e30f56 0x1ee43a487630f66 0x336c02e8be10bee) (w 0x21a446f88e111ae 0x1cb423a405d91aa 0x3942458673057a 0x177c1a9835503d2)))) (q (q (q (w 0x9bc3868bb90bc6 0xc241a187fb1516 0x300446480950552 0x1bdc36b8ad314ba) (w 0x25645f0850f0f66 0x25444b289471122 0xbc00e802100ba 0x89c2c7856e80df)) (q (w 0x19ac0f186be8117 0x231c0668301026a 0x8340458557072a 0x333c33c867b0eee) (w 0x143c5f08b2d159e 0x22344a789570f72 0x1bc1ac85af128a 0xbc00e802100ba))) (q (q (w 0xc44189804a8123 0x1d8c5678ccf0f6e 0x31a025c88106b2 0x22fc45e88650176) (w 0xc2418883131492 0x12c3d587b709ae 0xd643b18b61199e 0x1bc0488c010bee)) (q (w 0x74010805d0b5e 0x175c464404b805e 0x1be4b2895f1802 0x162c048cac90e25) (w 0x257443f809388de 0x2514446894f12ae 0x2ae3b187b70f16 0x27b205bc48f12a5))))) (q (q (q (q (w 0x2dc4cb894b0176 0x2d8431a84d70496 0x83405585f70f4a 0x1bc1ac8acf1656) (w 0x1d8c37687ab0f6e 0x74017805d0096 0x165c2b7401d8042 0x1e1c3d382c30666)) (q (w 0x29741a983550ce6 0x92c2b740218f66 0x814197404b844e 0x333c23580210422) (w 0xfc061405d8a1e 0x1a7c0c28573002e 0xb0c15683350666 0xd5433981dd0f4e))) (q (q (w 0x29743dc867906a6 0x97c241403f8f66 0x2a54425406f9526 0x8940378351069a) (w 0x232c28d868b1526 0xc5a037c02f003a 0xcdc120869f011a 0x84c2b68c5b008a)) (q (w 0x23616887b315a6 0x42c046824d0d71 0x23ac43682d11286 0x84c59687771196) (w 0x7447687b315a6 0x3004645408d805e 0x484264884a8157 0x2e0c266815d016f)))) (q (q (q (w 0x2cb43bb856d07da 0x2da05dc8ef15ca 0x91409d834107da 0xa942ee40c79196) (w 0x133406386b90bf6 0x84c04680bb1706 0x21b40378ae511de 0x23dc47688f51196)) (q (w 0x19ec3d98ad30b5e 0x236017801d17c2 0x228405782a50e35 0x153431140c78d3e) (w 0x17ec05880c303ba 0x6142ee85e3002e 0xcdc12083330d3e 0x21b42b68c5b008a))) (q (q (w 0x1eac47688cb11d6 0x29743dc86790ec6 0x2b9459687770f66 0x8cc5c1404591de) (w 0x23dc1a880450b12 0x13345cc88f6808b 0x11405d85891706 0x1bc017808d11ea)) (q (w 0x23a2022c01d11ee 0x111457e806310b6 0x2c4c1e0829900df 0x23943d98ad311ea) (w 0x2d3c03f84ae811b 0x1722058c1211096 0x23a436087c3099e 0x110c10c827b07da)))))) (q (q (q (q (q (w 0x814058818500c6 0x1bc3ee83c1147e 0x16e4123844908b2 0x232c4758ac9177a) (w 0x28343e3406f8a8a 0x102411288e91096 0x232c2be857f07da 0x57205dc7b9176a)) (q (w 0x1bc22c87dd0162 0x23405d85890b72 0x232c28d864f11ca 0x23b447a88f10a8a) (w 0x2ed433c87630f16 0x1143d98ad30f72 0x2da037c01d005e 0x209c2718cfb0206))) (q (q (w 0x232c090884b0246 0x2cb43bb87b314ba 0x2c632788e4811b 0xccc2ee85f506d1) (w 0xd0205bc3511196 0x572066c0630d62 0xf0405880cd016e 0x1ecc56988f11626)) (q (w 0x2b94477808d030a 0x2de3dc867911ee 0x2da066c26f0571 0x7447a804500de) (w 0x13344214045805e 0x177c2328335098e 0x1ecc52e85f70e92 0xcd453f406f8242)))) (q (q (q (w 0x17dc16a8635099a 0x6ac19c40b78242 0x2ec47280cf8e46 0x4d403780b70b12) (w 0x232c475886d0a36 0x1edc3a6804511ea 0x743d98a5d0ec6 0xaa419c406f805e)) (q (w 0x29742fb88cb0bbe 0x1bfc30e40b78f66 0x18d44e684d706ba 0x17dc465886d05aa) (w 0x40e3b187b70f56 0x1c8c03582ad070d 0x2ec11288e50f8e 0x2dc08185890afe))) (q (q (w 0x1bc34f8185002e 0x21b428d87a911d2 0x11447688cb11d6 0x19e43b1874d11ea) (w 0x2ac017801d0f72 0x232c47a80450bee 0x2e6a00ec02f003a 0x300417340458e2e)) (q (w 0x237c46a804511a6 0x116017801d11ae 0x2722037cc0116c9 0xcd4075811b03d6) (w 0xd0c468824706a6 0x4e443c89bd0612 0x1ecc33a87630dda 0x4e449c893100de))))) (q (q (q (q (w 0x237a022c02f008a 0x231a037c8e102b2 0x1cdc2ab839506c6 0x80423285e10f72) (w 0x259441d84e319f6 0x1efa055c1230242 0x234419a820102fe 0x294c184834309c6)) (q (w 0x1bb40908177117e 0x1d1c28c40b78ec6 0x116a05dc02308e6 0xca41aa83c70b22) (w 0x1194390866b18a2 0xc4c26388650492 0x133407780ed0622 0x124c3bd809d0536))) (q (q (w 0x2dc05d85e11326 0x1d3437681211802 0x1ee439b87630f56 0x3bc46840b78b5e) (w 0x7401780b68207 0x4166628200816f 0x17843bd80ef0705 0x2ac05b8121020a)) (q (w 0x2de00e804500de 0x155c1ca81a51845 0xf8c212848d0f5a 0x3bc26384650652) (w 0x124c14d877b099a 0x12b408285e11326 0x1d8c3d5874d0246 0x1bc05587b90e6e)))) (q (q (q (w 0xbc00e80450242 0x5fc5be4045816e 0x3bc0b0406f8f82 0x9bc1a88c2e8157) (w 0xe5445889bd0686 0x1d8c37688e10aae 0x30045c2818e816f 0x235c46f80b711b6)) (q (w 0x11744c540b7805e 0x4361458556820b 0x2b3417b859904a9 0x2ed442d891b0aae) (w 0x30042d789390f72 0x46e4b2810512ca 0x1ac13b82730af1 0xbbc0d1411d852e))) (q (q (w 0xefc11287f10f8e 0xadc19d411f94e2 0x1a7c5f081a300ca 0x1d6c60e8ce48257) (w 0x1a0c4bf80370ae2 0x246c031888d0516 0x4ac2ab87f10372 0x47448d811f0a32)) (q (w 0x205c2f0811b12ba 0x39407580631076 0x32c305877701de 0x231c596869f10b6) (w 0x22344b289391802 0x11400e802f128a 0x954556411b816e 0x5dc2cc87470736)))))))) (q (q (q (q (w 0x20e1848082823f 0x22ec46085e9116d 0x146452184650106 0x1bb40158af7023e) (w 0x61406c8bb50ec6 0x20e34f87b90cf2 0xf2403589e1136d 0xe5c45e8865116e)) (q (w 0x20c2f0891f0e32 0x1cdc3b1874d02ee 0x1ee433c8185002e 0xbc00e8c010d3e) (w 0x47e03283848107 0x20e01781050105 0x22144a083211269 0x244438b413b8c9e))) (q (q (w 0x300409d89171226 0x46c041801d005e 0x1a0a09dc045016e 0x1d2c0728037023e) (w 0x22144a088c30182 0xde08680170852 0x106420a81b903e9 0x20cc4078351082e)) (q (w 0x37c1a1845f12fe 0x5dc45f87e90196 0x1c5a086c7630dda 0xf040868bc90a3e) (w 0x18c3d98ad3001e 0xdc3b1818901b2 0x2dc08d8083003a 0x1d8c376869f0276)))) (q (w 0x30043dc8679030a 0x230a007c045005e 0x3c2f08719034a 0x11408d8083003a) (w 0xbc60087b90cf2 0x1f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1062182780209906294825939099673),(1,1805962143481282566),(2,1761313),(3,8117553798961654112403),(4,571996610354788217590283305126),(5,1121528263040679960),(6,1139547610694778994),(7,5132063713876899722334303804456991),(8,810742502202146832),(10,247603725516224686323537100806),(14,9150449853950691901471),(15,12214755382),(16,33067857354168633469377840186987115144480955891746),(17,986406528108871734),(18,15704342561),(19,309521583996821001256193769505),(20,8892317037410118418465),(21,995415378846400626),(22,13826056343),(23,1117019714067316767),(24,32038157726939636452900870),(25,247615513834323594056525152287),(26,14698537099),(28,14362787926),(31,11327975890574078690025982299762274319761003511839),(32,86442144147048117584379915),(34,614076294787637396060374294555),(35,76170370253855136965451798),(36,123615579906890551083130902),(37,13355924648405873598509),(38,517972787932028935),(39,8670956108524597166144),(40,6490995069910369124448569723273248),(41,47834259308566),(42,111829881547431942942285874),(43,4612194975767178207264),(44,9150643533478849101855),(45,93695994163116321102151711),(46,33067857354168633469377841093755266830647962124320),(47,136904701427881),(52,71032915284528045936205938),(55,3800421135787424473115),(56,131955221250102),(57,71032878373012853006155840),(58,3691708065215589379378009461702673),(59,1450151),(60,623996741834561727563032961079),(61,932325396946477086),(62,11806479192865622065184),(64,139104396075234),(66,8486484108109022879766),(67,1139543212648366268),(68,4611978784842451255321),(69,13356005718149585920045),(70,5131925054918252048440466153398299),(71,113808983597131),(72,1010270297844469834767580037213),(73,4103507276490611040609705952638512468616036384),(74,76169041795535761282826272),(75,2028387053007461865898507810070534),(76,16174932113),(77,4422040717582882746451657926844438),(78,1139477230540750880),(79,4612095881731566403616),(80,1058472920454709362),(82,508957339790278673),(83,23624130592),(84,7084360469554777956385),(85,66195551506313385737445399),(88,927847083938414624),(91,614076294787637396062119133215),(92,127007486197895),(93,3568463637567882561882894246960518153323946016),(94,1040418382992457758),(95,8043298377925415657494),(96,1080944732324888602),(97,1823976541990764550),(98,927789355685380127),(99,19109822904841900322993826641530314778),(100,1080984320984899696),(101,2398342472198974070813),(102,91268994965547),(103,479149476632129006880343404043195488919562),(104,1116998271308333089),(105,927789354141868054),(106,34760380900121621876555808),(107,4888602994784963705030073028706335),(109,371),(110,76473745654661374050680946),(112,8670960626971927199878),(113,34759015656392787813941270),(121,212942008510136900825406062598),(122,10414448153371271224838439786769940970523383291933),(123,1121528813869211697),(124,105564860842038),(125,186373932482632),(126,309519467896958272198691831840),(127,15503515783),(128,15772278929),(129,26296534919090934823256095),(130,1139547061341700303),(131,968389382498607239),(132,616563962704912443743230885952),(135,8855369496720516964464),(136,1058466873409667279),(137,4868347819560867213301995561811999),(138,52176093448425660340653438063232688143),(139,1134990675088244760),(140,30829084315358019092299782),(141,5030577381598044779748723530137631),(142,153824246800682805661130817378852448362502),(143,3568283945047157886884918652681718630296182790),(146,1058466322848006171),(147,4612167953620597465105),(148,916146359274931756155043266610),(149,153824246516714214719835415006817818910735),(150,986336149297684502),(151,139104395567159),(160,222846737750257574251306500102),(161,11585037196439035723821),(163,66196141946249932333359162),(165,1134987379708313724),(167,126459072700619),(168,131956093378672),(170,581898014753630906328421752855),(171,16107044894),(173,66499000662538279307149450),(175,1139547609687883890),(178,132506923581620),(180,1080983771161509920),(181,391856601981779999),(182,74962256118053584033284126),(183,309519770349819128640803627040),(184,4665464295148024255744633737576479),(185,121509928059022),(188,1625818158386462726),(189,5801393134317497750423480742182943),(192,10551947481160811274251),(193,65894353213230434427863071),(194,1288047087694594062),(195,1288047087694561294),(197,1121528813870399654),(198,170161124172583240076370522944585802842146),(199,66528037625912),(200,1139543212648349811),(203,76473450240959693707501622),(204,986336150841196575),(205,69823546725036846611693599),(206,7505070978810781734718419558088734),(207,37783174906860529969782809),(208,1058459724771737633),(209,508942495779119121),(212,9335173996571838972018),(213,1012658830597341971164761939978),(217,792339660444858289422978187312),(219,108202661326179745518772275),(221,5050914267512092084483130803871770),(222,20771621605576233774097302412889178144),(223,309521583996816497656566399009),(224,9335174030111171895410),(225,1135026966689980494),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,111234457600773039487164461),(237,127008023109774),(238,14905419600110310195234),(239,99515601338502),(240,5111707020011618394229641671090206),(241,7890565455356656166736593024065546),(242,450642212826580781818586660874),(243,194621209362531),(248,1324114368224616454),(249,76473265746556739791331473),(251,5111707009734531442373339111489566),(252,18777373877036475300431007980816949270),(253,623987672086680725627378860062),(254,1612415116274950179),(255,1058456975187476648),(256,990912328974418034),(257,8855148803292720791582),(260,13892722831),(263,563009333223759931),(265,1612345298024603689),(267,1135009366786129952),(268,1058466322915647630),(269,891425031574052344718489354278),(270,8782716688776668839248514517295126),(271,247615513834305568113009352727),(272,247614305093061500953086279690),(277,1751932143837470730),(278,62870636635070971071570060),(279,15772000427),(280,1121525514999603314),(282,9335137998011993661554),(283,35737819283481),(284,132506923425978),(285,1121525515335147634),(286,1080983771161509969),(292,14351832620417824284678),(295,8043600154838469697559),(296,8855477611153751400601),(297,26297162157928485549760538),(299,1121528813870252205),(301,1139547609687761010),(302,74961481309732402333220895),(304,71335294263840300300902575),(307,12618090910408098897951),(308,1121523315238051975),(309,14698537105),(310,30226244867647978648715270),(314,202317723639887),(318,942134),(319,623996739915974212867479306270),(320,8670956121173276205203),(322,39881586432819927529369380045145423904),(323,62266763669740461387677727),(324,51509653890049997393332488773183012898),(327,5301862417),(328,10604478497),(329,55011437846615456238264343),(330,34458297014635613919461382),(331,2028436574538595664740951072702495),(335,13893189777),(337,1414163272303001611),(344,2312442299146564760276648040136722),(345,34456525915544701768908806),(346,517972787932479526),(347,14351814606019314769930),(352,9335043395481851289746),(353,921139219441970303187357696050),(354,1058472916629209118),(355,1085481322535960609),(357,104575478007445985117290511),(358,2312355644552888195229675807752209),(359,4442380051873208270412149067874335),(364,1080969474289303585),(365,9335174026812368273522),(367,10551785325735635435527),(369,136904768463029),(372,856725236208682401443369926682),(376,3772978823959487820298184087035927),(377,950361788171845811),(382,777502511240898437642916806682),(390,1121528263039909912),(391,71032915135853724371771415),(396,2434136759790973803798492227059736),(399,1116998272919207993),(404,188022327492678),(405,127008023109647),(407,517972787999858726),(412,12885426230),(415,18136064266755552825303066),(418,139103993348315),(421,1712160),(422,32989308600346),(423,1121528814205984976),(429,15772434602),(431,932350685579051024),(436,16980541628),(439,66196436765362096076742670),(440,12886081569),(441,1139514620849135674),(442,6490995069909336106780441988153376),(445,767579045237236939775961128998),(455,12987588797364873723936),(456,13355924648407215857675),(457,1612398074918617126),(459,8486322015906839584791),(460,1012721393541430119660534218762),(468,35738154893360),(469,1441187618913452064),(470,64475265903537215234865257122017591328),(471,1441187618644951072),(478,1058470171944542343),(479,129206508986510),(488,132506722107595),(489,1139547611097432272),(491,8670956121173276352647),(494,927825093705998360),(496,39881586242154793436902133908132724768),(500,14832754830),(504,1121528813870309583),(506,562982392370028573),(507,199018853261347),(517,41377089686910275375493276264953020447),(519,1062978719373975691),(528,130306826485875),(529,1135012671697158205),(533,86441553801713007995387935),(535,391856600438267926),(537,8276050094276458866470414835113994),(538,792354167776081625900378226718),(542,129207784562827),(543,37783175023969513712836634),(553,36271648796553706618806312),(563,626472923849592661209804882034),(565,35737886392352),(567,67959316865511071794822338479277752352),(569,8338914727845095194738),(570,12470404365078758055954),(573,120410953375858),(576,120410684416114),(585,23623073824),(588,1540278906014588959),(589,105563720646689),(590,1728663),(591,13577366650333239451665),(592,1666447868322136114),(601,1139547609620996210),(604,187),(607,517963990765592607),(618,86871082803233),(622,1121528813869981841),(627,156547503083042128428006817740758154731546),(628,391843406298734618),(630,1585335794150318160),(631,56831271426894235342286922207321514018),(632,3394561215127013769238),(634,19109680905698101652654307808546906138),(635,10551947470165694996494),(636,139103993348269),(638,9187564043223227007144),(642,193520221159456),(644,17594266599438),(648,194620672491619),(650,986402131404865678),(651,129208120270962),(652,15705358563),(653,15436898419),(654,15705333875),(660,562985690770702365),(662,1058472916428152946),(665,563012083009683516),(668,1080977172481056822),(677,136901681160278),(682,127006882013353),(683,174),(687,1121528812326477993),(688,35738154893343),(689,1080977170870444062),(697,58830449360938),(698,9335174030106943537182),(699,562985691509047338),(700,1115125743146102711470055765401584230054576134),(706,37782289530698984778358806),(721,389298149470488493894053819065873750753298),(724,16174653585),(728,1049400838805782545),(731,990912328974868594),(734,1657386792527724592),(739,8523328116590299766815),(745,170161124192880507379636556270046649131042),(746,18438295717155610491609113),(750,70730646814484620961644594),(752,14362820694),(755,134705409581170),(757,421969577030705656456758333513648002187274),(760,127008761372807),(761,124258908258418),(770,864793393640194081),(771,13724918087124272185396),(772,1135012669817847841),(773,3357573164031870754841),(774,139104933027954),(775,136905640812658),(779,901329760961728956335557140559),(784,594277112176858300195380060191),(786,20771621605576233774097302412956287008),(787,120410952908914),(788,1630431714076123171),(792,14831714336),(794,1711436585663037500),(795,563012081130143773),(796,1711436585126035516),(797,68723839270941),(799,16174686381),(807,7583948832),(808,28723617905),(809,8388870173),(811,6107439133),(812,193522167316512),(813,1441187618913386528),(814,86446092128594904578514970),(815,8855491084563197567006),(816,3189129079498501617188107814150684140422447110),(817,1751918947952836614),(819,1769933346462318598),(820,1085496717511090318),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(824,179610698221409561374890615317449401709117292385878022),(826,3449143),(827,5131994377749018893908951772061841),(828,3514655),(829,3547451),(830,777474102996887604790609461278),(833,23575307942155871548686342),(835,1058466323385000050),(839,3318043),(840,2398346975798534291481),(841,41377089686916921811170006811160076314),(845,28455182449),(846,105563720744993),(847,17594266632214),(848,14499591230488700059682),(850,14794739135668052885538),(851,14942272545964605792262),(852,1139547607540146290),(853,1040455773166362759),(854,416),(859,30225285546889652440727562),(863,277328793864097631546246447120),(875,3547447),(878,3416379),(879,111829918476942290041921591),(881,193521630052369),(884,442401),(885,7084261373319203307553),(891,3547457),(894,68727597850680),(898,1824026575273435208),(900,2765553771718734384636165637805048505731506231),(902,30790016974870),(903,3318099),(904,563012083009577008),(905,1837537374155546696),(907,37481165033591828967620640),(908,10551929453568162258970),(909,145657469609199642671983077534381105168402),(910,3514703),(913,15054128499942016802848),(914,1035908187906162790),(917,6491138615640113003696900110884896),(922,309515236398254127075517857826),(923,3514711),(925,1504264403250921486),(926,1058472919582482546),(929,1085496717980590253),(931,792358098593123057195991621664),(933,1080944184179867760),(938,100067437764751),(942,1053922586415644778),(945,413),(946,9150512907648506642489),(948,279804675381586495686838599712),(949,4746653355892999837050313785360439),(951,68725584298016),(955,3416427),(956,199018785882147),(957,986372986628210710),(959,8892195430875069136929),(961,14362001441),(964,792357794553666578273781809182),(968,27808651491856696322809878),(969,1058470171944599667),(976,43432789884945),(978,11806479223652350337056),(980,8389353504),(982,8121122872),(983,47833453879327),(984,1400975),(985,420),(988,428),(989,114859759342597481028821024),(992,463918595677175822),(994,14026743900),(997,139104597410001),(1002,8707845090874372104222),(1003,226506979270688),(1007,23575640055607891937320966),(1008,616566985867709920896671506464),(1009,1010267275345448851108805279782),(1021,11437499272096421175334),(1023,235851351326749),(1028,1017933924591100018),(1034,579425458704447166655320440862),(1039,3948067152569081397327),(1046,103371201177208933120139334),(1052,129207314391194),(1061,8043645209524696244251),(1069,409860003831472142),(1073,193519415730207),(1075,819735405792378934),(1077,837749804301860922),(1079,864771402066083904),(1081,927840490828922958),(1082,981890280272166944),(1083,1135026965750218784),(1093,475425196925401661345327464598),(1095,10551929453568162258958),(1097,1135006073687965820),(1099,120407060594827),(1101,309515236398254119927551426594),(1104,32989308665882),(1105,13651113095330338922551),(1106,1058466873409716339),(1116,1135043460169924701),(1128,19647221536770239666315286),(1145,986406529787093127),(1158,11806208971389213605905),(1167,8043744286519219970071),(1169,1558357077675171922),(1174,9187527987483609186358),(1179,7505070978810781986962331767668786),(1190,1121528814138736847),(1201,1080977173152145472),(1205,1504264403250921542),(1206,563013732679901244),(1208,1585329197416046624),(1210,120410415964302),(1212,10551947470165694996502),(1214,139103993290962),(1219,28723126303),(1223,8486484160886587252763),(1224,12214255646),(1225,655392),(1227,4612231017211802509372),(1230,6174670880),(1234,120960977551507),(1236,7584055375),(1237,8121024568),(1238,1058466873409683663),(1241,3547423),(1244,86441553801716306798895135),(1247,10551947473466041819150),(1248,13893157006),(1249,98416425255046),(1250,563012083009732650),(1254,14020088512500382261301),(1256,1558314196654440474),(1257,517946946456313882),(1260,1139543212648366288),(1262,563012083009585200),(1264,1585333594590093344),(1265,3514721),(1268,139102986346675),(1271,3383643),(1273,1139544860908757149),(1275,2312442301262406305528384630046738),(1276,1657386792527921231),(1277,193521630437408),(1281,139102919450778),(1282,1139539913039593587),(1283,132506990280849),(1284,1121523315976298665),(1290,4612194960923368349713),(1295,3416445),(1297,1139547610090455154),(1298,481935743771099215),(1300,13577366650333239771215),(1301,1058472919313989746),(1304,8486430102296889712670),(1305,63228026216470),(1306,139104932561077),(1314,8633787858466026315806),(1316,14020088509751536082989),(1318,1058470171138973869),(1319,132505111175335),(1323,3481969),(1324,136905372786864),(1326,3449203),(1328,1044962122311000233),(1329,1017933926738837618),(1334,113812741693455),(1335,9335174021863693795442),(1337,409860003831472150),(1339,1540340481685938263),(1341,9298275992726473170974),(1342,193521630044177),(1344,8486466158039661658246),(1349,13208413748962376736809),(1350,129207784136843),(1351,1058466322848465038),(1352,139104932561010),(1358,1139544862318485724),(1359,9187537021625127215218),(1360,1067421837338091579),(1361,7084369466306188484638),(1363,139102919475402),(1365,8670987639222433071242),(1366,7600878292668978028559),(1367,837768498281513018),(1369,3481963),(1370,139104060407989),(1371,11585073225236054728730),(1372,13355960682153647882282),(1373,276899572657911084732245871725231149004965029429477410),(1374,810742502202261534),(1377,136905372598441),(1378,1058466323049865370),(1380,1657386792527913033),(1383,562985691509030944),(1384,75263971181234360897831026),(1385,3449191),(1387,960749673774033640112840310822),(1388,864790096045736000),(1390,12885426206),(1391,14698561690),(1393,1135026963468754974),(1394,8634112159971199967296),(1398,16175136944),(1399,990912325082046578),(1400,1450155),(1404,132506923630737),(1405,139103993290906),(1406,1058466322915647686),(1408,1139547610761887925),(1415,1139547610090717298),(1419,68725584314442),(1422,139104597278893),(1426,127008760971335),(1427,13356005721448725102666),(1428,1121528813870252208),(1429,11806479192865622130720),(1430,3408064),(1431,159),(1435,16175136989),(1436,35738154827808),(1438,360305564456271894),(1441,1044962121035858055),(1446,139103993348303),(1447,1058466322848104590),(1448,1139531116610969715),(1451,76472675437228434505547921),(1453,1035948325181456591),(1454,1080966170586767418),(1458,8043618185727237677083),(1459,138553096110173),(1461,1139547610761887858),(1463,1139543212648366256),(1466,130306021081230),(1470,56630687948822),(1473,753696),(1474,9150449853955188408377),(1476,12765664862997775466522),(1480,103371644007166290231484498),(1483,16174686377),(1485,8855419042361449373723),(1486,13651153631026661310514),(1488,990912328974811250),(1490,517946396431958042),(1491,1058466322915647623),(1492,11437373169657520111647),(1494,1693419987324641335),(1496,123617277192009961460531234),(1497,8670987648570161225843),(1498,3514715),(1500,11437373169657520209951),(1503,1035945575999725770),(1504,8892141388778314014750),(1510,9187564043226314358990),(1513,1040455772629491847),(1517,132506722107533),(1520,432),(1522,124806650757288),(1525,120410080518298),(1526,30225396254380090508771338),(1527,12322934004626561294410),(1529,16174686353),(1535,1139547610493157490),(1536,183),(1539,1121528813870358736),(1541,12322934004626561294350),(1542,11437499272096421175318),(1548,11806208974138932191257),(1551,9150449851754554531870),(1552,9187537018878160076914),(1555,8043744285425212391538),(1558,96718677800160054364004384),(1560,1139547605325471858),(1561,1139531664151781490),(1562,1819518574713471015),(1563,6490985157319089344654892337651744),(1566,539804123892523433964757057568),(1567,105563720712225),(1568,508942496047562769),(1569,1288108112200589337),(1573,1139539913106604205),(1576,1540287703248683087),(1577,1121530463137374361),(1579,1058470171944280203),(1580,292766964819165209),(1581,517973337956999210),(1585,1288061931101593622),(1588,1878069771338743868),(1590,9335169526511544615120),(1596,15906595026),(1603,6368939089060312379133258705018920),(1605,579425458704555253046377447483),(1606,1040451924875935951),(1608,1080977172749303840),(1609,12987070839973459787793),(1611,1058466873409659027),(1612,111829881506892948957519927),(1613,132506923434160),(1614,6641625099887354978334),(1615,129207784677578),(1616,139104597450972),(1617,435807790716356108556700885127),(1619,72542633438249964938723358),(1620,132506923581659),(1624,120960977551443),(1627,8043645190834743615543),(1628,1121530463808970936),(1629,9335137998015349252265),(1631,132506923524266),(1636,1121528814205984971),(1639,35738154893344),(1641,792729751214448679),(1642,1139547611097522384),(1645,8634112156672665083962),(1647,708177872841491411418101317646),(1652,8486466157489234174016),(1654,9298140900131283918875),(1659,86871888109601),(1660,927847086958428193),(1661,1139531116342124698),(1662,1035933478015516705),(1665,203417369329699),(1672,542275771476216340261331058721),(1680,1053947876525031457),(1681,981890282486972449),(1683,1135044009724444696),(1685,193),(1688,11437526317883373985814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22444a380331239 0x18405140339276 0x6e4019845f006f 0x20f408f88190fe6) (w 0x32c07280df04de 0x1bb460088c9012a 0x1d8c34f8063002e 0x251c448893b10b6)) (q (w 0x2dc022811b001e 0x41c0ea8a62801f 0xce404803508f6 0x178405d818f11b5) (w 0x235c4588b8501de 0x20e00e802f11be 0x138c239814f1741 0x32c077883b0bc2))) (q (q (w 0x122413640a3918e 0x1d945c8806b13c2 0x1c6a05bc49302ee 0x2dc10c88c1032e) (w 0x27422483110626 0x39c45e88651326 0x1d3405d85e10e32 0x61400b80630e6e)) (q (w 0x20c05187b90cf2 0x11434f87630dda 0xbc00e800f1802 0x11cc4be8518816f) (w 0x1c5c46140bb88f6 0x178438c8397117a 0x20c05180b70176 0x1bb400e800f02ee)))) (q (q (q (w 0x1a7c3dc86790ec6 0x20e022802f1802 0x178423986870a31 0x232406580ef107a) (w 0x300434f808311c2 0x3c022801d005e 0x31b426f85b6801f 0x17843348154808b)) (q (w 0x11240884045808a 0x20e2498659099a 0x28e10c845f0fb1 0x2de463833f199d) (w 0xd6449c81391802 0x234a05dc00f11be 0x2d9461680d98f52 0x234a083c7630dda))) (q (q (w 0x792086c86905e2 0x2cac616834d0626 0x1ac0868359012a 0x1d8c37687a50ace) (w 0x2ec08381850d3e 0x18b460087b90cf2 0x11243b7410d801e 0x234c1ff84430223)) (q (w 0x2bc01e80f28237 0x22841a6831510ca 0x46c1ac8b2b185a 0x18c00b810d06ea) (w 0x19e4083869f030a 0x30043b187b90dda 0x2ec007862d0922 0x4dc0f682b281e7))))) (q (q (q (q (w 0x2e1438c8ba91772 0xbc46b88d31162 0x39c1584107803a 0x22f434f88a1069a) (w 0x2cac616831316ca 0x30040838359012a 0x1bb433c86750f4a 0x17843b187b90f66)) (q (w 0x18b400e80bb01e6 0x3640074095801e 0x2d9409c8c368177 0x1a0c2d188ba81cf) (w 0x734057803d002e 0x22841a68185067e 0x42c07380750d3e 0x2ec1ac8b2b063e))) (q (q (w 0x1443dc86790922 0x3c31687630dda 0x41a028cc01012a 0x22ea04ac8df0f4a) (w 0x25407387190f52 0x19e433a80510bc2 0x1d8c3dc87b30dda 0xeb2028c00f1802)) (q (w 0x198c0a084cd06ce 0x10c05680ed0992 0x12b40378b7d07da 0x4843b187b70dda) (w 0x1494291863480df 0x743138050812b 0x34c44fb40ad8242 0x1c3433a83650166)))) (q (q (q (w 0x178407787b3199e 0x235400e800f015a 0xbc46b88df10d2 0x2b66008b851162) (w 0x18ec5d084e11049 0xbc23985190806 0x2e14028800f003a 0x13a42f040b39802)) (q (w 0x22c405680b30177 0xb3c01140ad9802 0x1782059c359199e 0x300405680b304ba) (w 0x39e00e8051001e 0x119438983e30651 0x13340bf84c70732 0x219424989930ef6))) (q (q (w 0x48409a80e7185a 0x1cdc33c874d0dda 0x1d8c3db80950f72 0x2b41ac80b30bc2) (w 0x7400780511802 0xc4405782b080a3 0xcfc450834d0d3e 0x1edc04a8051016e)) (q (w 0x2b3c3b18ccf041a 0x3c60080ad06b2 0x18c5a7400f803a 0x223c056c12100a3) (w 0x278c04140af8e32 0x41414340838dea 0xbc00788cb11d2 0x1ee45da82ca8167)))))) (q (q (q (q (q (w 0x1e4205bc8e510b6 0x23e2688585011e 0x18b4059871711e1 0x23d4475801d10ee) (w 0x2ce017800f11da 0x23da073c0ef0671 0x4d457d80cf819e 0x232c475886d0242)) (q (w 0x23da076c7630e9a 0x22cc02281ab0e46 0x6142ab806b072a 0x1d3433c80ed0d3e) (w 0x23ac43687630f72 0x3c027802f1196 0x3c47280b3003a 0x3c05888f0808b))) (q (q (w 0x94c4594045808a 0x26b42f08c0108ca 0x4841e081731742 0x13c2048b4f151e) (w 0x3c00e8045009f 0x31442f040458166 0x138c67d820108ca 0x48c09a8827019e)) (q (w 0x232c475886d0242 0x1cdc3b1874d11da 0xe5423940cf8f72 0x178438c80f881db) (w 0x2cc067855701da 0x1ee433c8519003a 0x33e017800f008a 0x4b2019c03308e5)))) (q (q (q (w 0x239401985e101ce 0x146400e80b3019e 0x3e0078045005e 0x1ebc374401d834e) (w 0xbc0028ce90f06 0x2702019c00f003a 0x11624d855700fe 0x1ebc1e0800f02ee)) (q (w 0x300445980050f06 0x3e00e800f0066 0x24743f98ced0f41 0x2ce41a88086803b) (w 0xd3a019cb6f04de 0x21e007834b0b36 0xa72059cbf31651 0x95c5948a4f04c6))) (q (q (w 0x21c28e818b0696 0x3c0598087801e 0x592043c08708c6 0x1f2a067c23b0a2e) (w 0x39e3068cd50b4a 0x1bbc5b3842318d1 0xbfc17281b302ea 0x3b630782e30c56)) (q (w 0x7140768ac309f9 0x9bc5ed8c0704ae 0x39c1a785891652 0xc9431540ed8ab2) (w 0x179c44540f38c1e 0x85465c802d179a 0x13f4196855f0aaa 0x7407684a501e6))))) (q (q (q (q (w 0x15640bb82571652 0x2362016c00f01ce 0x1f6c46988cf024e 0x296437b826f00fa) (w 0x112400e88630eb2 0x21c06780e7005a 0x2cc007401d801e 0x7600e8463003a)) (q (w 0x245c442894109e9 0xf72016c23d1736 0x324411e802d0c16 0x3c2528c01003e) (w 0x3bc13e402d803a 0xb601685e1017e 0x1f613a87630f15 0xeba016c02d1325))) (q (q (w 0xd644e9408784ee 0x2e6c4af88db1186 0x234c3b788e08167 0x39e5ae88ce819f) (w 0x201a076c1bb0d25 0x57c25283510d22 0x3b422780bb0056 0x14e411e80e70272)) (q (w 0x257a05dcc011326 0x15a076c44f0f52 0x3b448b891d0386 0x21a076c23d01ce) (w 0x7641d64087860a 0x1a9c331877103ba 0xb7a079c1330f76 0xc3c278406d80da)))) (q (q (q (w 0x21c03680f305d2 0x27bc52b8a1f0302 0x1d4c3a786f71366 0x134428287590e9a) (w 0x238446788db1162 0x3ce29388d510d2 0x349a07cc7a91191 0x4163b78a7301be)) (q (w 0x4142f080ef03f1 0x24743b78891128e 0x3cc07c876f12be 0x3b605d80ed0c32) (w 0x24d4497887903f1 0x6f449940f391a6 0x3c30c80f3061e 0x24d445d892f10f2))) (q (q (w 0x3b4487893b11a6 0x3c00e802d0176 0x8ac3c0401d9802 0x6042b68617048a) (w 0x2cb433c85730eee 0x336c46c87b907de 0x8406340bb919e 0x2b4c3bb805d0426)) (q (w 0x24543d98b2d0a1e 0x1864489891110e2 0x143c01f40ed801e 0x3e62318c9a81e7) (w 0x334a082c21711a5 0xa5c17e82f504de 0x22442ab82a909ce 0x1ea4464891d128e))))))) (q (q (q (q (q (q (w 0x19d442d813900c6 0x41e5f0867b0f66 0x24bc45d816f1275 0x159c0408105020e) (w 0x102c31041058a36 0x414327800f1186 0xd5401e8014820f 0x2adc5d280e506a6)) (q (w 0x245c43888b7010e 0x4e400b81071222 0x1d8c3768a7310b6 0x41e0828be10cf6) (w 0x5a2086c1130bc1 0x740828c91020e 0xa3407c41059802 0x233c14787db01f3))) (q (q (w 0xa3c3d487f2820f 0x44c14787e48227 0x2daa089c0dd01f2 0x2e0c46484cd0b32) (w 0x21208dc9b90f52 0x19e408d8085923e 0x44e08985e10f72 0x201a08dc7a91239)) (q (w 0x182c077811f8a96 0x44c48788b714e6 0x740bb839b020e 0x44e082800f1802) (w 0x257c4a388910239 0x216c3d480171192 0x3408dc11b14e6 0x3bc03841278056)))) (q (q (q (w 0x324409385e114e6 0x3c082811302d2 0x36405d41059802 0x87a05dc5af11a6) (w 0xd4c3d382c30a3e 0x18a41548ab70356 0x1ea4076801f0302 0x19e430c813914e6)) (q (w 0x19ec3d98a5d0f72 0x3c596877717c2 0x202a076c0bb0b5e 0x11d425280e50136) (w 0x17aa04dc8bb0922 0x1cb404d85e108e2 0x4a42f181ab0916 0xaa428783910096))) (q (q (w 0x243c45d8933052e 0x3b44988879125e 0x1ecc52e86750176 0x26e0078b2d0eee) (w 0xd54338807d0239 0x19ec00f8629156e 0x29cc00b813917c2 0x3cc55b407d90b6)) (q (w 0x21c445b8915010e 0x1f44898911122e 0x1bb430c81390f52 0x5a45f0867b0ec6) (w 0x2cb43bb809b1922 0x414600801d001e 0x26e06e821680fb 0x26c2f083c90931))))) (q (q (q (q (w 0x233c45887b90e6e 0x224410f409b91ae 0x1ea4464891d128e 0x1464015846714e6) (w 0x29bc0bd409b8136 0x17843d487b90cf2 0x26e28c809b0177 0x24ec04484a51015)) (q (w 0x2142f040ed81ba 0x234c48788bb01da 0x119c08d40858136 0x21464885190056) (w 0x24ea04dc5190176 0x6f4266891f08ce 0x24d4499899d03f2 0x24bc11e890f1176))) (q (q (w 0x214648809b10f2 0x1864082851900fa 0x1f6600801d001e 0x132204dc26f14b1) (w 0x16ac43940bb993e 0x225a076ca350c8e 0x26c56740f3829a 0x4165f98a588137)) (q (w 0x3c467828f0fb6 0x62c1318a588227 0x15641cd80330a3a 0xa3c26e87f28067) (w 0xcc1cd809b123a 0xce089800f02ee 0x143c02e804b1575 0x137c22483d28097)))) (q (q (q (w 0x26e3b1874d10c6 0x44e0bb817111ad 0x26e007809b00f9 0x2fb435b823f1671) (w 0x15b419783f303d6 0x16242a182c918b6 0x281c2d485cf155e 0x118c46a828d0abe)) (q (w 0x1f6c46c8cdb0aae 0x233c458828f1952 0x1afa08dc51b11ae 0x22c10681278602) (w 0x1fac5678b2b0a1e 0x1fcc3f487e70fa6 0x2562099c7630dda 0x2aea09bc93f02de))) (q (q (w 0x316c287805d044e 0x29745698951128e 0x49a09dc3f70f66 0x15dc04a820d047e) (w 0x4ec1ac8acf1656 0x281c2c4813707ee 0x7c1548133051a 0x1bb42d786191952)) (q (w 0x155c28d87630f6e 0x201a093c11b051e 0x4ce48e819f094a 0x46e08d8127116e) (w 0x5dc0b58171117d 0x18c0f480cc824f 0x223c02d8acf0aee 0x49c45b891d0552)))))) (q (q (q (q (q (w 0x26c08d85e10226 0x2cb433c86750eee 0x3c01987b90f66 0x3244019cc0100fa) (w 0x75c1348be48137 0x178c232897c819b 0x2502089c50d0a3a 0x46e3b182970fae)) (q (w 0x54441b80f30e95 0x44c06586ab0c9e 0x155c3d98a5d0552 0x21cc1c080ec81e7) (w 0x184c4f940ed9412 0x20ac271855701da 0x32c154811301e6 0x26c3d98a5d003e))) (q (q (w 0x3c03e80331802 0x3bc06985e081db 0x300407685e1003e 0x1fec183800a81db) (w 0x3ce3d986750392 0x25044a9804b07c1 0x18641a2864f1296 0x1ecc52e8ad30c5a)) (q (w 0x3c28d8b2d0eee 0x119463c86408097 0x49e2ef85e30bea 0x138c1a289150a1e) (w 0x3cc02589131056 0x7c04d80cb0552 0x1f43d98a5d0066 0x3c076851b1802)))) (q (q (q (w 0x30040bb80ed021a 0x4c400a404b8066 0xa8c1828301047e 0xd64595857713a6) (w 0x22144a0895f0236 0x2f8433d87630dda 0xaa43dc867900da 0x22044e2889081db)) (q (w 0x3b2079c1cb039e 0x9f404d80ed8c9e 0x233a04dc0330096 0x12c13e809b0266) (w 0x314038409b801e 0xcc600809b0bc2 0x7c0768c908137 0x436237809081db))) (q (q (w 0x15c56780870125 0x247448b816f0127 0x244c48888cf10e2 0x1e2c376801f01da) (w 0x33245d040ed8ec6 0x11ec2ac8b3718f2 0x37c0908b3c8237 0x39c252880115be)) (q (w 0xc32099c02308f6 0x47209dc95f0112 0x4ec1b780f304ea 0x1ee43c5867900da) (w 0x145c259847b0ec6 0x245c0de8914823b 0x4744888871123a 0x12cc28b811b0266))))) (q (q (q (q (w 0x1f430c802308e6 0x476007809b1802 0x22dc1498aad0a11 0x5dc1cd84dd0332) (w 0x1784007807d1802 0x6640384133823a 0x1f408e85e10266 0x120416040719802)) (q (w 0x47626f8b0f1446 0x12b408e80fd1191 0x146401185e1117a 0x17841e48b7d02aa) (w 0x47645f88b70046 0x46610381c90231 0x45e2528117049d 0x3034098811905f5))) (q (q (w 0xec00c81198552 0x3bc06f811e8267 0x14245368992823f 0x13dc400413b8b8e) (w 0x76c2528063049e 0x50607780df0bc2 0x53e3dc85090cf2 0x17ca0a9c9e314f9)) (q (w 0xa420aac49d1386 0x122c23a415989c6 0x1dea0aec5e30bbe 0x11d20b0c12101de) (w 0x22c24585eb01f6 0xaa428781290bc6 0x1ddc3d98a5d0cea 0x21e409881350d5a)))) (q (q (q (w 0x162c5648139125e 0x2e0a07dc7630f16 0x19ac08b8a8b1172 0x177c15b852505ae) (w 0x2e9428782410452 0x297456989d30552 0x45e34f80df0f66 0x1ca41b687ff02b9)) (q (w 0xadc00182d70dca 0x9040e582290bbe 0x274c1548ba50a1e 0x19e438c87b314ba) (w 0x1a7c07580e50f72 0xf412080308253 0x274c5d280e50396 0x1ea44a84017802e))) (q (q (w 0x73c14a40319262 0x21a417888ce807b 0x3bc2f0847311a6 0x1cea0aec5191162) (w 0x10e03581850086 0x1fc240851b1555 0x10245628b4f00f6 0x18c464b406b806a)) (q (w 0x2a3c57e807b0892 0x238464988da80f7 0x33a03fc8d30fb6 0x2b8c4ce40cf81ce) (w 0x193c42c40e78ac6 0x1ea407e4167909a 0x288c1798b0e81fb 0x291453d88a282d3)))))))) (q (q (q (q (q (q (q (w 0x155a0b8c84710aa 0x1d0c2ab4175949a 0x5fe54f855682fb 0x155a0c0c2610aad) (w 0x8742ab418998ae 0x65e50485568327 0x155a0cfca610aad 0x328c2ab41a591e6)) (q (w 0x6c664e8556835b 0x155a0d9c3d70aad 0x1a42ab41b597a6 0x426084855680d3) (w 0x155a0dcc40f0aad 0x32ec2ab41bb8efe 0x43e0878556837b 0x155a083c1070aad))) (q (q (w 0x143c140f981f2 0x20fc0df885e8387 0x2f9400441bf90a6 0x14441548b9c8013) (w 0x79a0e2c527017a 0x7740458a4914f6 0x1d7c0e2858b139a 0x15443db8a5d0e0a)) (q (w 0x1d8c3d98ab30a9e 0x21344d4869b004e 0x2164429883f0a4e 0x145a013c85d10be) (w 0x21620e2c50d1932 0x21541758c1f031e 0x73e695800f10ba 0x2f0450341918322)))) (q (q (q (w 0x212467b849b046a 0x1d8c37687470b32 0x212442e81cf0322 0x333a0c8cd2b001e) (w 0x211c42f8359037e 0x2caa0dfcd2b1092 0x211c60f885d0106 0x20e695800f1092)) (q (w 0x11840358ba71a21 0xd40418cf70936 0x1ae695800f1092 0x21244288c1f013d) (w 0x211c42f806b058e 0x1ae695800f10b2 0x11242808aa10b95 0x150c3d6848b0e12))) (q (q (w 0x70c1378bad18a2 0x333c1d487ab0e6e 0x1ac42687630f72 0x217c1ac81bf10b2) (w 0x21544248c1f0322 0x3c175884710ba 0x1f12035cb2f1a56 0x150c54e89d9099a)) (q (w 0x20e3d689ab0bea 0x61204fc4a51005 0x1444254185802e 0x34ac38c888f0242) (w 0x3403983e880a3 0x1444738b4d0a36 0x34ac5f089b31092 0x34ac47880b100d6))))) (q (q (q (q (w 0x4045be8cf880e7 0x1cc0e1849b01de 0x1ce695884911da 0x4840318b4f017d) (w 0x2fe38c888f01de 0xe45f089b3108e 0x2fc01c419185d6 0x146c5a640bf85d6)) (q (w 0x1d34053800c837f 0x1ac0df80a78ec6 0x73e327884c837f 0x1cc0b38d2b0095) (w 0x12cc01541d5837e 0x3140b3402b801a 0x6fc0ea802b0072 0x57a015c06b05d6))) (q (q (w 0x1a4a0dfc4cd06a2 0x4542de41d59736 0x161c2be82250b12 0x158c5f78c0b07da) (w 0x146c0d38101109a 0x181424d81c300e6 0x1d8c3c58b2d0dba 0x33f416c87b90e3a)) (q (w 0x32039cd2b0056 0xac34e807309ca 0x36597806b1a56 0xae69580511091) (w 0x146292851f0bbd 0x25a039cb2f108d 0x16c38c80190392 0x4043ed4097911e)))) (q (q (q (w 0x45669588cb0346 0x45418384a51001 0x232c423809b0322 0x2cbc46d806b1a56) (w 0x27e06f809e822b 0xbac5dc8c0d0072 0x49447441918552 0x1424539869f00c6)) (q (w 0xbac0158039013e 0x21240358be11366 0x6ac219402b9a56 0x25c4021876f09ae) (w 0xac04fc8e512c6 0x23b447888f71092 0x342b38d2b10da 0x2f844d987630e9a))) (q (q (w 0x297402887b90e3a 0xae08a82a90f66 0x3ac33582490309 0x11ac468824706a6) (w 0x1445f089b30ac2 0x49615487b314ba 0xc1c40c84a5017d 0x257c04d8087024a)) (q (w 0xac0b7885f1122 0x1bb44d98a5d00a2 0x34ac3b18be10f66 0xaa4006806b0ace) (w 0x327c070402b822a 0xaa08ac409077a 0x16242c0402b965e 0x2c5c107822507da)))))) (q (q (q (q (q (w 0x4e44248ae30aee 0x70c691846d087e 0x32c20c2c2a90c12 0x3bc1f68053193e) (w 0x1c74478884912d6 0x8941ad40538f72 0x33e41e480530aee 0x70c00281851766)) (q (w 0x33f430282a90c12 0xac28d800d1a56 0x5c34f402b965e 0x5bc42f8cdf19da) (w 0x1ecc4d98a5d00a2 0x2e0a00bc2a917c2 0x102447081b3028e 0x2be0578038828f))) (q (q (w 0x194433c82eb028e 0x36446d800d11c2 0x211c648800d11c2 0x21240278874828f) (w 0x26cc38e809f1a56 0x1d8c5f087b90e9a 0x23b447888f71092 0x159c695886d11d6)) (q (w 0x52a027c02b001a 0x2bc01a82810366 0xbac42f80cb107a 0x142204fcbe11366) (w 0x1ea056c33f015a 0x2b442a84350726 0xc0464382ed05de 0x2b3c5958095041a)))) (q (q (q (w 0x454286809f06b2 0x1d8c3db86ed0ace 0x1ecc5698be10cf6 0x4ac1df87f280f7) (w 0x257c66f8ced00c6 0x3442f8891128e 0x14ba04fcbe11366 0x1a0c2d9801b8036)) (q (w 0x2e6c4c78c410ba6 0x2b4c284833f0076 0xd6404a8acf0f66 0x1bb459583010f6e) (w 0x7dc42c40ad8ec6 0xbb417782a7015a 0x8341808c87039a 0xd645678b2b012a))) (q (q (w 0x34ac214807b013e 0xac00686190ace 0x1edc3768147009e 0x1ac5f0867b0ec6) (w 0x257c327891c80f7 0x16cc00d8912813f 0x28542e981f90d06 0x25456787b315a6)) (q (w 0x4d428483010f6e 0x1d8c3768b2b067e 0xf43f1401b86b2 0x252c48b806d0092) (w 0x26cc19f81350036 0xbb40e687b315a6 0xc0464382a705de 0x2b3c1068be10cf6))))) (q (q (q (q (w 0x1edc04a86ed1656 0x213200dc3590ec6 0x2b642c804993f6 0x1d342b3809f0036) (w 0x1f4073401b8ec6 0x186403d801a813f 0x13c015806b001a 0x23a200dcb2f028e)) (q (w 0x13e47b89630ede 0x2cbc00d8d2b0341 0x2be27684ee80f7 0x1c743b1874d12c6) (w 0x33e430487b90e6e 0x2ba073c4ad0386 0x39c0e181a70ac6 0x1c743b1874d095a))) (q (q (w 0x33f430487b90e6e 0x1ecc5698cf903fa 0x3bc5be40af8386 0x51e0e1884901cf) (w 0x69c16c8ae31351 0x33f467c80af028e 0x6c015800d1a56 0x8e4006cb2f00f6)) (q (w 0xffc0c085cc8037 0x211a015c59b08ba 0xce69588cb0066 0x1ee472816b1091) (w 0x5bc48e816b10bd 0x146c65440af80f6 0x1ebc424416f801a 0x134405b41818386)))) (q (q (q (w 0x2124474884b11ee 0xcc00b80b79a56 0x146c0b780810ace 0x18120d0c01b001a) (w 0x5bc04081a1030a 0x2cbc28d800d1a56 0xa3c07c87dc8103 0x3400d8d2b11ca)) (q (w 0x20ac090883881f3 0x213408f80cb0d3e 0x254208fc06b0036 0x6da073c85f01ce) (w 0x5ac64388551462 0x2cac04a83050602 0x14340738359159e 0x159c25280391952))) (q (q (w 0x19ec3b187b70dda 0x47c3d98ad317c2 0x70407c801b020e 0x1ac0068b2f05d6) (w 0x8dc40c416b8102 0x175460c416f959e 0x1bb442f8819060e 0xbb456b41a18ec6)) (q (w 0x4d40988249007a 0xc0419f806d190e 0x1fe440687f7060a 0x2241ac8b2b101e) (w 0x159c0b5816f0342 0x1d8c37685af0c32 0x2b4c5f0867b1366 0x6c083811f0f66))))))) (q (q (q (q (q (q (w 0x3459781c101f2 0x1c6201ec08100d6 0x15d401c807d1096 0xbac69580dd025e) (w 0x217c3d4885080db 0xf403680f900fa 0x6c6958be11366 0x1ac0068081165e)) (q (w 0x4fc001868c807b 0x228415180e901e2 0xe5f0867b0e1a 0x2cbc118817d1579) (w 0x14ac2a18af880db 0x69c0dd806d0a1a 0x1ecc5698147165e 0x33f424d8cf90792))) (q (q (w 0x204597803d0386 0x6c035800d1a56 0x164597816c801b 0x6e69582eb001a) (w 0xd4c10281c90511 0x333c23587fb06aa 0x29740288be10dae 0xa8a01ec2a90f66)) (q (w 0x1abc33386a106aa 0x15442fd837b03e2 0x1b7436b80f101d2 0x2f8438689ab0f5a) (w 0x1ae1548d2b165a 0x2a8c00d81c30a4e 0x211c42c82eb10ba 0x164429883f1092)))) (q (q (q (w 0x6e5978d2b001a 0x2a8c04186fd10bd 0x3402c82eb10ba 0x6e597801b1a56) (w 0xb12036c14517d5 0x346958059165e 0x2d34472401b8036 0x44a02ccd2b0c9e)) (q (w 0x34ac46582a901b6 0x129430588028103 0x12fc01c408391d2 0x16404088e90106) (w 0x6c465884911e2 0x12a02cc2eb1a56 0x2fa025cd2b169a 0x34ac4c3802d0cf2))) (q (q (w 0x2d340e74081801a 0x12e02c804b10b2 0x56c0038c4b0199 0x137c20181b9156a) (w 0x281400d800d0b3e 0xcac0a740078096 0x341758d2b005a 0x13944f9402d8036)) (q (w 0x1c01680808107 0xc1c01e402d80b2 0x20629384a50fee 0x184c1bf859f0c85) (w 0x17e53b805e817f 0xe043ea89230b05 0x17c5f285a1045e 0x1cdc5da867d017e))))) (q (q (q (q (w 0x11b43ce879b0cf6 0xaa40408039038a 0x1c016884710a2 0x6c00680590096) (w 0x184c3e5400785d6 0x16640de89d909fa 0x6c0038559025e 0x2af2003cb2f001a)) (q (w 0x1a7405f8ad9034e 0x34ac597819709f2 0xb6003800d0036 0x7ca025c0051409) (w 0x17c5f285a1045e 0x348c0e2879b0e6e 0x1a7405f80a90096 0x34ac59786050936))) (q (q (w 0x1c0e1800d0036 0x12e3098082800f 0x211a003c0070059 0x17c40e9402d818a) (w 0x2ec64f89a5151a 0x34201835b0f26 0x48423284ca80b3 0x29741548ba50bc6)) (q (w 0x26c423405f8f66 0xb2040cd2b1196 0x2ba016cd2b0c0a 0x14400385671a56) (w 0x1ecc52e802d0552 0x8942bd805e805b 0x1814040405f8a1a 0x1ec40b940839a56)))) (q (q (q (w 0x100c2c180b901c2 0x1b441240af801a 0x238446780810c6e 0x14003805f11b6) (w 0x2cbc34e802c80bf 0x17c01c88a509c2 0xbac6958583015e 0x202016c40300b2)) (q (w 0x29742f182a9165e 0x1464684650f66 0xb4210841d18f2 0xb602c850d001a) (w 0xb465f8af114b1 0x1812016c00d0036 0x5c0274059965e 0x1c06785671a56))) (q (q (w 0x2cbc041404f965e 0x6140e28d2280bf 0x19c353406d8386 0x211c0a084f1030e) (w 0x196c1b28b2f03ba 0xc0418286f71366 0x116405282790eb2 0x234c3ed84d100fe)) (q (w 0x235446588db11c2 0x341758d2b10d2 0x5c43b40678036 0x19c00385671a56) (w 0x2cbc003802d0202 0x19e695810106e2 0x34ac3d98a5d00d9 0x17c5978007001a)))))) (q (q (q (q (q (w 0x13e0168067009e 0x6c02783f11299 0x2cbc041805f801a 0x30f4088810880cf) (w 0x34ac00b88f711d2 0x1c00d800d0ace 0x17c02785af005a 0x13443f0400780ce)) (q (w 0x1e5978006802f 0xb659781050935 0x340278d2b000e 0x10c0d540078036) (w 0x1ee438e8be11366 0x13e69580588087 0x1614047845906bd 0x16647b88f111d2))) (q (q (w 0x554050817515a1 0x4540bf81b5087a 0x1c00d805f8a2e 0x1c44654067801a) (w 0x10bc01c406d9a56 0x258c2c288e900d2 0x3082034c8f711ca 0x6c0bf85170806)) (q (w 0x1a400e800d000e 0xbac00d82db1a56 0x2f4033806d061e 0x2cbc00680070ace) (w 0x14b407f81de803b 0x1cf405d81ff1456 0x62402984030782 0x17c67c817f0a2e)))) (q (q (q (w 0x70c695800d000e 0x26a2029c01b003a 0x23c40298d2309a2 0x17c67c82db0c12) (w 0x34ac175801b003a 0x2f40d38007001a 0x7400680070ace 0x8ec0b2401d965e)) (q (w 0x6c0038517003a 0x3c0b64007801a 0x2a9a006c2eb1a56 0xa7c3ed401b87fa) (w 0x2384593849f07da 0x236c435847d0036 0x34ac66d88d91196 0x1ab43bb87630f16))) (q (q (w 0x760d28035000e 0x1c232847d0ed5 0x71c049875c80a7 0x21bc0a587250e96) (w 0x19e3b1878b0dda 0x209c1f681490995 0x23bc57283f5164e 0x203a034c8f715ba)) (q (w 0x224567820f021a 0x4dc04381a10b16 0x1443b1878b0dda 0x3cc3d98a5d0552) (w 0x19c06484a500d2 0xaa402880530036 0x297469581a5003a 0x1c35687770f66))))) (q (q (q (q (w 0x1ada00dc035001a 0x8942c681930602 0x14541f685730ada 0x1c6403181210076) (w 0x211c04380ef111e 0x336c46c88cb11b6 0x1d8c3768d2b11aa 0x1ab43bb8be11366)) (q (w 0xbac00d8039000e 0xee00d8b50803b 0x14e57284a100d1 0x4641f682271571) (w 0x4d400c8a810af2 0x223c38c805b00c6 0x2f8436b89b301de 0xbac01c86ad0eee))) (q (q (w 0x1ecc52e82a900a2 0x22c564889a80d3 0x217c32f80570bfe 0x1fe42a8a45102a) (w 0x14c09b808700d2 0x1bb403380c901e6 0x1ab43bb87630f16 0x29741548051006a)) (q (w 0x81c33540538f66 0x16c5dc82490bfe 0x2b94645808b0e32 0x21b447b8add11de) (w 0x2f8436b89b305d6 0xaa402886ad0eee 0xb0a033c7b314ba 0x1e7c2bc850f0116)))) (q (q (q (w 0x92409a81190602 0x3bc44787191772 0x1ddc5f086d71366 0x297415480510d5a) (w 0x21c03f808f8f66 0x1d8c3c586ed01e6 0xaa402886ad0eee 0x1fe09b87b314ba)) (q (w 0xf842bb872b011d 0x22144a5895f10b2 0x1bb4033813700fe 0xaa45f086d70ec6) (w 0x19c009805280cf 0x6c01c801d0076 0x186400382eb1a56 0x234094401b801a))) (q (q (w 0x34ac47688ef15ca 0x26c00ec62d000e 0xee0418d2b02ce 0x162c021809112e1) (w 0x23c4472884911de 0x1d3443688ed11ee 0x3b2021c7630f16 0xec021816705d6)) (q (w 0x1ecc52e82a900a2 0x6c69580070106 0x200418380008037 0x232c46a8869094a) (w 0x646987b91a56 0xbac00082670071 0x211c46987b90e6e 0x139a000c01b001a))))))))) (q (q (q (q (q (q (q (q (w 0x220409289330272 0x1ecc52e82a900a2 0x4e42528cb68077 0x143c01f80c7199e) (w 0x297415480510c32 0x1bb4043862d0f66 0x3ac3ef403f8ec6 0x26fc5d2812b01ca)) (q (w 0xfc498898f12f2 0x1445f089b31a56 0xec3d98a5d0552 0x1c3b186ed010e) (w 0x21e425a8ba4807f 0xfc0e58d030ef2 0x1d8c37680870076 0x1ab43bb87b314ba))) (q (q (w 0xe7c4e9403b800e 0x254c1f08b9b00ba 0x1ab43bb88851296 0x1ecc52e82a900a2) (w 0x10a401d403f800e 0x1864316801d007e 0x72404789328077 0x223c02d842b0032)) (q (w 0xfc043803b0072 0x1d8c37682eb003a 0x1c5f086d71366 0x1fda00cc62d0c32) (w 0xe42528769060e 0x2164428883f033a 0xbac69580191092 0xaa4028801b001a)))) (q (q (q (w 0x1c3d98a5d0002 0x23bc08b89368033 0x34ac43688ed1096 0x1c3d98a5d05d6) (w 0x3ec676403b8552 0x1c07982eb022e 0x4c03f40318062 0x21c018803900d2)) (q (w 0xec09b80b301e6 0x1d8c37682eb1a56 0x6c0068619000e 0x2162009c0190002) (w 0x64009884903f6 0x600d8d2b0002 0x34ac0b3807d0039 0x27c05b40138106))) (q (q (w 0x6c00080830026 0x4d407140019a56 0x72410385eb0632 0x1b5c077805b1772) (w 0xaa402881c317c2 0xa009c7b314ba 0x20fc1ac818d074a 0x17fc009884910b2)) (q (w 0x1ab43bb85f70116 0x11c402885df1932 0x1ecc52e850f0bc6 0x49a00cc1c30552) (w 0x348c00c860902b2 0xaa40b1810b1932 0x13c34e8c3f0a1e 0x40e18d2119fa))))) (q (q (q (q (w 0x1c3d98a5d1a56 0xd6421a4001965e 0xc240c7401990be 0x82c0f680148037) (w 0x17fc15a852b08e2 0x33a404583910bc6 0x23944778ae51916 0xbac43688ed11ee)) (q (w 0x144356877715a6 0x563d98a5d0552 0x760078b2f02e1 0xc60ed8209071d) (w 0x3bc44781330e31 0xe456e803b80b6 0x1d3429382eb0062 0x2f8436b89b30ec6))) (q (q (w 0x14e4fd88e4807f 0x23c43b1874d007e 0xfe69588cb0002 0x3bc5198b5111d1) (w 0x2cbc0e180051092 0x27e42b4896a80cf 0x13942a183c1024e 0x28cc29d854111d2)) (q (w 0x1a7402d80ef03d2 0x1e2c154851d1092 0x1c745f086d70ec6 0x23bc3d98a5d0f72) (w 0x239459781c311e2 0x34ac465803f00ce 0x200201fc001000e 0x20412881db1886)))) (q (q (q (w 0x26cc000851d108e 0x2cbc033c00717c2 0x28cc5a888d280d3 0xe4423808101de) (w 0x1a60348b2f05d6 0x34ac0178b2f183d 0x1fe293803d05d6 0x204c10486e30f99)) (q (w 0x2c040c25103b6 0xf418387630e9a 0x1fc003851d0a4e 0x2e000803f00d2) (w 0x10a45a880d510a1 0x1ecc52e82a900a2 0x216402482eb0072 0xbac00580390076))) (q (q (w 0x1b5c4d987630e9a 0x4034852717c2 0x1ac42c400b965e 0xbc0688c1f107e) (w 0x429382eb1a56 0xaa402881c3007e 0x1ecc52e800b009e 0x20b41e089c0805f)) (q (w 0xbac26a820916a2 0x1cdc0e18005007e 0x1baa024c00b0f72 0x6c45ab81ad029a) (w 0x12c33b81a7157a 0x13540ca8d2302b2 0x25aa025cc3f0d3a 0x2e24246813d0442)))))) (q (q (q (q (q (w 0x18a41f78a2501d2 0x12c23686df1466 0xbc67c819705b2 0x428e8d2b004a) (w 0x2ed438e81c3007e 0x14435687770f72 0x2974005804f0552 0x2cbc02480070f66)) (q (w 0xbe077813a8017 0x20c033803f8072 0x126000884705d6 0x1d8c3a6803100a5) (w 0x212401d803911e2 0x429382eb1a56 0x1245f086d71366 0x14e69580708097))) (q (q (w 0x1d8c3a680ad0002 0x15c4ba8ae280cf 0x217c00c88590412 0x19c04080390076) (w 0x1bb428e82eb1a56 0x1b5c4d987630e9a 0xc1c005800717c2 0x1240258527007a)) (q (w 0x60200ccb2f0002 0x212402d81e9164a 0x1b5c0e1851d1a56 0x1e201dc00717c2) (w 0x1c01282d9132e 0x64304804f06b2 0x782024c00b1a56 0xe945dc8003095a)))) (q (q (q (w 0x70c4b685ff031a 0x29740288be10dae 0xd6434e81630f66 0xaa430485770396) (w 0xec024861905b2 0x40038d2b004a 0x2cbc00c804f0016 0x2e59782d88003)) (q (w 0x66695800f00e5 0x288c0b482dd1469 0x12600082eb0077 0x2a4450183730305) (w 0x316440084a518a6 0x183469588cb05d6 0x484252865c8097 0xbac62c804b1002))) (q (q (w 0x2f844d98d2b1196 0x12c1a883688097 0x12428c860d00da 0x1cc00080070032) (w 0x1cd422a89928097 0x6430c86251706 0x34ac46588d510d2 0x43b186ed010e)) (q (w 0x12c4708d2b1196 0x13c00388d911b6 0x215400d885c8033 0x34ac0078b2f1092) (w 0x6c00781568037 0x3c56e401b9a56 0x2cbc006404b9a56 0x190420b829e801b))))) (q (q (q (q (w 0x1eb42fa805b89ca 0x2af4054822c80cf 0x19046198061083a 0x26a42668195163a) (w 0x1eb42fa806719f2 0x126c61f80d1183e 0x459782eb0d3a 0x186695800f001a)) (q (w 0x55a033c41716e9 0x186695800f00c2 0x209c09180310cb9 0x26cc1c780b100b6) (w 0xbac3b18be10e9a 0x400c8d2b0c1a 0x18400380490a32 0xe425981408063))) (q (q (w 0x4175810311a2 0x1c02485190032 0x42034cbe11366 0x15741c0837f14fa) (w 0x1a417f8bff0d52 0x146400087630e9a 0x1bd2008c0070092 0x42035c3af02a6)) (q (w 0x46000860d00b6 0xc1c3fa84a5007d 0x6417580cb00d2 0x4400380490a32) (w 0x1c024851900a6 0x329a008c03100c2 0x2142018c203037e 0x16c40d865704d6)))) (q (q (q (w 0xc40e78b2f0c1a 0x34ac0088b2f1092 0x43a008c0610002 0x12cc0ed8b9b0182) (w 0x2daa018cb2f10b2 0x544271810f00ce 0x14c01881d480cf 0x2cbc42c8d2b11e2)) (q (w 0x1c02485190022 0x20da034c00100c2 0x1a4256806701ea 0x254c4a088850032) (w 0x23c402980310072 0x4459788591a56 0x18400380490a32 0x22008c2eb0002))) (q (q (w 0x1aa429a838106fe 0x139412d400997fe 0x314c00483250352 0x1a7424d8c3f00b6) (w 0x34ac5978011000a 0x12428c80010c1a 0x217a004c00700c2 0x9ac24d4011965e)) (q (w 0x340128b2f03c2 0x640048d2b001e 0x34ac006800b000e 0xc459780268063) (w 0x3c00480190036 0x21d2006c00d1a56 0x16200dcd2b08e6 0xe4077871902c2))))))) (q (q (q (q (q (q (w 0xbac0bb80430036 0x23dc47580010032 0x245f089b30a32 0x2b72013cd2b000e) (w 0x162013c0271a56 0x641758d2b0282 0xc6013800d0012 0xbac018819b007d)) (q (w 0x2f844d980270002 0x2b7469588f10162 0x34ac02240279a56 0x5dc3d783c119d2) (w 0x34ac01380050386 0x111a018cd2b15ba 0x212c4e883ed0b8e 0x2ed4104826b1a46))) (q (q (w 0x2447b82eb0f72 0x34ac0bb849b0062 0x114c3d74031804e 0x1c4451484ed0422) (w 0x186401888e512c6 0x23dc47788f1001a 0x1d8c3c5874d0386 0x34ac0038009004e)) (q (w 0x32013cd2b15ba 0x9c0bb81a1094a 0x5ea018c0090032 0xc401c80ef025a) (w 0x245f089b305d6 0x11cc07380388063 0xf2407e403f923a 0xc400840438072)))) (q (q (q (w 0x16d44c940118012 0x2b3c30c80f30ba6 0xd643b187b7012a 0xcfc0cc8b9a8063) (w 0x9c00c8359199e 0xbac252803902ae 0x333c18080311026 0x224000800d06b2)) (q (w 0x2400c80270022 0x2cbc3044011800e 0x174c15080028063 0x140426889dd074a) (w 0x69c079858b0a66 0x1edc1ac8095035e 0xc400581c30ec6 0x18640138011004a))) (q (q (w 0x1c6958009001a 0x2172000c0190002 0x3c1758c1f013a 0x26597804b1a56) (w 0x26ac2a184630b9d 0x307c42e849b17e6 0x3c1758009165e 0xf4a004c0011a56)) (q (w 0x264c5c18449099a 0x11aa005c0090002 0x4fa006c99301ee 0x2cbc2ba4011816a) (w 0x7ac02e81248033 0x1b5c3fd803d0392 0x144356877717c2 0x9e3d98a5d0552))))) (q (q (q (q (w 0x143c01081431575 0x1ddc5698be10cf6 0x297415480510d5a 0x2c02010c3050f66) (w 0x67c27e8b370b4a 0x156409780070a3a 0xcf2018c0010012 0x1a941138c5b049a)) (q (w 0xb4c16182130f46 0x23bc2ee88ed15ca 0x2b4c5f0867b10da 0xf63d98a5d00a2) (w 0x62022c04f0015 0x1b5c02282a91772 0x4bc00581c317c2 0x33f200cc0010012))) (q (q (w 0xcf459781cb0042 0xaa400c803d0742 0x34ac5f0867b008a 0x186431680010b5e) (w 0x2c00380250012 0x27a426f8a6e8033 0x146400c8a2302d2 0x14004800705d6)) (q (w 0x66018800b8016 0xc63068b371941 0x2400585590032 0x34ac00e40098002) (w 0x1c00487b314ba 0x26cc03280408017 0xaac386401997c2 0x86c0f680c3056e)))) (q (q (q (w 0x2ec40ee866b0ee6 0x1bb41d5836106ca 0x763d98ad30ec6 0x19842f582710a51) (w 0x3bc4478471009a 0x178c252803900aa 0x1b5c4d982eb0bbe 0x643d98a5d17c2)) (q (w 0x86c0268178807b 0xaac17782ed030e 0x741838801007a 0x2643ed890d0032) (w 0x1bb42d788470066 0x2b4c5f089b30ec6 0x400586190f66 0x232c46c88d510d2))) (q (q (w 0x235c0038cdb1a56 0x66597800911c2 0x1c3c34f813108e9 0x25c0ee80df0c16) (w 0x178c0c882130632 0x21242fe85ff0116 0x17744768ae511ee 0x1b5c4d9886d11de)) (q (w 0x1ab43bb8ad317c2 0x297415480510c32 0x9c42f401d8f66 0x9e3b186ed1656) (w 0x86448802112a1 0x1ea432980110bc5 0x1a3c0f18855148a 0x8fc0ee866b0d7e)))))) (q (q (q (q (q (w 0x15dc4e982a30396 0xc140108359159e 0x7409b80270602 0x2f8433d89b30b5e) (w 0x297415480510c32 0x34ac00c8b2f0f66 0x2c00380090002 0x4fa008c04f0017)) (q (w 0xad44e98c350d1e 0xf241ac80130006 0x17fc23881fd0722 0x178c67c80150bee) (w 0x264085808b0bbe 0x30fc287805502c6 0x182467e869d0936 0x140008d2b165e))) (q (q (w 0x2b4c00580250386 0x1ab43bb87b314ba 0x4415480070012 0xe423980d88007) (w 0x1b5c28c82eb1772 0x2384003800317c2 0x39433640058012 0x1d8c376890d059a)) (q (w 0x7ac0ae82f88017 0x2c3ed86bf0132 0x11ac1b08365000a 0xc2d782eb0756) (w 0x2f8436b87630dda 0x232c46a8869000e 0x34ac00488e111ae 0x135c30340058002)))) (q (q (q (w 0x16243d186390c6a 0x9bc13885cd0d4a 0x18643b187b71672 0x2d6c07780468017) (w 0xbac22e84a50072 0xc1c40080118012 0x3c00080051196 0x1bc01c40059a56)) (q (w 0x214467869f08e6 0xbac007800502ba 0xc00385190002 0x34ac46588d510d2) (w 0x1cc00488e111ae 0x48406b8826800b 0x3bc38c88e918c6 0x6c01c807b0f52))) (q (q (w 0xbac69588f71092 0x26cc00185190002 0x14003800917c2 0x34ac007827e8027) (w 0x200ac00905d6 0xfc04240118022 0x2417581a10022 0x5400180070a32)) (q (w 0x4600280010026 0x173420b84a5177d 0x1174005401988ba 0x26400c87f90f9a) (w 0xc043b187b7012a 0x34c01c400b860a 0x2c03e84730156 0x428c82eb1a56))))) (q (q (q (q (w 0x2b3c13780890006 0x2cac1ac833f0242 0x1400387630dda 0x1400980150022) (w 0x11cc021884c8017 0x1fdc13788510032 0x214c0448acf0f52 0x54005885f10aa)) (q (w 0xc28c82eb0026 0x400280070012 0x11745ad4005965e 0x1f0403180368017) (w 0x348c40f83ef0892 0x2645f98cf90052 0x65434e849b19fa 0x34ac59780250386))) (q (q (w 0x1400380030002 0x2eb42a18aec8007 0x1e2413787630f56 0x3c1758c1f10ba) (w 0x43b186ed1a56 0x16597804b0012 0xd3c1e88b7511c9 0x264c3ee844908a2)) (q (w 0x62c52c8bf30eaa 0x462ac82eb0a3a 0x2cbc08d8bf31879 0x1400883f114b2) (w 0x34ac00380010006 0x2124017807a8023 0xbac0088039165e 0x34ac0168d2b0006)))) (q (q (q (w 0x4600280030002 0x140018001001a 0x1f6c22b8734801b 0x2fcc4c98b831672) (w 0x341828a5904de 0x2443488d511c2 0xc00280010022 0x62c03b8a588027)) (q (w 0xc00080070a3a 0x2b3c4494007800a 0x2964137863f172e 0x3417f8cb90c1e) (w 0x400280090026 0xb400380110006 0x1400080031a56 0xe07f8b428003))) (q (q (w 0x2bbc0eb81d10315 0x1564001803509c2 0x1660088448007 0x34ac00780078002) (w 0x15a006cb2f0013 0x230c46488bb09a2 0x469588b31162 0x4e000801e8023)) (q (w 0x29c28c40159802 0x6600680150076 0x22cc0088a150145 0x211446188b11a56) (w 0xa1400080191192 0x232400a800d0c32 0x460008d2b0032 0x441048a150fb1)))))))) (q (q (q (w 0x230c42280191192 0x469588b31162 0x219a008cb2f1802 0x27041ec8a031862) (w 0x314c2544019806a 0x96c411837f184e 0x2e0c26684d302be 0x40ed80191176)) (q (w 0x16c45ff40198c1a 0x1f6413c806b05fe 0x34ac45980190412 0x3400880151186) (w 0xa1446440198002 0x17c69586190032 0x40068011002a 0x3660080011322))) (q (q (w 0x32008c0010dd1 0xac006c0010dd2 0x2d94011800a802b 0x4c01d88c900ea) (w 0x3400780990fb2 0x23044588d2b1166 0x264400a80010a32 0x4c018400b8002)) (q (w 0x3c29385af125a 0x346958001108a 0xc41140158016 0x5c3f088bb09b6) (w 0x22cc00680151192 0x3c009800b1162 0x2cbc6958001108a 0xe00086e91802))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1523767),(1,1695930),(2,10603642910),(3,12483543070),(4,16644522142),(8,1523745),(41,8523323605835994890271),(62,65894058092349045755609119),(77,62266764097610463937036319),(142,41376886865294350178043729655256842271),(412,12885426230),(604,187),(1431,159),(1536,183),(1685,193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404126 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x2e0008d2b0671 0x300403e809b0239 0x2c00180011a56 0x14a003c0070012) (w 0x14003800b0006 0x12e459780110002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h95 h97 h102 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3924,(R u1 Z14 1),(R u1 Z14 1)⟩,Z967,(R u102 Z1882 102),Z2977⟩,⟨⟨Z340,Z4007,Z340,Z340⟩,Z1211,Z2109,Z3384⟩,⟨⟨Z554,Z4091,Z554,Z554⟩,Z1395,(R u48 Z2450 48),Z3637⟩,⟨(R Z745 u31 31),Z1546,(R Z2749 u119 119),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3943 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),(R u102 (R u98 Z1948 98) 102),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z402,(R Z4024 u23 23),Z402,Z402⟩,Z1236,Z2211,Z3488⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,Z1432,(R u34 (R u18 Z2557 18) 34),Z3689⟩,⟨(R u48 Z784 48),Z1618,Z2788,Z3845⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3962,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R Z2006 u111 111),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2320,Z3547⟩,⟨⟨Z643,Z4145,Z643,Z643⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3738⟩,⟨(R Z826 u112 112),Z1746,Z2897,Z3881⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z3981 u23 23),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1158,Z2047,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,(R u82 Z1323 82),(R u102 Z2364 102),Z3595⟩,⟨⟨Z670,Z4165,Z670,Z670⟩,Z1513,(R (R Z2696 u100 100) u114 114),Z3774⟩,⟨(R u82 Z906 82),(R (R Z1796 u97 97) u100 100),(R (R Z2935 u59 59) u61 61),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z973 18),Z1892,Z2990⟩,⟨⟨Z344,Z4011,Z344,Z344⟩,Z1216,(R u34 Z2122 34),Z3437⟩,⟨⟨Z564,Z4099,Z564,Z564⟩,Z1401,(R u48 (R Z2460 u44 44) 48),Z3644⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1586 95) 127),Z2753,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,Z1958,(R u108 Z3113 108)⟩,⟨⟨Z406,(R Z4030 u23 23),Z406,Z406⟩,Z1248,(R (R u108 (R (R Z2271 u100 100) u106 106) 108) u112 112),Z3495⟩,⟨⟨Z625,Z4121,Z625,Z625⟩,Z1438,Z2597,Z3703⟩,⟨(R u48 Z790 48),(R Z1628 u31 31),(R u102 Z2795 102),Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3966,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1088 18),Z2011,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4049,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,(R u95 Z1484 95),Z2654,Z3749⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R (R Z2907 u119 119) u128 128),Z3885⟩⟩,⟨⟨⟨Z309,Z3985,Z309,Z309⟩,(R u95 Z1166 95),Z2067,Z3321⟩,⟨⟨Z528,Z4069,Z528,Z528⟩,Z1337,(R u48 Z2384 48),Z3602⟩,⟨Z703,Z1521,Z2706,Z3789⟩,⟨Z917,(R u34 Z1812 34),Z2948,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3935,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),(R Z1904 u97 97),Z2998⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,Z1223,Z2170,Z3456⟩,⟨⟨(R Z590 u44 44),Z4106,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1407,Z2511,Z3665⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1594 95) 127),Z2768,Z3830⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,Z1058,Z1971,Z3196⟩,⟨⟨(R u1 Z421 1),Z4034,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,Z2283,Z3503⟩,⟨⟨Z630,Z4127,Z630,Z630⟩,Z1447,(R (R Z2620 u55 55) u59 59),Z3718⟩,⟨(R u48 Z795 48),(R u95 Z1633 95),Z2871,Z3863⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3971,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),(R u48 Z2020 48),(R u63 Z3266 63)⟩,⟨⟨Z471,Z4054,Z471,Z471⟩,(R u18 Z1299 18),(R u48 Z2332 48),Z3574⟩,⟨⟨Z657,Z4157,Z657,Z657⟩,Z1500,Z2665,Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,(R Z2911 u128 128),Z3897⟩⟩,⟨⟨⟨Z328,Z3993,Z328,Z328⟩,Z1196,Z2080,Z3327⟩,⟨⟨Z532,Z4075,Z532,Z532⟩,Z1349,(R u63 (R u48 Z2392 48) 63),Z3616⟩,⟨Z721,Z1535,(R (R Z2724 u55 55) u61 61),Z3799⟩,⟨(R Z940 u23 23),Z1867,(R Z2962 u123 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3939,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),(R u102 (R u98 Z1938 98) 102),Z3071⟩,⟨⟨Z395,(R Z4019 u23 23),Z395,Z395⟩,Z1227,(R Z2196 u59 59),Z3463⟩,⟨⟨Z605,Z4111,Z605,Z605⟩,Z1420,(R (R Z2537 u97 97) u114 114),Z3683⟩,⟨Z780,(R u127 (R u95 Z1599 95) 127),Z2781,Z3837⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3958,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1070,(R Z1984 u55 55),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4039,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1271,(R Z2299 u61 61),Z3521⟩,⟨⟨Z634,Z4131,Z634,Z634⟩,Z1464,(R (R Z2641 u119 119) u123 123),Z3724⟩,⟨Z814,(R u34 (R u1 Z1666 1) 34),(R Z2880 u55 55),Z3874⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3977,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u82 Z1119 82),(R u48 Z2031 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1311,(R u48 Z2342 48),Z3582⟩,⟨⟨Z664,Z4161,Z664,Z664⟩,Z1504,Z2678,Z3764⟩,⟨(R u18 Z890 18),Z1791,Z2922,Z3901⟩⟩,⟨⟨⟨Z332,Z3997,Z332,Z332⟩,Z1202,Z2089,Z3337⟩,⟨⟨Z545,Z4079,Z545,Z545⟩,(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3620⟩,⟨Z725,Z1540,Z2736,Z3805⟩,⟨Z962,(R Z1875 u38 38),Z2968,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3925,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u102 Z1886 102),Z2978⟩,⟨⟨Z341,Z4008,Z341,Z341⟩,Z1212,(R (R Z2112 u97 97) u106 106),Z3385⟩,⟨⟨Z556,Z4093,Z556,Z556⟩,Z1398,(R u48 (R Z2456 u44 44) 48),Z3639⟩,⟨(R Z747 u31 31),Z1547,(R (R Z2750 u119 119) u125 125),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R u102 (R u98 Z1949 98) 102),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z403,(R Z4026 u23 23),Z403,Z403⟩,Z1241,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,Z1433,(R u34 (R u18 Z2560 18) 34),Z3691⟩,⟨Z785,Z1620,(R u102 Z2789 102),Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3963 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),(R (R Z2008 u111 111) u119 119),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1283,(R (R Z2323 u111 111) u125 125),Z3551⟩,⟨⟨Z645,Z4147,Z645,Z645⟩,(R (R Z1473 u31 31) u61 61),Z2647,Z3739⟩,⟨(R Z827 u112 112),Z1751,Z2898,Z3882⟩⟩,⟨⟨⟨Z300,(R Z3982 u23 23),Z300,Z300⟩,(R u95 Z1160 95),(R u102 Z2053 102),Z3317⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,(R u82 Z1325 82),Z2365,Z3596⟩,⟨⟨Z671,Z4166,Z671,Z671⟩,Z1514,(R (R Z2697 u100 100) u114 114),Z3784⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z1893,Z2991⟩,⟨⟨Z345,Z4012,Z345,Z345⟩,Z1217,(R u34 Z2125 34),Z3445⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,Z1403,(R u48 (R Z2461 u44 44) 48),Z3654⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1588 95) 127),Z2755,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1044 u23 23),Z1959,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4031 u23 23),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1251,(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112),Z3496⟩,⟨⟨Z626,Z4122,Z626,Z626⟩,Z1439,(R (R Z2615 u55 55) u59 59),Z3704⟩,⟨Z791,(R Z1629 u31 31),(R u102 Z2799 102),Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3967,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),(R u48 Z2016 48),(R u63 Z3235 63)⟩,⟨⟨Z455,Z4050,Z455,Z455⟩,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3561⟩,⟨⟨Z652,Z4154,Z652,Z652⟩,(R u95 Z1485 95),Z2655,Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,(R Z2908 u119 119),Z3886⟩⟩,⟨⟨⟨Z315,Z3986,Z315,Z315⟩,(R u95 Z1169 95),Z2070,Z3323⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1341,(R u63 (R u48 Z2385 48) 63),Z3613⟩,⟨Z718,Z1525,Z2719,Z3791⟩,⟨Z926,(R Z1824 u44 44),(R (R Z2959 u123 123) u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3936,Z88,Z88⟩,(R u18 Z985 18),(R u102 (R u98 Z1932 98) 102),Z3004⟩,⟨⟨Z361,Z4016,Z361,Z361⟩,Z1224,(R (R Z2191 u44 44) u59 59),Z3458⟩,⟨⟨Z593,Z4108,Z593,Z593⟩,Z1412,Z2512,Z3668⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1595 95) 127),(R Z2776 u38 38),Z3831⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z1059,(R Z1979 u55 55),(R Z3198 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4035,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,Z2285,Z3505⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,Z1452,Z2623,Z3719⟩,⟨(R u48 Z796 48),(R u95 Z1634 95),Z2872,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3973,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z2021,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,(R u18 Z1303 18),(R u48 Z2333 48),Z3575⟩,⟨⟨Z659,Z4158,Z659,Z659⟩,Z1501,Z2670,Z3761⟩,⟨(R u82 (R u65 Z862 65) 82),Z1770,Z2912,Z3898⟩⟩,⟨⟨⟨Z329,Z3994,Z329,Z329⟩,Z1197,Z2083,Z3328⟩,⟨⟨Z536,Z4076,Z536,Z536⟩,(R Z1362 u31 31),(R u63 Z2394 63),Z3617⟩,⟨Z722,Z1536,(R (R Z2726 u55 55) u61 61),Z3800⟩,⟨Z950,Z1868,(R (R Z2964 u123 123) u125 125),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3940,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),(R u102 (R u98 Z1942 98) 102),Z3086⟩,⟨⟨Z399,(R Z4020 u23 23),Z399,Z399⟩,Z1228,(R u108 Z2198 108),Z3464⟩,⟨⟨(R u108 Z606 108),Z4112,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1424,(R (R Z2538 u97 97) u114 114),Z3684⟩,⟨(R u48 Z781 48),(R u95 Z1600 95),(R u102 Z2782 102),Z3840⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3959,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,Z1985,Z3220⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,(R Z2300 u61 61),Z3524⟩,⟨⟨Z637,Z4132,Z637,Z637⟩,(R Z1468 u31 31),(R (R Z2642 u119 119) u123 123),Z3733⟩,⟨Z815,(R u34 (R u1 Z1668 1) 34),(R Z2881 u55 55),Z3875⟩⟩,⟨⟨⟨Z275,Z3978,Z275,Z275⟩,(R u82 Z1120 82),(R Z2034 u38 38),(R u63 Z3271 63)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,(R u82 Z1316 82),(R u48 Z2345 48),Z3589⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,Z1507,Z2680,Z3765⟩,⟨(R u18 Z891 18),Z1792,Z2932,Z3902⟩⟩,⟨⟨⟨Z333,Z3998,Z333,Z333⟩,(R Z1203 u23 23),Z2102,Z3339⟩,⟨⟨Z547,Z4081,Z547,Z547⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3632⟩,⟨Z726,Z1541,Z2745,Z3806⟩,⟨Z963,(R Z1877 u38 38),Z2969,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3926,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u102 Z1887 102),Z2981⟩,⟨⟨Z342,Z4009,Z342,Z342⟩,Z1214,(R (R Z2114 u97 97) u106 106),Z3395⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,Z1399,(R u48 (R Z2458 u44 44) 48),Z3641⟩,⟨(R Z748 u31 31),Z1548,(R Z2751 u125 125),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u102 (R u98 Z1950 98) 102),(R u108 Z3111 108)⟩,⟨⟨Z404,(R Z4028 u23 23),Z404,Z404⟩,Z1242,(R u108 Z2259 108),Z3491⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,Z1436,(R u34 (R u18 Z2561 18) 34),Z3692⟩,⟨(R u48 Z786 48),Z1623,(R u102 Z2793 102),Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3964,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,(R Z2324 u111 111),Z3553⟩,⟨⟨Z648,Z4149,Z648,Z648⟩,(R u95 Z1475 95),Z2652,Z3745⟩,⟨(R Z828 u112 112),Z1752,Z2904,Z3883⟩⟩,⟨⟨⟨Z302,Z3983,Z302,Z302⟩,Z1161,Z2064,Z3318⟩,⟨⟨Z524,Z4067,Z524,Z524⟩,(R u82 Z1328 82),(R u102 Z2375 102),Z3598⟩,⟨⟨Z694,Z4167,Z694,Z694⟩,Z1515,(R (R Z2699 u100 100) u114 114),Z3786⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2946,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3932,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1894,Z2992⟩,⟨⟨Z346,Z4013,Z346,Z346⟩,Z1218,(R u34 Z2134 34),Z3446⟩,⟨⟨Z568,Z4103,Z568,Z568⟩,Z1404,Z2488,Z3661⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1589 95) 127),Z2757,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),Z1962,Z3177⟩,⟨⟨(R u1 Z417 1),(R Z4032 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1254,Z2276,Z3498⟩,⟨⟨Z627,Z4123,Z627,Z627⟩,Z1440,(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨(R u48 Z792 48),(R Z1630 u31 31),(R Z2801 u114 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3969,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),Z2017,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z460,Z4051,Z460,Z460⟩,(R u18 Z1293 18),Z2329,Z3564⟩,⟨⟨Z653,Z4155,Z653,Z653⟩,(R u95 Z1487 95),Z2656,Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,(R (R Z2909 u119 119) u128 128),Z3895⟩⟩,⟨⟨⟨Z318,Z3987,Z318,Z318⟩,(R Z1178 u119 119),Z2076,Z3324⟩,⟨⟨Z530,Z4073,Z530,Z530⟩,Z1343,(R u63 (R u48 Z2388 48) 63),Z3614⟩,⟨Z719,Z1526,(R (R Z2721 u55 55) u61 61),Z3793⟩,⟨Z937,Z1852,(R (R Z2960 u123 123) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3937,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),(R u102 (R u98 Z1936 98) 102),(R (R Z3015 u106 106) u114 114)⟩,⟨⟨Z377,(R Z4017 u23 23),Z377,Z377⟩,Z1225,(R (R Z2193 u44 44) u59 59),Z3460⟩,⟨⟨(R u108 Z595 108),Z4109,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1413,Z2513,Z3670⟩,⟨Z777,(R u127 (R u95 Z1597 95) 127),(R Z2778 u38 38),Z3833⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3956,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1065,(R Z1982 u55 55),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4036,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,Z2294,Z3506⟩,⟨⟨Z632,Z4129,Z632,Z632⟩,Z1453,Z2624,Z3721⟩,⟨(R u48 Z797 48),(R Z1658 u128 128),Z2875,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3975,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R u48 Z2028 48),(R u63 Z3268 63)⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,(R u18 Z1305 18),Z2339,Z3578⟩,⟨⟨Z660,Z4159,Z660,Z660⟩,Z1502,Z2671,Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,Z2920,Z3899⟩⟩,⟨⟨⟨Z330,Z3995,Z330,Z330⟩,Z1199,Z2086,Z3333⟩,⟨⟨Z542,Z4077,Z542,Z542⟩,(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3618⟩,⟨Z723,Z1538,Z2732,Z3801⟩,⟨Z952,Z1872,Z2965,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R u102 (R u98 Z1943 98) 102),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z400,(R Z4022 u23 23),Z400,Z400⟩,Z1229,(R u108 Z2200 108),Z3465⟩,⟨⟨(R u108 Z611 108),Z4113,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1429,(R (R Z2539 u97 97) u114 114),Z3686⟩,⟨Z782,Z1606,Z2783,Z3841⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3960,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,Z1997,Z3221⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,(R Z2302 u61 61),Z3525⟩,⟨⟨Z638,Z4141,Z638,Z638⟩,(R (R Z1469 u31 31) u61 61),(R Z2644 u123 123),Z3735⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),(R Z2883 u55 55),Z3878⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3979,(R u102 Z277 102),(R u102 Z277 102)⟩,Z1126,(R u102 Z2040 102),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z517,Z4062,Z517,Z517⟩,(R u82 Z1319 82),(R Z2354 u38 38),Z3591⟩,⟨⟨Z667,Z4163,Z667,Z667⟩,Z1509,Z2682,Z3769⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1794 u97 97) u100 100),(R (R Z2933 u59 59) u61 61),Z3903⟩⟩,⟨⟨⟨Z335,Z4005,Z335,Z335⟩,(R Z1205 u23 23),Z2103,Z3341⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,(R Z1391 u123 123),(R u63 Z2402 63),Z3633⟩,⟨Z729,Z1542,(R (R Z2747 u119 119) u125 125),Z3808⟩,⟨Z964,(R u102 Z1880 102),Z2971,(R Z3922 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u102 Z1888 102),Z2989⟩,⟨⟨Z343,Z4010,Z343,Z343⟩,Z1215,(R (R Z2115 u97 97) u106 106),Z3424⟩,⟨⟨Z558,Z4097,Z558,Z558⟩,Z1400,(R u48 Z2459 48),Z3642⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1583 95) 127),(R (R Z2752 u119 119) u125 125),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,(R u102 Z1955 102),Z3112⟩,⟨⟨Z405,(R Z4029 u23 23),Z405,Z405⟩,Z1247,(R (R u108 (R (R Z2270 u100 100) u106 106) 108) u112 112),Z3493⟩,⟨⟨Z624,Z4120,Z624,Z624⟩,Z1437,Z2594,Z3697⟩,⟨(R u48 Z787 48),(R Z1627 u31 31),Z2794,Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3965,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1287,(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨⟨Z650,Z4151,Z650,Z650⟩,Z1478,Z2653,Z3746⟩,⟨Z830,Z1754,(R (R Z2906 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨Z305,Z3984,Z305,Z305⟩,(R u95 Z1163 95),Z2065,Z3319⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,(R u82 Z1332 82),(R (R Z2378 u106 106) u112 112),Z3601⟩,⟨Z695,Z1516,Z2700,Z3787⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1811 34),Z2947,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z982 18),Z1898,Z2995⟩,⟨⟨Z347,Z4014,Z347,Z347⟩,Z1222,(R u34 Z2135 34),Z3447⟩,⟨⟨(R Z588 u44 44),Z4104,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1406,Z2499,Z3663⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1592 95) 127),Z2762,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z1965,Z3194⟩,⟨⟨(R u1 Z420 1),(R Z4033 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1256,Z2281,Z3500⟩,⟨⟨Z628,Z4125,Z628,Z628⟩,Z1442,(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨(R u48 Z793 48),(R Z1631 u31 31),Z2859,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3970,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),(R u48 Z2019 48),(R u63 Z3265 63)⟩,⟨⟨Z469,Z4053,Z469,Z469⟩,(R u18 Z1297 18),(R u48 Z2330 48),Z3572⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,Z1490,Z2664,Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,(R (R Z2910 u119 119) u128 128),Z3896⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3988,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1182,Z2077,Z3325⟩,⟨⟨Z531,Z4074,Z531,Z531⟩,Z1344,(R u63 (R u48 Z2390 48) 63),Z3615⟩,⟨Z720,Z1533,(R (R Z2722 u55 55) u61 61),Z3794⟩,⟨(R Z938 u23 23),Z1866,(R (R Z2961 u123 123) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3938,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R u102 (R u98 Z1937 98) 102),(R (R Z3017 u106 106) u114 114)⟩,⟨⟨Z385,(R Z4018 u23 23),Z385,Z385⟩,Z1226,(R (R Z2195 u44 44) u59 59),Z3462⟩,⟨⟨(R u108 Z600 108),Z4110,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1415,Z2525,Z3680⟩,⟨Z779,(R u127 (R u95 Z1598 95) 127),(R Z2779 u38 38),Z3835⟩⟩,⟨⟨⟨Z194,Z3957,Z194,Z194⟩,Z1069,(R Z1983 u55 55),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z426 1),Z4038,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,(R Z2297 u61 61),Z3517⟩,⟨⟨Z633,Z4130,Z633,Z633⟩,Z1455,Z2630,Z3722⟩,⟨Z804,(R u34 (R u1 Z1663 1) 34),Z2878,Z3873⟩⟩,⟨⟨⟨Z244,Z3976,Z244,Z244⟩,(R u82 Z1115 82),(R u48 Z2029 48),(R u63 Z3269 63)⟩,⟨⟨(R (R Z510 u66 66) u106 106),Z4059,(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,(R u18 Z1306 18),(R u48 Z2341 48),Z3579⟩,⟨⟨Z663,Z4160,Z663,Z663⟩,Z1503,Z2673,Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,Z2921,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z331,Z3996,Z331,Z331⟩,Z1200,Z2088,Z3335⟩,⟨⟨Z543,Z4078,Z543,Z543⟩,(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3619⟩,⟨Z724,Z1539,Z2733,Z3803⟩,⟨Z953,(R Z1874 u38 38),Z2966,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R u102 (R u98 Z1944 98) 102),(R Z3093 u59 59)⟩,⟨⟨Z401,(R Z4023 u23 23),Z401,Z401⟩,Z1235,(R u108 Z2205 108),Z3467⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,Z1430,(R u34 (R u18 Z2551 18) 34),Z3688⟩,⟨Z783,Z1617,(R u102 Z2787 102),Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3961,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z3222⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2307,Z3546⟩,⟨⟨Z640,Z4143,Z640,Z640⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3737⟩,⟨Z820,(R (R u34 (R Z1729 u2 2) 34) u38 38),(R Z2884 u55 55),Z3880⟩⟩,⟨⟨⟨Z287,Z3980,Z287,Z287⟩,(R u95 Z1157 95),(R u102 Z2041 102),(R u63 Z3273 63)⟩,⟨⟨Z518,Z4063,Z518,Z518⟩,(R u82 Z1322 82),(R u102 Z2363 102),Z3593⟩,⟨⟨Z668,Z4164,Z668,Z668⟩,Z1510,Z2691,Z3773⟩,⟨(R u82 Z903 82),(R (R Z1795 u97 97) u100 100),(R (R Z2934 u59 59) u61 61),Z3904⟩⟩,⟨⟨⟨Z336,Z4006,Z336,Z336⟩,Z1210,Z2106,Z3372⟩,⟨⟨Z551,Z4087,Z551,Z551⟩,Z1394,(R u48 Z2449 48),Z3635⟩,⟨Z735,Z1545,(R (R Z2748 u119 119) u125 125),Z3809⟩,⟨Z966,(R u102 Z1881 102),Z2972,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
