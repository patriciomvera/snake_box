import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (lf 1138823) (lf 106115288703129) (lf 576522881959002192) (lf 1138823)) (node (lf 954862087519248530) (lf 118210990497927) (lf 139104060407996) (lf 954862087519248530)) (node (lf 123705863905425) (lf 117661972979858) (lf 1966192) (lf 123705863905425)) (node (lf 62126769446959) (lf 1843297) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 110512261177481) (lf 102816283967642) (lf 134156727894194) (lf 110512261177481)) (node (lf 119307280490633) (lf 113813212455051) (lf 8657969217) (lf 119307280490633)) (node (lf 127004935774343) (lf 118211661586583) (lf 138550679928886) (lf 127004935774343)) (node (lf 132504104607889) (lf 15705358563) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 112710479093899) (lf 106115557138589) (lf 7986896951) (lf 112710479093899)) (node (lf 102265051635850) (lf 423382350740144198) (lf 131951059927056) (lf 102265051635850)) (node (lf 1400875) (lf 123709622509721) (lf 117661569302606) (lf 1400875)) (node (lf 837769598330101906) (lf 1925227) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 7674638256168252833928) (lf 106115557171361) (lf 1007731) (lf 7674638256168252833928)) (node (lf 35736342732825) (lf 132506252353743) (lf 105563585773596) (lf 35736342732825)) (node (lf 15906349229) (lf 123709890928797) (lf 138553498501216) (lf 15906349229)) (node (lf 100617327796375) (lf 1135039063399416012) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 10134560903) (lf 864792845361676440) (lf 16175177961) (lf 10134560903)) (node (lf 118207768879251) (lf 1035941177416278150) (lf 1007735) (lf 118207768879251)) (node (lf 1008894837687255184) (lf 16443416787) (lf 113261375242286) (lf 1008894837687255184)) (node (lf 97318524526737) (lf 4722803383716452892704) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 9597722763) (lf 68723570860061) (lf 8389566579) (lf 9597722763)) (node (lf 6789122479188201341064) (lf 1679437) (lf 3342661) (lf 6789122479188201341064)) (node (lf 819750800968704134) (lf 972895731106496662) (lf 123157785346106) (lf 819750800968704134)) (node (lf 8855301943827497320592) (lf 531481937547149350) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 43433863553039) (lf 139101174472861) (lf 7986913385) (lf 43433863553039)) (node (lf 121506572230797) (lf 14027448519) (lf 100065759117336) (lf 121506572230797)) (node (lf 129205167038635) (lf 977398781112287384) (lf 131955220676686) (lf 129205167038635)) (node (lf 12685058227) (lf 15906726115) (lf 12685058227) (lf 12685058227))) (node (node (lf 10403111059) (lf 106115490054304) (lf 1007675) (lf 10403111059)) (node (lf 53330676293661) (lf 132505178579089) (lf 128653330300956) (lf 53330676293661)) (node (lf 26391433527334) (lf 139103053717661) (lf 138553901154406) (lf 26391433527334)) (node (lf 828762948696850582) (lf 1974507) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 13355835527) (lf 549472143847800858) (lf 132507057660081) (lf 13355835527)) (node (lf 118209782145171) (lf 13490512009) (lf 1056893) (lf 118209782145171)) (node (lf 1482921) (lf 14832803989) (lf 102266795671606) (lf 1482921)) (node (lf 132504104607919) (lf 123709823844560) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 10403045515) (lf 106115557187757) (lf 134706416484532) (lf 10403045515)) (node (lf 7969822190145161576584) (lf 13758980237) (lf 95667175669776) (lf 7969822190145161576584)) (node (lf 11342766217) (lf 6510288983) (lf 133053390143546) (lf 11342766217)) (node (lf 102816619602099) (lf 15503777959) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113809185431687) (lf 9298010295745849426076) (lf 576525631274942520) (lf 113809185431687)) (node (lf 121508719730837) (lf 62128917192783) (lf 126454038577176) (lf 121508719730837)) (node (lf 1053944579064430763) (lf 549490837760327706) (lf 128657222615126) (lf 1053944579064430763)) (node (lf 12416622741) (lf 1941613) (lf 12416622741) (lf 12416622741))) (node (node (lf 14161240211) (lf 1679561) (lf 4722929499900524331068) (lf 14161240211)) (node (lf 53330676293649) (lf 132506252353681) (lf 1490998) (lf 53330676293649)) (node (lf 97318524510375) (lf 1135030266232471708) (lf 133057014022256) (lf 97318524510375)) (node (lf 4362543159) (lf 1925351) (lf 4362543159) (lf 4362543159)))) (node (node (node (lf 84122371432583) (lf 846779546229620890) (lf 134706483716275) (lf 84122371432583)) (node (lf 963870385950048390) (lf 15638143177) (lf 1056881) (lf 963870385950048390)) (node (lf 56628540203047) (lf 4353854987594686316566) (lf 123157516910646) (lf 56628540203047)) (node (lf 132503030833297) (lf 1013430876934635680) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13624369291) (lf 139100906021045) (lf 974935) (lf 13624369291)) (node (lf 102814874558611) (lf 15906611405) (lf 117657408552976) (lf 102814874558611)) (node (lf 15637815465) (lf 6510288921) (lf 126456722931776) (lf 15637815465)) (node (lf 102816619585683) (lf 131957033582792) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 7674566190327676371080) (lf 576496490458316832) (lf 8389615723) (lf 7674566190327676371080)) (node (lf 8117414157133615939724) (lf 123709085573325) (lf 1277980) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 6510321693) (lf 126458870415456) (lf 15906218155)) (node (lf 1499191) (lf 139104127639725) (lf 1499191) (lf 1499191))) (node (node (lf 117108257235091) (lf 1630279) (lf 139104127525053) (lf 117108257235091)) (node (lf 106113677893777) (lf 7718232147) (lf 1753174) (lf 106113677893777)) (node (lf 1450033) (lf 6510338127) (lf 1450033) (lf 1450033)) (node (lf 101717107974297) (lf 1892527) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1204359) (lf 106115288604825) (lf 576522881959002160) (lf 1204359)) (node (lf 1237015) (lf 127008023109831) (lf 1056891) (lf 1237015)) (node (lf 123708011454617) (lf 133055135768722) (lf 1982578) (lf 123708011454617)) (node (lf 62125695688721) (lf 4722803383716721393744) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 756688309946753158) (lf 1548349) (lf 134156727763122) (lf 756688309946753158)) (node (lf 119309428007061) (lf 128656686547147) (lf 8657838145) (lf 119309428007061)) (node (lf 100617059360903) (lf 118761685926086) (lf 105565599039546) (lf 100617059360903)) (node (lf 7084346957107568115856) (lf 16242229475) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 95118293082253) (lf 139101174472885) (lf 7986798679) (lf 95118293082253)) (node (lf 102264984453258) (lf 423382350740144142) (lf 138548129792016) (lf 102264984453258)) (node (lf 58827831894059) (lf 119311441666201) (lf 123159127523406) (lf 58827831894059)) (node (lf 1089971177462849682) (lf 549498535348551754) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 10134659219) (lf 106115557105825) (lf 8255332411) (lf 10134659219)) (node (lf 53328528777241) (lf 123709085573265) (lf 113260167282716) (lf 53328528777241)) (node (lf 15906218125) (lf 139103322218701) (lf 128658296356966) (lf 15906218125)) (node (lf 828762948696850582) (lf 1135039063399415980) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 11208302727) (lf 1531963) (lf 16175177937) (lf 11208302727)) (node (lf 100615582834823) (lf 14027399367) (lf 1007711) (lf 100615582834823)) (node (lf 1008911880453062808) (lf 14832836821) (lf 126455514972206) (lf 1008911880453062808)) (node (lf 106114751783081) (lf 123709890961617) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 10403029131) (lf 35738221977629) (lf 139104664576213) (lf 10403029131)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 83572547584016) (lf 7969714099905612644488)) (node (lf 1035923583082487942) (lf 118761685827734) (lf 126456320278586) (lf 1035923583082487942)) (node (lf 8855301943827497287824) (lf 15504007367) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 96216999387275) (lf 139100905971869) (lf 7986815065) (lf 96216999387275)) (node (lf 121508719730843) (lf 936862535504150670) (lf 102264782405656) (lf 121508719730843)) (node (lf 102816082649227) (lf 1008925627771322520) (lf 138552290541646) (lf 102816082649227)) (node (lf 12148170901) (lf 15906726059) (lf 12148170901) (lf 12148170901))) (node (node (lf 12013723795) (lf 106115489988768) (lf 4722929499901061333084) (lf 12013723795)) (node (lf 35736342700049) (lf 132506252353737) (lf 131951865233436) (lf 35736342700049)) (node (lf 26391433527310) (lf 139103053652125) (lf 131957099724906) (lf 26391433527310)) (node (lf 101167352037526) (lf 1974503) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208417415) (lf 549471593488007194) (lf 1085497268139327664) (lf 11208417415)) (node (lf 118209782145159) (lf 14564335817) (lf 8658067569) (lf 118209782145159)) (node (lf 1482925) (lf 9003002018649834406036) (lf 105565330604086) (lf 1482925)) (node (lf 132503030849681) (lf 123709823844512) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 11476787339) (lf 106115557187741) (lf 138554908508340) (lf 11476787339)) (node (lf 7969822190145161560200) (lf 14832771277) (lf 102264245534736) (lf 7969822190145161560200)) (node (lf 15637749927) (lf 5973401625) (lf 138550948364346) (lf 15637749927)) (node (lf 133602945179827) (lf 1044962122311188646) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 927837190347636870) (lf 9298023808193998979228) (lf 576525631274811448) (lf 927837190347636870)) (node (lf 6936696433977169445004) (lf 53331750412305) (lf 128653061865496) (lf 6936696433977169445004)) (node (lf 1053937981860438154) (lf 549489737577611290) (lf 131955757547606) (lf 1053937981860438154)) (node (lf 16443187381) (lf 68727060930667) (lf 16443187381) (lf 16443187381))) (node (node (lf 14161436819) (lf 1745097) (lf 139104664527069) (lf 14161436819)) (node (lf 88521223381137) (lf 8855446076609906966728) (lf 1523770) (lf 88521223381137)) (node (lf 11879702699) (lf 1135030266232406172) (lf 138554572243056) (lf 11879702699)) (node (lf 3825655833) (lf 1925327) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 110511187370119) (lf 103366643826858) (lf 134706483585203) (lf 110511187370119)) (node (lf 1253401) (lf 8560262142083443769480) (lf 1056865) (lf 1253401)) (node (lf 100617059377319) (lf 119311441748167) (lf 126456051843126) (lf 100617059377319)) (node (lf 106114751733905) (lf 1859683) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13624500363) (lf 103916399599773) (lf 974903) (lf 13624500363)) (node (lf 102814874558603) (lf 14832738445) (lf 123154966773776) (lf 102814874558603)) (node (lf 12416524425) (lf 123709622509781) (lf 128655746220096) (lf 12416524425)) (node (lf 133603213631667) (lf 131957033582760) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674638247921714299016) (lf 576496490458251296) (lf 1024123) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 114912858316945) (lf 95667980976156) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 8389369885) (lf 128657893703776) (lf 12685025453)) (node (lf 531455546046693414) (lf 139104396091597) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 99516339658901) (lf 56630687948871) (lf 139104597410012) (lf 99516339658901)) (node (lf 123705863938193) (lf 133605092925651) (lf 1835104) (lf 123705863938193)) (node (lf 35737416622125) (lf 778327) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115288719529) (lf 1695919) (lf 106115288719529) (lf 106115288719529))))) (node (node (node (node (lf 1204363) (lf 864792845495992488) (lf 576522881958805552) (lf 1204363)) (node (lf 47832447000599) (lf 118211393151111) (lf 1056887) (lf 47832447000599)) (node (lf 123708011454609) (lf 14564368595) (lf 2064508) (lf 123708011454609)) (node (lf 62126769446929) (lf 4722803383716721393696) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 900803498022609030) (lf 35738222026781) (lf 133605831098546) (lf 900803498022609030)) (node (lf 119309428072601) (lf 128656552321162) (lf 3350935) (lf 119309428072601)) (node (lf 127005875364007) (lf 972895731106496662) (lf 113262180548666) (lf 127005875364007)) (node (lf 8855301943827497320616) (lf 16242262243) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 112710479126669) (lf 106115557073053) (lf 7986798647) (lf 112710479126669)) (node (lf 121506840682651) (lf 423382350740111374) (lf 85772107743256) (lf 121506840682651)) (node (lf 102816082665643) (lf 123709622493337) (lf 126457662455886) (lf 102816082665643)) (node (lf 1089973376486105234) (lf 549498535348355114) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 10403094675) (lf 106115288670369) (lf 1007723) (lf 10403094675)) (node (lf 35736342732817) (lf 132506252353741) (lf 117658213859356) (lf 35736342732817)) (node (lf 8707709976289488486540) (lf 123709890863261) (lf 131956831289446) (lf 8707709976289488486540)) (node (lf 101167352135846) (lf 1080994218401956012) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 10134610055) (lf 549472143847866410) (lf 16175177905) (lf 10134610055)) (node (lf 118207768879239) (lf 14564270279) (lf 974943) (lf 118207768879239)) (node (lf 160532187676712) (lf 16443449557) (lf 131953073193006) (lf 160532187676712)) (node (lf 97318524493969) (lf 123709890961569) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11476770955) (lf 68723839311901) (lf 139104664576181) (lf 11476770955)) (node (lf 7969822190145161576596) (lf 14832738507) (lf 85771570872336) (lf 7969822190145161576596)) (node (lf 11879653543) (lf 118211594469526) (lf 128655343566906) (lf 11879653543)) (node (lf 1466419) (lf 15504007335) (lf 1466419) (lf 1466419))) (node (node (lf 113809185431691) (lf 139100905906333) (lf 7986683961) (lf 113809185431691)) (node (lf 121508719763613) (lf 1712209) (lf 105563317338136) (lf 121508719763613)) (node (lf 129205167055019) (lf 549490837760393290) (lf 123159664394326) (lf 129205167055019)) (node (lf 16443154611) (lf 15772442795) (lf 16443154611) (lf 16443154611))) (node (node (lf 14161207443) (lf 106115221553312) (lf 4722929499901061333052) (lf 14161207443)) (node (lf 53328528744465) (lf 123709085524113) (lf 138548935098396) (lf 53328528744465)) (node (lf 26391433494542) (lf 1135030266232471756) (lf 133056611369066) (lf 26391433494542)) (node (lf 100617260679318) (lf 1974479) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355901063) (lf 103916399583387) (lf 1990771) (lf 13355901063)) (node (lf 819738705199775878) (lf 15638077641) (lf 8658067553) (lf 819738705199775878)) (node (lf 12081004712) (lf 4353854988144777773078) (lf 113261912113206) (lf 12081004712)) (node (lf 106114751766673) (lf 123709823778976) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13624270987) (lf 139101174472891) (lf 974963) (lf 13624270987)) (node (lf 1269787) (lf 15906513101) (lf 105562780467216) (lf 1269787)) (node (lf 12416589993) (lf 6510288981) (lf 113262583201856) (lf 12416589993)) (node (lf 102816485367955) (lf 7584161895) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 97317584773257) (lf 1581121) (lf 576525630469505080) (lf 97317584773257)) (node (lf 8117288054694580748428) (lf 62127843434513) (lf 131951596797976) (lf 8117288054694580748428)) (node (lf 11879686315) (lf 1810525) (lf 133055269191766) (lf 11879686315)) (node (lf 12685058197) (lf 139104396091627) (lf 12685058197) (lf 12685058197))) (node (node (lf 7748434236364146507923) (lf 1745101) (lf 139104664527037) (lf 7748434236364146507923)) (node (lf 106113677893785) (lf 8855378520966094717072) (lf 1572928) (lf 106113677893785)) (node (lf 11745452199) (lf 1135028616360984732) (lf 138554706460786) (lf 11745452199)) (node (lf 4362543129) (lf 1925295) (lf 4362543129) (lf 4362543129)))) (node (node (node (lf 92919001391241) (lf 103366643826842) (lf 133605898215603) (lf 92919001391241)) (node (lf 84122774184073) (lf 1663051) (lf 1056833) (lf 84122774184073)) (node (lf 100616656707719) (lf 119311441748119) (lf 128655075131446) (lf 100616656707719)) (node (lf 132504104607913) (lf 63229100089443) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 7453250302387237781643) (lf 139100906021037) (lf 7986896999) (lf 7453250302387237781643)) (node (lf 85772310036618) (lf 8707854109071898132620) (lf 126453501706256) (lf 85772310036618)) (node (lf 15637881001) (lf 119311441764505) (lf 131954281152576) (lf 15637881001)) (node (lf 133602945163411) (lf 128108541313192) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 7674638256168252850316) (lf 576496490189815840) (lf 8389615675) (lf 7674638256168252850316)) (node (lf 1318945) (lf 123709085573321) (lf 100066027552796) (lf 1318945)) (node (lf 15906250925) (lf 68725987057693) (lf 131956428636256) (lf 15906250925)) (node (lf 531455546046595094) (lf 139104396091565) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 117108525703317) (lf 118211393167559) (lf 139104597409980) (lf 117108525703317)) (node (lf 123708011454621) (lf 118211795902611) (lf 1884262) (lf 123708011454621)) (node (lf 35737416622121) (lf 778319) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115288719513) (lf 1080992568866095278) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 9799024774) (lf 833265998702641304) (lf 576522881690370096) (lf 9799024774)) (node (lf 100615582834835) (lf 127008023044231) (lf 1056863) (lf 100615582834835)) (node (lf 864779649611399312) (lf 14832804051) (lf 105564793733166) (lf 864779649611399312)) (node (lf 106114751783085) (lf 4722803383716721328160) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 900812294115631238) (lf 68723839311931) (lf 2007157) (lf 900812294115631238)) (node (lf 119309428007049) (lf 128656686538890) (lf 3326245) (lf 119309428007049)) (node (lf 127005875298439) (lf 118761685926038) (lf 117660227125306) (lf 127005875298439)) (node (lf 8855234388183685070992) (lf 531481937547378726) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 1171471) (lf 139101174472877) (lf 7986667575) (lf 1171471)) (node (lf 121506572230805) (lf 14027448523) (lf 1245208) (lf 121506572230805)) (node (lf 102815948431499) (lf 123709622395033) (lf 128656685744206) (lf 102815948431499)) (node (lf 12416622771) (lf 549497984988561450) (lf 12416622771) (lf 12416622771))) (node (node (lf 12013707411) (lf 106115490054320) (lf 8255266875) (lf 12013707411)) (node (lf 53328528777233) (lf 123709085556881) (lf 123155772080156) (lf 53328528777233)) (node (lf 1433647) (lf 139103322218653) (lf 133056342933606) (lf 1433647)) (node (lf 101167352135830) (lf 1135037413930401964) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 11208351879) (lf 549472143847866394) (lf 16174948529) (lf 11208351879)) (node (lf 118209782161559) (lf 15638012103) (lf 70376932425822) (lf 118209782161559)) (node (lf 1417385) (lf 16443482325) (lf 138550143057966) (lf 1417385)) (node (lf 106114751783057) (lf 123709890896033) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13624254603) (lf 106115557187765) (lf 138554908754100) (lf 13624254603)) (node (lf 7969822186296669536392) (lf 15906480331) (lf 1179664) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 1777753) (lf 131953878499386) (lf 12416524455)) (node (lf 63225878470707) (lf 127008828350631) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 96216999387271) (lf 9298023808194401697964) (lf 576525631274942552) (lf 96216999387271)) (node (lf 121506572181645) (lf 53331750412361) (lf 113259898847256) (lf 121506572181645)) (node (lf 129205167022219) (lf 549490837760393242) (lf 126458199326806) (lf 129205167022219)) (node (lf 12685090997) (lf 1062978719843958954) (lf 12685090997) (lf 12685090997))) (node (node (lf 12013756563) (lf 178126521466952) (lf 4722929499901061201980) (lf 12013756563)) (node (lf 53330676293657) (lf 132505178546321) (lf 1425454) (lf 53330676293657)) (node (lf 25841342136334) (lf 1008927826794610844) (lf 138554169589866) (lf 25841342136334)) (node (lf 1515577) (lf 1974447) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13356032135) (lf 102816351084699) (lf 134706483716307) (lf 13356032135)) (node (lf 963853893275631750) (lf 14027399305) (lf 8658067521) (lf 963853893275631750)) (node (lf 1368103) (lf 4353854988144777674774) (lf 117659958689846) (lf 1368103)) (node (lf 132504104607917) (lf 123709555343520) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11476885643) (lf 103916399665309) (lf 974951) (lf 11476885643)) (node (lf 3959660571) (lf 14027432077) (lf 113259361976336) (lf 3959660571)) (node (lf 11879653513) (lf 6510288969) (lf 123158187999296) (lf 11879653513)) (node (lf 133603213615283) (lf 132506789159081) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 6493974569610265067656) (lf 576496490458316848) (lf 8389615731) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 62128917192721) (lf 138548666662936) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 8389402717) (lf 138552827412566) (lf 12684992683)) (node (lf 16443220149) (lf 139104127639757) (lf 16443220149) (lf 16443220149))) (node (node (lf 86321931657363) (lf 14228750536) (lf 139104664395965) (lf 86321931657363)) (node (lf 123705863938201) (lf 1728595) (lf 1687630) (lf 123705863938201)) (node (lf 792729753094504590) (lf 794719) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 106115288719541) (lf 1892559) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 110511187435657) (lf 103366643761306) (lf 134156727894226) (lf 110511187435657)) (node (lf 119307280507017) (lf 7181295691) (lf 8657969249) (lf 119307280507017)) (node (lf 127005875314855) (lf 119311441649815) (lf 131953610063926) (lf 127005875314855)) (node (lf 132503030800529) (lf 133606435250403) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 86321394720907) (lf 139100906021021) (lf 7986896983) (lf 86321394720907)) (node (lf 102265051635858) (lf 1695823) (lf 128652524994576) (lf 102265051635858)) (node (lf 8560118009301034123400) (lf 123709622509769) (lf 138551351017536) (lf 8560118009301034123400)) (node (lf 133603213598867) (lf 131957033337000) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7674638256168252850312) (lf 106115557171377) (lf 8255332459) (lf 7674638256168252850312)) (node (lf 18143888220177) (lf 114912858284177) (lf 102265050841116) (lf 18143888220177)) (node (lf 12684992653) (lf 139103322218709) (lf 133055940280416) (lf 12684992653)) (node (lf 101717107957911) (lf 139104127393965) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 954862087250813074) (lf 127008023060679) (lf 139104597278908) (lf 954862087250813074)) (node (lf 106113677861009) (lf 133605092909203) (lf 1917034) (lf 106113677861009)) (node (lf 35737416622097) (lf 6376054863) (lf 35737416622097) (lf 35737416622097)) (node (lf 101717107875993) (lf 1974385) (lf 101717107875993) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141e0c181850a0d 0x141c25881810969 0x15de14982768a0f 0x13422bcc507080d) (w 0xce426a457b8672 0x15ec2ac457d8aba 0x15fe1a182768af7 0x12f22c0c469091d)) (q (w 0x12ba2c1c56505ae 0x79a2c2c50105ae 0x10dc2474587825e 0xe9e08b83a68b13) (w 0xb6e16d82df04ed 0x5a216fc2bd04ed 0x60412e458b8232 0x163e046832a8b1b))) (q (q (w 0x164621b84390a9d 0x164e21c843b0a2d 0x165621b843b0a35 0x13ea2bcc3b50af1) (w 0x50c0b5437786ee 0x166619883888b2f 0x10ca2cdc1bf000d 0xa4c195459d83a6)) (q (w 0xed422a459f8516 0x55c0ac847c8b43 0x169611382588b47 0xe5a2d3c2010229) (w 0x67413645a985c2 0x16b617583968b57 0x12a22d7c4970ac1 0x9be253826f094a)))) (q (q (q (w 0xd8c1af82dd04ed 0xe52252c393072e 0xd1413b836305b2 0x9da253c4a5068e) (w 0x9aa254c36306be 0x16c6123848102ba 0x15fa2d3c2030b4d 0x1405f457f867a)) (q (w 0xb6413b40bf8182 0x16ce1be84f68183 0x14522dac4390aad 0x61c13545b78876) (w 0x7b22ddc2470b73 0x10e42a645bd824a 0x16fe0c381148a9b 0x9aa2e0c45708dd))) (q (q (w 0x10e429345c3848e 0x171e21c84f88b8b 0x16fa2e4c43b09e1 0x55410d45bf8316) (w 0x144a2e5c23104ce 0x10ec28c45cd8876 0x174624885048b9f 0x15ca2e9c49d09e9)) (q (w 0x13ea2eac54b05c2 0x126c29b45d78936 0x126c28c45d9893a 0x4542df85c28bb7) (w 0x177615683948b87 0x91c2efc19704d5 0xc4406880808bc3 0x11a429640d183aa))))) (q (q (q (q (w 0x18c06841d588ca 0x3461bd84f880c7 0x178e113822509d9 0x19418880c70101) (w 0x140c1ce84fe818f 0x72e0e58080873b 0xc9a2f2c49b0ab1 0x15722f3c33d05fa)) (q (w 0x86a2f4c4990936 0x79a2f5c22f0362 0x8422f6c0870372 0x81a108c2290286) (w 0x114a2f7c10f0226 0x6bc10745f18666 0xb40198056835f 0x17ce1da8400805b))) (q (q (w 0x17d608781130409 0x11aa0d1c1350345 0x4f414d45f787a6 0x71c0e7821c8bf3) (w 0x11c61e984708bf7 0x114a2fec1f303b9 0x4640b745ff83e6 0x180e0f8825c8c03)) (q (w 0x11ea0edc11903b5 0x604203460587aa 0x7c427a4607876a 0x182e18684308c13) (w 0x99a306c11902d9 0x10441f2460f83f6 0x1846111825a8823 0xe42309c30f0901)))) (q (q (q (w 0x8d423f461585c2 0x14340bf84c08c2f 0x186e19984548c33 0x18760b381810c31) (w 0x114230cc5070c31 0xcec13b4451884e 0x187e196832704fa 0x188619f827d0655)) (q (w 0x4aa311c3d30809 0x8a427045878b0e 0x4c00b832c89c3 0x189e18582768c4b) (w 0x18a600780170595 0x9da315c0170655 0xcb2316c33b067e 0x43c104462f850a))) (q (q (w 0x18ce18382768c63 0x6a2109c1ad0425 0x5aa0d4c1ab021e 0xed420141ab8092) (w 0x30616e80c08c6b 0x7b231bc12f0255 0xb2419146398b0e 0x73c135463b872e)) (q (w 0x44c0d3863d84da 0xfd41d0463f8222 0x75c219464187f2 0xe4a322c4770c87) (w 0x81a323c327060e 0x19261358269026a 0x7b2175c2eb04ed 0xacc1c9464b8376)))))) (q (q (q (q (q (w 0x9d41a4864d872e 0xb1c2ee464f84e2 0x101a152c3f3054a 0x6ec11042c7876a) (w 0x19460fd82688bbb 0x432329c231043d 0x56c134410d84de 0xb54163426f84da)) (q (w 0xe5414983928cab 0x1966186847a8caf 0xfb425b817f0a11 0x8413b46198c32) (w 0x1254251853e8043 0xdc413a83728cb7 0xdce16b838886e3 0x107a2c7c57f0b1d))) (q (q (w 0x6ec212465d861e 0x41417383948cbf 0x198e21a848e8cc3 0x19960e6841b0861) (w 0xbd2333c49d04b1 0x9cc1c8839301f6 0xae41f3466984ea 0x19ae250848e87cf)) (q (w 0xc4e190831f0625 0xf0a336c2d10585 0x9a2337c45907a6 0xd1413b467181ea) (w 0xb941754673868e 0xbae14f83c685cb 0x19d60e681d70435 0x19de1da833908a9)))) (q (q (q (w 0x108233cc2830659 0x6b4211467b8376 0xfc01e467d884e 0x1a060a785dc8cff) (w 0x4aa341c3550709 0x9241344685825a 0x1a260ff81ea8d0f 0x8cc338468b823a)) (q (w 0x1a3e22e848e8d1b 0x129a348c0190151 0x116c24746938206 0x1a5e06e83848d2b) (w 0x1a661918015064d 0x100234dc13d04d9 0x7cc22a469d859a 0x1a6414483228d3f))) (q (q (w 0x1a8e0e684328d43 0x79c352c0130255 0x44435246a783ca 0x792352c1e503ce) (w 0xb441c146a983f6 0x1a7634e83908d57 0x1092356c0b5069d 0x113a351c41f0d46)) (q (w 0x113e1da84370932 0x1abe23480b706a1 0x11ea358c33b0d41 0xc2c1cb46b386be) (w 0x4f413346b5872a 0xa0e14183228d6f 0x72a333c1f50ccd 0xc3c322406780ce))))) (q (q (q (q (w 0x179e04485e68397 0x1a2a30cc2550c31 0x127c1b946458116 0x84622e821086e7) (w 0xd32334c3610cd1 0x127c200468b88b6 0x19de24d86768d73 0x1042332c3090cc9)) (q (w 0xde43364411856a 0x15e624c85788cdb 0x162233bc4370ced 0x119424746bb88b6) (w 0x1afe14f834c8d7b 0x1b0618080730841 0x18e2361c03702a5 0x2f2362c00300da))) (q (q (w 0x1b2610e86c7806e 0x1b2e10e815702a5 0x89c12d46cd8442 0x1976183865c8d9f) (w 0x1b4621083090849 0x962369c29f0cdd 0x5841f246d583ea 0x1ace35986d788fe)) (q (w 0x9aa337c39b0cdd 0x1b418046d9848a 0x1b761cd84248db7 0xd9417380fb0729) (w 0x1b8621d848e8dbf 0x1b72371c2f70845 0x120236ec1ad05ee 0x119c24746e5846a)))) (q (q (q (w 0x1ba622c848e8dcf 0x1772375c12d03c9 0xcb2365c1bb0d96 0xa1c19646ed85fe) (w 0x1a2e14f868a8ddf 0x1002378c0b7069d 0x1184331440187a2 0x1006200847a8de7)) (q (w 0x113a37ac3eb0d41 0x117c24746f78852 0x1bee22b86628df3 0xb0237ec463091d) (w 0x56c0d342c1853e 0x199a37fc26d04d2 0x8c41354667845a 0x1b5c23d4701832e))) (q (q (w 0x1c0e17b83268daf 0x1202362c0730d89 0x75c218470583ae 0x1c260fe86708e0f) (w 0xcb2385c2790659 0x1c1c240470d8022 0xdac13b470788f6 0xbdc1a6470f86d2)) (q (w 0x1a2608f86888e23 0x1966383830b0cb1 0xc0a389c42908d5 0x1c56195832300da) (w 0x9aa38bc2f7069d 0x7e40f347198342 0x10ac17d841e8e37 0x1c7e047832a8e3b))))))) (q (q (q (q (q (q (w 0x6cc390c42d0841 0x1c9606e83888e47 0x162393c2410229 0x9fc19142b18562) (w 0x17de21485f68e53 0x113a033c067015d 0xb441c440af884e 0x88411e81528e57)) (q (w 0x1cbe11a821e8e5b 0x1a96219859d0d49 0x19da398c28104ed 0x2ec10f473383e6) (w 0x1c39bc14f0e6b 0x1cee17283948e73 0x9a405880630165 0x1cec19d839280c7))) (q (q (w 0x9cc14587148e7b 0x9cc13f87148e7f 0x1d0e0dd81e48e83 0x9b23a2c29f0585) (w 0xb441c347478342 0x1d2e140832a8e93 0x7123a6c3db08f5 0x1d3e0f681eb038e)) (q (w 0x15de18582b30aed 0x1d461ec823d0901 0x86c10f806f0385 0xe8e1f883a28387) (w 0x2c23a9c1b903d9 0xf7c2404755803a 0x6ec0a4821a8eaf 0xb441e986b88eb3)))) (q (q (q (w 0x1d6e0dd821c8d73 0x107a3aec3dd08f9 0x8c413346c18d82 0x1d860dd86a68ebf) (w 0x8723b1c3d908f9 0xf5c383476583ae 0x9f438a470784ee 0x115c389476784e6)) (q (w 0x1e603c80748e27 0xdba2e0c4290b81 0x3e4134476984e6 0x1db615686268ed7) (w 0x9a413581950b4d 0x1c0c1a7476f846a 0xbfc04883268e07 0x1dce0ce81148ee3))) (q (q (w 0x18ca3bac1bf0441 0xc141814633855a 0x1c403486788eef 0x1de613a83e48cf3) (w 0x123a18ac2f90629 0x166c10e477b8b22 0x1c1e25487068efb 0x11f23bfc42d08fd)) (q (w 0x65c3b94781885a 0x1e160ae847c8f07 0xcaa3c3c419079d 0xdc00347898682) (w 0x1e3619c83888f17 0x11c23c7c22d0a41 0x60412d447188b2 0xd941b082768f23))))) (q (q (q (q (w 0x12023cac3910f27 0x1e3c26e479786be 0x107a3c7c36506c6 0x1b3a3ccc30d060a) (w 0xc1436d479b82fe 0x1e760db821a8db7 0x9b23cfc2e30729 0x9a23d0c19b0406)) (q (w 0x1e9612087a38402 0x8723d3c1950db1 0x90413441bf837e 0x1c9e12287268f53) (w 0x19606c806501b5 0x1eae10f806f0435 0x84218ac43f0629 0xa7c1a8443f816e))) (q (q (w 0x1ebe07384d88f5b 0x16323d8c11702d9 0xcaa3d9c4f503ea 0x7340e047b58eee) (w 0xa223dbc425083e 0x1ee61968327051a 0xcaa092c12503d5 0x1eee142862f060a)) (q (w 0x44409781c503cd 0xdba3a7c74f0256 0x1ef623f847d0572 0x5b23dfc1970ebd) (w 0x50c106416d8092 0x1cb6396821c8f83 0x1f0e1cb83610181 0x4522fec0850bf9)))) (q (q (q (w 0x124c347416582ca 0x1f1e02484ae8f8b 0xb5420347c989ee 0x1f3624f872a8f97) (w 0x10c23e7c3070605 0x16723e8c47d061e 0x86a2cec4210da2 0x1f443a847d3839e)) (q (w 0x70a3e8c23d07b2 0xc1c18047d5847a 0x184e30984308faf 0xf9200dc01b0155) (w 0x11f40a982b907de 0x1f4a2d1c5a308fe 0x4bc0bb47d3838e 0x184c2174177826a))) (q (q (w 0xb4c16b8548885f 0xd5c1ac84ec8c27 0x1f6633b853c89db 0x36a3edc6410841) (w 0x1f761b28395056e 0x7b23efc2ff0f71 0xbf413b41238246 0x13b627683848fc3)) (q (w 0x1f8e1f483eb0741 0x1f961c9864d06e9 0xf923f3c22f04d1 0x11f40a687e98572) (w 0x109c37147eb88fe 0x1fb611f821c8dc7 0x1fbe138827306e9 0x1fa423f47f18cae)))))) (q (q (q (q (q (w 0x1a6404a47e988fa 0x12c00347f3864e 0xbb413b47f5809e 0xb341cb47f785ce) (w 0x13fa3fcc40701ba 0x14400346e98dd2 0x116c28247fb809a 0x18d23ffc4a90ffb)) (q (w 0x67c08a48018302 0x7c05548038332 0x201e11a8266900b 0x1662404c4610a05) (w 0x1c1430245998936 0xfa427f460587aa 0x1bc623486f08e0b 0xef620983eb0779))) (q (q (w 0x201a405c2e50721 0xf5423e480d833a 0x20463e4816a901f 0x13da177c2ef04ed) (w 0x20561be881387e6 0xc0c38a80030511 0x205e125847e8e2b 0x30a40cc59d03cd)) (q (w 0x1174282481b8072 0x126c2b0481d89e6 0x16bc29b481f8922 0xccc26545af8cb6) (w 0x20860fd826c8cb7 0x1cc0e248238316 0x15ba412c1cd0836 0xa3c3504827853e)))) (q (q (q (w 0x1ac0e2428f8646 0x13da414c1eb03ca 0x19cc2d6482b8caa 0x65c08a482d84e2) (w 0xb8417887c8905f 0x20ce1f884fc9063 0x9a41ac23304d1 0x3c427d40278522)) (q (w 0x127c20340f1895e 0x20de0cd81148523 0x20e61ca833b0181 0x69a41dc62d072d) (w 0x2ca41ec2e50fee 0x574208483f80f6 0x1b6e18e86da8823 0x13d23e7c0710f9d))) (q (q (w 0x3d43d240f181e2 0x1e8607f87a08f4b 0x188a367c4970d9d 0x12442e046238926) (w 0x11c624984708b83 0x48a18ac37b0629 0xa4c39f41238126 0x1cfe24f874886f7)) (q (w 0x20023a4c1130fa1 0x117c2fb47d18932 0x200624886628bef 0x1b52420c49f091d) (w 0x126c1c446d58936 0x2116248848e9087 0x17da39fc3790e7d 0x125c3cd45f78932))))) (q (q (q (q (w 0x200622b88008f37 0x1af2420c3791081 0x3bc36a484786fa 0x2126250858c8dab) (w 0x1d7a425c1d304cd 0x10cc210484d8bde 0x3438644338da2 0x213e2f782668e1b)) (q (w 0x21460fb824304cd 0x7aa429c1f704cd 0x1c42124855801a 0x13ec08284ae90af) (w 0x216e1da856890b3 0x20a242ec3ad0841 0xb542a1485f825a 0xc2419344bb8976))) (q (q (w 0x218e062810890c3 0x872432c0690439 0x8bc08985eb0d86 0x1a409581e290cf) (w 0xf5437241e38006 0x183e0ce860e90d3 0x1702435c08f03cd 0x6ec2ce486d86b6)) (q (w 0x10cc08f83a090df 0x21ce0dd874310e3 0x21d61ee842f0eb9 0x188a43bc3650c59) (w 0x4b43a1487985aa 0xc05e487b8ec2 0x21fe0d8811490fb 0x8bc2f5817104cd)))) (q (q (q (w 0x87c01c80bc82e3 0xd6c23845eb8f56 0x220e1ae873e9103 0x9b4118822f106d) (w 0x8b4238483784d2 0xe8e1d183ce910b 0x221e0ca819b10fd 0x79a444c1bb0435)) (q (w 0x4e0dd87430026 0x1402445c1d30841 0x10bc23e488d8b42 0x19943e7847e911f) (w 0xcb414686268f9f 0x22243a44627864e 0x1a3a4c2310292 0x224e05c88918176))) (q (q (w 0x1de4218489589b2 0x74c3bcc7e9111e 0x16662cc84f8912f 0x215244cc3f50fd1) (w 0x1a41104855801e 0x86403481e69137 0x21b428242198372 0x22762e0850290db)) (q (w 0x223a44fc1830f95 0x12ba450c77902ba 0x2440f348a38306 0x229e0f180bc914b) (w 0x79c0f5811f10fd 0x20de07f88369153 0x11ba455c1b10ef1 0x1a52237c34f0dc6)))))))) (q (q (q (q (q (q (q (w 0x4540fd8873102a 0x8d42828231045e 0x88c2488437113a 0x4541ad811f09fa) (w 0x8cc26c8231045e 0x7ec0f282350a0a 0x1b8e118822f022a 0x140a37bc6f70a01)) (q (w 0x8cc26c822310da 0x1b8e37181bb046a 0x1ba2436c27b09ed 0xfac1f484fd088a) (w 0x12541bb86e309e2 0x1ba611a850509f6 0x1a5244ec3f309fd 0x141427d8377092a))) (q (q (w 0x1b8c2788445046a 0xfc427f46e389fa 0xfc423884fe915b 0x1ba428086e306ba) (w 0x8cc26c822309f6 0x18a371c2350a0a 0x40c1368393026e 0xfe41e5815280c7)) (q (w 0x8e410e413782b2 0x1d963b2867a8dd3 0xf12457c1fb0229 0x150a1e2c4670286) (w 0x118c0d748b1853e 0x22ce11a821a835f 0x13ba45ac23508f9 0x126c24748b787de)))) (q (q (q (w 0x39c07184aa9173 0x22ee05b84d881cf 0x95a45ec24304d1 0x6dc39048bf8302) (w 0x5a60a081689183 0x230e044808d000d 0x2316019802902c9 0x141e30e85070a79)) (q (w 0x222230ec1350349 0x108a463c231028e 0x1ac19348c98376 0x19041e681529197) (w 0x233e0ca826a919b 0x18c2162c27b0589 0x11a41a846318226 0x58c0ae805c91a3))) (q (q (w 0x234e05c821c82c7 0x23563a181ef04ad 0xe5a46bc6111111 0x1b4418048d985c6) (w 0x8a444048db884a 0x220616c86728453 0xe42250c4a104b9 0xd143fb48dd8182)) (q (w 0x45246fc393072a 0xa7c1e248e1848e 0xcde19b838291c7 0x11fa1c1c24311c1) (w 0x4143cf48e58856 0x239e19783908f3f 0x11f2174c2e905dd 0x1552177c1d3039e))))) (q (q (q (q (w 0xf443e84555886a 0x5a608b816891d3 0x792341c6830901 0x237a475c1c9039e) (w 0x7e441f48df8202 0x4541c188ce91db 0x9b40cd838291df 0x52c39a48f184d2)) (q (w 0xc5604183148e6b 0x5aa237c45b08dd 0x1cfc28f48f382fe 0x116422b856c91eb) (w 0x23e6230857491ef 0x184c25b82d10981 0x184e22d88f8896f 0x146a34bc3550d2d))) (q (q (w 0x132228dc4470886 0x1332264c1f103ea 0x131a47cc1f103e6 0x11942b64085810a) (w 0x1ce639c856d88c2 0x163247dc33106e5 0x1cac280458d83e2 0x151e232854691fb)) (q (w 0x15c20d5c17f0355 0x1be428148ff88be 0x13fa480c4ff0df3 0xd5c2824903908e) (w 0x13ac1168572920b 0x24260ea848e920f 0x21f226ec43b09b9 0x184c247487d8002)))) (q (q (q (w 0xaf4032881a8c27 0x242e03d80a89037 0x1d52486c23d0eb1 0x6cc435475583fe) (w 0x12742c6490f83f2 0x234e0dc88d28b1b 0x362488c0b9000d 0x16242ac481b9036)) (q (w 0x155621c85549227 0x22c48ac087000d 0x20ce2228832922f 0x15ba167c2cf066d) (w 0x115219bc45b08ca 0x246625181f10662 0x145248dc45b0ae5 0x111428b491d83e2))) (q (q (w 0x1cfa28bc51b0a9e 0x119427f435986b2 0x153e21b84fc8a37 0x87248fc0e909c5) (w 0x248621288db00e2 0x123a491c0470595 0x55408a49258b9a 0x24a622084f0924f)) (q (w 0x1dcc3bc492b8a06 0x91c43a4773846a 0x24be22f856e925b 0x1fa2498c595091d) (w 0x1402499c1130486 0x105c19448a39146 0x24d60eb84208653 0x14ca49bc45d0a59)))))) (q (q (q (q (q (w 0x123a22cc46708b2 0x10ec2904939866e 0x24f62aa848e9277 0x19e047806710d5) (w 0x24fe0888113034d 0x12ba3a3c0ff0e8d 0x188c28047af8f5e 0x220c2a049418a0a)) (q (w 0x23c2a9855709ca 0x250e0bc85969107 0x15ca4a2c81d091d 0x20cc27849478d1e) (w 0x252623484f29067 0x118e231845d0ae9 0x118c29984570a61 0x145421d88b888c7))) (q (q (w 0x12bc47d84f89297 0x162427e48fb8a02 0x253e2f48949129b 0x13cc26c88bb0421) (w 0x8c4467421189fe 0x254e0cb826692a3 0x14c623084690a61 0x132a077c0ef098d)) (q (w 0x10ec28f44cb88d2 0x131c07184d88a3f 0x99c0d0810881c7 0xce4267495584d2) (w 0x1eb623287ac92af 0x12aa47ec8fd09ed 0xe1c4ab82d30672 0x3b425644ab870a)))) (q (q (q (w 0x135a073c0e7098a 0x3e413644ad8672 0x255c168857c898b 0x15f61c08385070e) (w 0x12bc076c0ed098d 0x256e0fd85aa92b3 0x15422a0c4390a81 0x171421c84e5087e)) (q (w 0x10e42a9443f8b6a 0x257639f853c89cb 0x1daa49bc459126d 0xfdc2c8476b8492) (w 0x197c1e686ca92bf 0x1436280690eea 0x14c424746cb812e 0x24b6089892c8eeb))) (q (q (w 0xfac3b087e310dd 0x258611887588ec3 0x15d24b1c00d0c95 0x1a9a2bac8f7125e) (w 0x219c3bc48f7910e 0x2552497c23510fe 0x219c3028269018a 0x21fc10e811503ee)) (q (w 0x15ba302c235125a 0x123c22cc459126e 0x14ac2338562925b 0x7ac1d8832c926f) (w 0xb5e16b86228763 0x9a4133819b0211 0x426087811104a2 0x211a128c3570e7d))))) (q (q (q (q (w 0xab401e4955886e 0x259e0fb88ae92cb 0x4260cd84c50211 0x14aa262c0f90f4d) (w 0x21c435447a7886e 0xeb41d048718222 0x79c325886f12d3 0x24c003496b8376)) (q (w 0x10dc2b3496d8122 0x131408a4435886a 0x14cc0a1856e92df 0x25ce1f4857492e3) (w 0x1d7a433c1b110cd 0x123a443c87f110e 0x254a4bac575086a 0x31443e4953848e))) (q (q (w 0x18140fd880c92ef 0xeac38e834a8c0b 0x2036193832d051a 0x1d8a3c2c7850fd1) (w 0x11a42924763848e 0x25ee234852e92f3 0xc9c196828d0695 0x1a9c0968266851b)) (q (w 0x10bc3b1497d83ca 0x10c2217c24707b2 0xf92430c60b10c2 0x196423f82af048e) (w 0x25fe18f860b0596 0x1b140fd8013000d 0xf34391865f022a 0x87401b83fd12c2)))) (q (q (q (w 0x260611a88890376 0x1b941358977000d 0x2184313847e92ef 0x21860cd88f68c4f) (w 0x79c0f5812d10fd 0x24141c248f7900e 0x9a408487269307 0x7dc0fd896e8213)) (q (w 0x26161b984ae92df 0x4224c1c3391305 0x38c07684af12de 0xe0404d898301ba) (w 0x1a9c0d981148213 0x13dc168878c92df 0x1e361f5850107ee 0x1a1e06e868701c5))) (q (q (w 0x261e084809b0f1a 0x38c07684c5095d 0x7ec08a878d01db 0x1e3604d898703ee) (w 0x24224c3c6630a05 0x1f3427b498987d2 0x7541f988fc8f9b 0x10dc4c483390b12)) (q (w 0x26c343878d09fa 0xf7434146878212 0x19dc2804683848e 0x3b408a83390d06) (w 0x7bc0fb81fb022a 0x13f4084809b0d0e 0x1a43c541098f1a 0x1b8c10e821b03ce))))))) (q (q (q (q (q (q (w 0x38a341c1bb0026 0x26c4c180dd106a 0x1f3428046878212 0x2004281876107ee) (w 0x42428281fb02ce 0x26c07686870672 0x1a1c0fd81f7022a 0x1d641d0886e81db)) (q (w 0x8c407688010a06 0x1a1c0fb81fb022a 0x2282076c1090a0a 0x8d440383f110ce) (w 0x42407686830c0a 0x1a1e0b383810136 0x22cc10e814f114d 0x6540cd8887125e))) (q (q (w 0x201c1b984af0ed6 0x140411a826901ba 0x42407686830c0a 0x1a1c0b383810136) (w 0x1a5c13543738672 0x222409b81550dca 0x9aa09bc235118e 0xb4409b88a10e4a)) (q (w 0xfdc1f584f70a02 0x25da09bc749046a 0x8740aa815900e2 0x6ec46388890cbe) (w 0x10dc37c8605846a 0x13fc09b84fd0742 0x7ec08a83390e92 0x424076837303ee)))) (q (q (q (w 0x4260c1859681db 0x162209bc15d034d 0x4c4033418388ba 0x23c19381eb05f6) (w 0x140416b84ae80cf 0x1c9c0bc87830336 0x3d43d2867104da 0x7ac08f8114834f)) (q (w 0x131a16bc08f121e 0x13fc28280ed034e 0x11c428041a787e2 0x19c61fb84f686e7) (w 0x13fc45d88d1053e 0x69c26c835d07e2 0x14120d3c4f30a0a 0x13f41aec4f30306))) (q (q (w 0x131a0d3c1a70d0f 0x69e07681a703fa 0x3b41248709098d 0x3b42634697834e) (w 0x1be61c0894e8dc7 0x2094123878504cd 0x23c43582d70762 0x16641f583f103fa)) (q (w 0xfdc28084f705a2 0xfc40ea898707d6 0x13e216bc6e3034e 0x210c197833100ce) (w 0x12bc4b784f705a6 0x7f43a3895307da 0x1a5c0d381670df2 0x1dd2033c2d70dc6))))) (q (q (q (q (w 0x19e16b8067086a 0x19a169c0ff11e1 0x1b8c0fe82d30f5e 0x10ca033c1a70d2e) (w 0x6ec3a18867075a 0x78c36341a787e2 0x1efc43f88b3043a 0x1bec28241e3846a)) (q (w 0x131c0fe86830a06 0xb4e1c0806701da 0x78a16bc1fd106d 0xec640383eb033a) (w 0x24fc11a83f11141 0xb4c34683b1100e 0x7f41c0868305ae 0x59c03380ed098e))) (q (q (w 0x1a5e22f84fe8b33 0x5542f5848f0746 0x8d42818115026e 0x23c47b46e3927e) (w 0x10f4371810f11f6 0x1ebc1d8859909fa 0xb5c16988070d1a 0x131c0fe86830a06)) (q (w 0xe040b380ed00ce 0xf8415a816280cf 0x9142ef40ed87c6 0xb4e0b3850682c7) (w 0xb02162c37f0589 0x44c21742c186fa 0xbae23282ea85af 0x17c21bfc06b10c9)))) (q (q (q (w 0x80c03143b18872 0xf860d8876480c7 0x2462217c4990c69 0x126c16745078876) (w 0x119e23387c0859f 0x21d22ccc35f0d65 0x10ec2fe45df8226 0x17f639c85308be3)) (q (w 0x1152229c49b08a5 0x4444394635886e 0xb3e1bc82ce8d07 0x16621bcc37d0f59) (w 0x7dc0b8437d8856 0x166624e860282e3 0x1ace3af81550ca5 0x1ed2371c4350c25))) (q (q (w 0x45237cc70d0022 0x24fc42946fb82b2 0x10e425c47098486 0x1c962a080490973) (w 0x10e42a881090aa5 0x4262e287250972 0x22f22a9c19b1041 0x2dc27445c583ee)) (q (w 0x201a392c6e7041e 0xf44217473983f6 0x115c2824747911e 0x115e2818555091e) (w 0x13f23acc06709f5 0x1a54282476590da 0x1d1c280476b8b8e 0x8d40b387091146)))))) (q (q (q (q (q (w 0x4141f884fd07d2 0x13ca3a3c06709f6 0x1dac48087470dfa 0x7bc1d846fd8a06) (w 0x168c0a984270b96 0x6ec444821d006e 0x13e44848167046a 0x19c27d8103098e)) (q (w 0x14021d8c76b0dfa 0xfcc27e88a31056 0x12bc1d883f107d2 0xec603384fb020a) (w 0x1bec0ac87730e71 0x172e11a888f0e5e 0x7b237ec6e70a51 0x2f4034860512d2))) (q (q (w 0x222410e803702a6 0x42239cc2350376 0x1ce41f5874787ee 0x15541f880fd020a) (w 0x1dac1d885910a9a 0xb121d8c06702ce 0xf4c44e45558092 0x228c3e5840309ee)) (q (w 0x1f9a3b5c505095e 0x216c30d477383ee 0xe5c35a83488c37 0x194c3d588908693) (w 0x1dd633983968d6b 0xd161c983450e75 0x8d42e2885f04d9 0x4541d8845704d2)))) (q (q (q (w 0x115c2e28269048e 0x21fc459478d8762 0x223c45083d90df6 0x1eb4298893c8f5b) (w 0x17143c681fb04d6 0x7ec47083b108ae 0xec422b85c50f1a 0x256c2f081148f1b)) (q (w 0x115c2e2878d0f6b 0xec432844578762 0x22240aa89668ca3 0x1f060fb81148f1b) (w 0x12cc29586550a49 0x1f2c2a547cd8a5e 0x1174410c4c310b6 0xfcc3e68947091e))) (q (q (w 0x1f040ca892d07e2 0x9ac134878d02f2 0x117622b86510762 0x15444af88790a81) (w 0x12e42c883f10b6a 0x4540ca84e50872 0x5e40fb865108ba 0x11761d8826904d6)) (q (w 0x9a413581f7105d 0x11761d8865108ba 0x156a0d3c1a710f5 0x1b9c2b544b98dfa) (w 0x69c49644e58a5e 0x59c22b845d04be 0x16442a987468a83 0x454120843e8aa3))))) (q (q (q (q (w 0xec42a085510483 0x117412f81a702b6 0x1f122a0c16708ae 0x20841f885518b22) (w 0xfcc1d885530f9a 0x97c0d3854107e2 0x5e40b3845708ba 0xec42a987cd128e)) (q (w 0x117412f81a702f2 0xfc42c883f302ce 0xfc44b784570a82 0x59c12f815b0a82) (w 0x259a12fc45d08ae 0x9b449682318462 0x150622e83b104be 0x150408a8245087d))) (q (q (w 0x9b411881fb0c7a 0x150622e83b104be 0x149c32d85a10a55 0x186c26b45278b22) (w 0x149c2c885510aae 0x9b411881fd03de 0xfc422e83b104be 0x1a3c29741fd8a82)) (q (w 0xfc42c881fd0ae6 0x97c13682310a82 0x24b20fec45d0762 0x1174136815b0482) (w 0xec44ad876107d2 0x8c60b3845703fa 0xec44ad87611259 0x115c0fe83e902ce)))) (q (q (q (w 0x4540b1843e8483 0xfa411881f70482 0x7f41d8895b0ec2 0x12e20fec16708ae) (w 0x72c36042318a9a 0x193c3cc82770cae 0xe841fe8693094a 0x1d14296424182ce)) (q (w 0xb5425985250092 0x13942a984b30a4a 0x8d4118824107ee 0xec40fd826900ce) (w 0x1c92118c45703fa 0x6b4124823103aa 0x8d4136812d0d52 0x7f40fd82690446))) (q (q (w 0x1d1c2c8412d8762 0x154c1348235025a 0x4b60fe83b103f6 0x8d4444892704d5) (w 0x4b448482318b8a 0x9061d881fd08ae 0x4541fb81950211 0x171413582410b22)) (q (w 0x115c0fe812d0462 0x171409688e10762 0x1602084c1fd0762 0x5e43e6812d8b22) (w 0xec40fd855304da 0x4241f883f31302 0x9060b381fd08ae 0x5e408a81950f99))))))))) (q (q (q (q (q (q (q (q (w 0x10fe0ca811484bf 0x1714135812d04bd 0xfc41f989810762 0x59c0fe84570212) (w 0x171412088e10482 0x17143da83b103fa 0x24f2084c3b103fa 0xfd4277412d8aea)) (q (w 0x4b6084812d03fb 0x9a2120c3f909dd 0x1ebc27d425f83ee 0x115e1aa85f68763) (w 0x5c621981710e85 0x6ec277864110de 0x123c1fa845888bb 0x1644084845d09de))) (q (q (w 0x42427783f9025a 0x116612285b8825b 0x21bc1f788710d4d 0x11761f483a10376) (w 0x140427e83b50ed5 0xe8443384328973 0x1aec2b044e58376 0x41425c45278ab2)) (q (w 0x11ba25cc0670a4e 0x12e426d850f06b6 0x1a0405d8223016a 0x2294003826d04ce) (w 0x25844b38013034e 0x4b437181bb09ca 0x21bc0dd8170816b 0x2d41fa83a112ea)))) (q (q (q (w 0x1cc38583a8816b 0x20a40e2811703c2 0x16242b241178392 0x69e17a839682e3) (w 0x1f120e2c35d0a55 0x71605a81c50a9e 0x7142b281830a5d 0xd742b44183816a)) (q (w 0x12ca05ac0b50306 0x14941da819b0f96 0x60e0bc852b022a 0x1a0e2c6630abd) (w 0x24c0488115118e 0xfe44b5887110ce 0x25020e4c3f10376 0x228c25784f705aa))) (q (q (w 0xfc41fb835b89fe 0x13bc03384fb020a 0xfe41aec501016a 0x19c0e243a9816a) (w 0xc7c32681a6838b 0x4e445483b304fe 0x9b40ad86ff023e 0x154c08a41a784d2)) (q (w 0x9b40ad81c5034e 0x15d41d48269045e 0x2d41f883a507ee 0x261a0d3c4ef025a) (w 0x69e0d381c588c6 0xfdc277835b0a01 0x4521adc0b507e2 0x7dc1d4835b12a2))))) (q (q (q (q (w 0x191a0d3c1a703f6 0xb9e17387f70c5a 0x14120d3c1a70389 0x13bc1f881c58422) (w 0x141410884ee8753 0x69c0e483a888c7 0x2d41fc80b5025a 0x1c9c12f8114825b)) (q (w 0x97e3948276834f 0xd6c2a984c5034d 0x2d41fc812d06ba 0x10d44b9848e816b) (w 0x7dc3d4412d816a 0x2d41f5812c834f 0xd6e2a7892c825b 0xd6a1aec65d0d45))) (q (q (w 0x4b405a845d07d2 0x13ba05ac0b507d6 0x1f3c31341098212 0xf7c37d88b303be) (w 0x223c450810f0ebe 0x8d443385cb0ef2 0x13dc1da889e825b 0xd6e28084fd095e)) (q (w 0x142c28486550961 0x994430835b0a1a 0x42409683f302f2 0x214c45743a9816a) (w 0x4b416b83a9100e 0xb5e05a82350212 0x1dcc13481fb0f59 0x2d411a82d704d6)))) (q (q (q (w 0xea6302815285af 0x87401b83f30742 0xb5c0dd88891302 0x78a16bc0b5046a) (w 0x219c0fb8869018a 0x45443f85c50dd2 0x78e11a860f0bbe 0xe8410e80370751)) (q (w 0x78c1f481bb1112 0x78e05a823505ae 0xfd416bc4351201 0x45222ec1e30753) (w 0x1c840ba81450d52 0xfd40dd88890742 0x2d411a81e308ba 0xb26164839083c7))) (q (q (w 0x10c4184835f0646 0x1d9c254445d8c16 0xff422e847f071a 0x12c637586a688df) (w 0x78c259c54f1211 0x131621b85808973 0x14aa26dc5290ab2 0xfcc1ad450988d2)) (q (w 0x19c25984db020a 0x14ba26dc1e309de 0x9b413785810306 0x136c2e284b907e6) (w 0x12ba0c1c1e3016a 0x37e26384d901be 0xd6a0c1c54f0305 0x171413584ef087e)))))) (q (q (q (q (q (w 0x60c0fd84b907e6 0x7ec47080b509b6 0x2d426d85c50306 0x9be4c284fa8307) (w 0x9b221fc3f503a9 0x1cac2a244db8316 0x208c08a450b87f6 0xfd425c450d8b76)) (q (w 0xfa425941838306 0x13ba0c1c1e30306 0x7ec11841e38eb2 0x8d413582691142) (w 0x4b408444b38b8a 0x2d40c183f10e72 0x5aa084c1e301fa 0x41425cc7c91146))) (q (q (w 0xfdc27984ff0286 0x60c1f8810909de 0x91c467410983c6 0x143e2a988ee83c7) (w 0x13cc27f81430971 0xfc408484b309de 0x12ce05a818307ee 0xe5413584110901)) (q (w 0x12ca208c3670492 0x2d408485c50a1e 0x60c1f5818307f2 0x60e0dc88a48213) (w 0x22921d3c39b074d 0xc3414644b3837a 0x1dc40de80910846 0x1644309428d85fe)))) (q (q (q (w 0x12e60fa8848861b 0x4aa287c0ef09e9 0x5d433a41318262 0x1f6c43784330e86) (w 0x10ca0bac1bb0c82 0x6ec34083a107c2 0x6ec2c3864a87c3 0xc340ba86cb0a4f)) (q (w 0x14ae0fa8676861b 0xc362c8830d1289 0x1c1f080bb09d9 0x15ec35d84ac89db) (w 0x1b8c287828d09da 0xc3618681090702 0x2512256c2270da9 0x12b42684541861a))) (q (q (w 0x1e9c21b85690a72 0xc3618681090a82 0x21c2f686370ea5 0x136405d83e0895b) (w 0x134627a80e9000e 0xfcc441833109d9 0xf8405d88db0742 0x12b404784d1000e)) (q (w 0x1b8c0dd81750a4e 0xc36343830d0212 0x1d4a276c5890a71 0x236a2a0c1b90b0e) (w 0x1546340854d8742 0x155e0f381ef0c69 0x8fc39a88d3000d 0x46c0bb87428abf))))) (q (q (q (q (w 0x8e411e8031022a 0x6ec0a588890442 0x15460dd855082ef 0x1c39b81470ef1) (w 0x8740dc81b10376 0x13d20d8c23f043e 0x142a845758212 0x161e0fa84c68aa3)) (q (w 0x15d427785a19092 0x140a2dac1090a1e 0x51c45545b98de6 0x154410f821d029e) (w 0x23c0c08611061a 0x16ee27785750b6a 0x184410f814f1201 0x149c21a84ef0302))) (q (q (w 0x1a2ddc5750b76 0x18442e5c21d0372 0x15d42dd84ef0302 0x60446b85b88b77) (w 0x16ec2ba84ef006e 0x17b60dd88da8b73 0x6e410c816903c9 0x17f20b4c181017a)) (q (w 0x123c0f781690172 0x149c21a84ef1092 0x13bc0c08611122a 0x16d42ba85bb0b72) (w 0xc340d884d882d3 0x22542ba816901d2 0x14042ba816901d2 0x6c622f856a82d3)))) (q (q (q (w 0x86629c84c50a45 0x25e22bac9490b11 0x75420382d107e6 0xed421b81810cd6) (w 0x123c22584068b6b 0x16d427e44078302 0x5a427781090432 0x1dc07980a88433)) (q (w 0x1a14098805a8153 0xcc419384f88263 0x1314297444b865e 0x5a610c856502d2) (w 0x15b210cc52b0995 0x6ec1d444c587ea 0x25321d4c14b0442 0xea60b483a9087e))) (q (q (w 0x132e16883fb0a89 0x14ae0bb84351171 0x3cc144859f00b9 0x5e40c284bd07f6) (w 0x123c226825d017e 0x15ec27c808f0656 0x132c421832f0662 0x42429584ed0b12)) (q (w 0xac0b4830d0702 0x108a0c2c3a90062 0x5dc262425d85f6 0x5a40c2843f0753) (w 0x28c03a4185861a 0xbfc3b884b3051a 0x2442478435037a 0x61400383810ef6))))))) (q (q (q (q (q (q (w 0x5340dc8220889b 0x46e08d81148967 0x12f632f806d0ea6 0x1ba41d0823d0ada) (w 0x132e0dc84b30b96 0x862276c4690a45 0x6f42768557010e 0x13e419883b50a62)) (q (w 0x8f408d42198996 0x6e42e587530dd2 0x159a08dc43f0122 0x158c11e845f097a) (w 0x12cc2e586e90742 0xfd449b445f8372 0x1c08d821908be 0x5a41868109089a))) (q (q (w 0x112c285411b830a 0x46c003807100d2 0x8660b481850b12 0x1c426286410cbd) (w 0x7b41d384248897 0x142424483b50a62 0x1bc03480710896 0x61408d8219000e)) (q (w 0x3a426c411b82d2 0x8662af818589ea 0x10fa1d3c9110309 0x42408d894d0432) (w 0x25ea08dc169061a 0x112c4bd42198752 0x16210cc219000e 0x46c0b843a9803e)))) (q (q (q (w 0x15c41fa81b082e3 0x25ec0a582210376 0x15ac25e88fe8363 0x12cc11c823d0742) (w 0x6c44bd80070b96 0x46c0b4830d02e2 0x6c410c81708363 0x46e08d8169061a)) (q (w 0x10920b4c28b0511 0x15b20b8c1bd0d8a 0xfa429d41b187d2 0x23c36a84d28433) (w 0x1ff41f4872d0aa2 0x87429382230432 0x46c08481bb07de 0xfa40ea421988ca))) (q (q (w 0x46c0d882190236 0xf8400341b1929a 0xedc010829a8433 0xc361f4811a8043) (w 0xb5e08d83e905ad 0x21ea1f0c3ef0c71 0xedc01084130346 0x134a010c2bd04ee)) (q (w 0xce42bd895712aa 0xc8401082cd0712 0xf8408a808f0db6 0x5dc11e847507da) (w 0x222433a81cb0866 0x1c01c802b006e 0x19ec36880710602 0xe0408481bb0cbe))))) (q (q (q (q (w 0xe8416b81b10236 0x215a010c54f1212 0xc34010406f80de 0x61405d83a68043) (w 0x12b43f684d08347 0x6c60c2850f0376 0x10dc0d88949091d 0xb5c010810909fa)) (q (w 0x13f40d185748363 0xfbc01081090362 0x3f420840218236 0x6c61e987d08347) (w 0x140216bc86f0025 0x121c446430d8b42 0x9143ee4339891a 0x3f40d3811500fe))) (q (q (w 0x1cc203fc27506ee 0x18b434c832b05f6 0x7bc19c41a786ee 0xcbc27e81eb83d6) (w 0x34404982850656 0x1c8c4708480848b 0x1fc1578633038a 0xc122811d0c52)) (q (w 0x1e2416c862f0742 0x9c41bb84ef050a 0x1fe0688093034e 0xa14195832f03d5) (w 0xc320f5c0d10126 0x7ac31482a501ba 0x4277807f09ea 0x1e240d382d909fa)))) (q (q (q (w 0x344049828506ee 0x3f4104407f87f6 0x12a408e839510fa 0x192c09187210e5a) (w 0x1fc00981bb05ae 0x1e2431083a10002 0xc3178303050a 0x16cc3dd83770182)) (q (w 0x1be203fc0d10126 0x205403f41a78006 0x7ae1f685b280ff 0xfdc2d9407f80fe) (w 0x59203fc07f048b 0xec4be826503f6 0x4ec02d4165805e 0x79431882090c3a))) (q (q (w 0xbc0b281070262 0x7ec462405b806a 0x134083897d04ca 0xd9c239805b0596) (w 0x1c8c25283910396 0x1c2d9808f06ee 0x1a9403f80d10122 0x1b4436d83210182)) (q (w 0x16cc1bb8421084a 0x4fa02dc3a101a2 0xf7c217811502f2 0x13415e802507a2) (w 0xee415082cb0052 0xe4419f831f0c5a 0x9638e83770182 0x122c27988bb06a5)))))) (q (q (q (q (q (w 0xa7449185968053 0x13cc27788a30052 0xfec1f9810509fe 0x30425283770b66) (w 0x13d2014c5b306ee 0x37417b80290972 0x18b413e84a50646 0xd9c1b184c70952)) (q (w 0x7840ef802506aa 0x13bc38e87230376 0xfcc1fd83a100b6 0x1c2d984fd011e) (w 0x344280807f0122 0x10ac12e402586ee 0xcec36d86a28053 0xddc17d88dc8263))) (q (q (w 0xc8c1648376827f 0x16cc1bb8131027e 0xe8209fc02501a2 0x4fe09f8165902a) (w 0x13bc1bb80fd0421 0x3740dd87b303bf 0xfec1cb84ef00b6 0x23c2638501090e)) (q (w 0xfcc01281310a0a 0xddc09f865d0182 0x960b280d10b66 0x108c02dc32f015d) (w 0x2be0de82ff0ee2 0x13fc27988a30b2d 0x134293813189de 0xc6c16583fb008e)))) (q (q (q (w 0x188417d82770542 0x1404057800706ee 0x1fc068802509fa 0xddc2548390815f) (w 0xfec2938462827f 0x2bc09f879500fe 0x34401283770c42 0x107c02d8326815f)) (q (w 0x13f428083f3015e 0x187a02dc0d1004a 0x2be16c80c105f6 0x94057816500b5) (w 0x1092012c37701a2 0x16ca02dc1bd05fe 0x1bdc2814025804a 0x6c427a40af89fa))) (q (q (w 0x5961fd874e827f 0xf7c08a81fb022d 0x150423d847f0c3e 0x1c2422e86390d8a) (w 0x1fc246879f07f6 0x24431084a9004a 0xed41bb80d10b66 0x196208bc4fd0a02)) (q (w 0x13bc362832711d2 0x188425484fd07f6 0x7861bb85b30122 0x79631087e10c3d) (w 0x9408b81e109e9 0x1fc00380d10a02 0x15040ef813e822f 0xfec27e807f09de))))) (q (q (q (q (w 0x2440f282d9072a 0x2ba09fc3770b66 0x4fc28241df865e 0x71209fc50101a2) (w 0xd941fd84ef0a82 0xddc0f284ff027e 0x344048807f0b66 0x205403f8007022e)) (q (w 0xeec011829a822f 0x41c39781308047 0x5940a8897f008e 0x3f40968709017e) (w 0x37425c84f50f3e 0x131c06083df072a 0xd0419d862d0cb2 0x45c002802500fe))) (q (q (w 0x16cc1fd84ef0a02 0x11ea03fc37701a2 0x11bc22e824707ca 0xddc1fd80250e12) (w 0xb3417182d90af2 0x13f403f84a50722 0x3442d983fb0a02 0xcfc3b3407f86ee)) (q (w 0x41c254807e820f 0xddc01280d10b66 0x141401281de80ff 0x121c34e411780fe) (w 0x45c1e983b506ee 0x140403f850509fa 0x115c282411789fe 0x140c280807f022e)))) (q (q (q (w 0x16cc1f984ff004a 0x1bb2012c5b307da 0x1fe1d2800712da 0x962d983f70049) (w 0x45e31682b50cb1 0x13c2096c10309e9 0x17fc2634025804a 0x121c30a832f0682)) (q (w 0x16cc0688377091a 0x4c62818429004a 0x4c41fb88e7015d 0x13f2057c5b306ee) (w 0xfdc098c3d30be6 0x2bc16682e10a02 0x16cc1bb848709fe 0x131a057c505102a))) (q (q (w 0xddc0f981f1025a 0xfb419c412d804a 0xcbc09683f709fa 0xddc2d98391072a) (w 0x121c22886d6827f 0x18b4252812d091a 0x13f41da80af05b2 0xb8428080d107ee)) (q (w 0x5462d98377027e 0xe4419d833f0e0d 0x121c200416586ee 0x140412284fd076a) (w 0x594166837705c2 0x3442d980af02a2 0x91427e83b508a2 0x14042468487025a)))))))) (q (q (q (q (q (q (q (w 0x59408b84a505c2 0xddc05780d102a2 0x21427c40af8b66 0xa0c0988504810b) (w 0x18b417d837d0263 0xb8416c80c10a02 0x121c27f813f059a 0x2bc06885b306ee)) (q (w 0x1402057c5b307e6 0xd5427f81eb0bee 0x41c25485050a06 0xddc05780d10b66) (w 0x100a083c5b307e6 0x6c427a81051146 0xf4c1da8377090e 0x1a7c263413f8a02))) (q (q (w 0x4fc1cb832f0682 0x3441bb848d090e 0x4fe28083b5004a 0x1294041812d03b9) (w 0x1414254833f0c42 0x13f42778119027e 0x12340f583f707f6 0x942d980af06ee)) (q (w 0x4c2012c4ff01a2 0x304252850105f6 0xb341c7838b05c2 0xddc24384ff004a) (w 0x34408385b3015e 0xc92012c5b307e6 0x221429940838502 0x2be26f852d0a5e)))) (q (q (q (w 0xc8a068c62d0949 0x88c12b41078516 0x4c61bd84a8825b 0x1b8209fc43b0a39) (w 0x942474151804a 0x6c647c851282cb 0x15ca0e2c43b1089 0xcaa0eec4990922)) (q (w 0x14020efc011001a 0x78627f84d90452 0xde20f2c4c904b1 0x240c27b41eb9176) (w 0x7ee21d884683e7 0x1512108c54f03e5 0x11144234229886e 0x91e4ac84fa848b))) (q (q (w 0x125c26781f50b49 0x150c2a585350682 0x133c07084e283eb 0x14d41a0833f0f26) (w 0x71428a425d8a86 0x1f120e2c0250a96 0x941c24283804a 0x13d41138372850b)) (q (w 0x42409f429d89fe 0x9434a413f804a 0xabe26e8846854b 0xa92164c1eb09fd) (w 0x7ae0f58491027e 0x22ec1f587170d41 0xd543f7820b103a 0x186436742d9804a))))) (q (q (q (q (w 0x12ba170c54b0a6a 0x6ae27a81430356 0x6ac29d879b097d 0x25c447984c28357) (w 0x1f2417081ab0a7e 0x13bc06e80fd01f6 0x82c17283ef072e 0x6ae16c83e906c2)) (q (w 0xb66138827306d9 0x119c1e386dd0699 0xb86012829f0286 0x13f4278844503e5) (w 0x13dc17084fe861b 0x20741aa83ef09de 0xb8627a82270416 0xb82108c3eb0421))) (q (q (w 0x82c4a242e187d2 0xc7e38883268637 0xd72192c3eb0a9d 0x19c18643398736) (w 0x13ec1f583ef09de 0xb8601282e10356 0x6ac170849509f5 0x21120d5c50507d2)) (q (w 0x9434542e1804a 0xd3417b825e869b 0x78427f836106ca 0x7860d5835509ee) (w 0x20740f0854f05c1 0x124418d41e18416 0xd5414e42e1804a 0x1c4412f431b8356)))) (q (q (q (w 0xa0e141850086a7 0x8a42db80670481 0xdb601284910a86 0x13ec23584490d71) (w 0x2074248850107a6 0x158a1b6c20b06da 0x19c21b84ef07f2 0xb842e4836d0ab6)) (q (w 0x6ac248835503c2 0xe5a0d5c0250636 0x153c0b241e185da 0xfc4248820b103a) (w 0x11c429d41ab8356 0x6ac28242e18a7a 0x7d612e81f48357 0xfc40fa83550591))) (q (q (w 0x6ac43b81ab0702 0x12442a782a483eb 0x124408441f583ea 0x94105881d038a) (w 0x7d41aa83f103d6 0x7ae24882a4838b 0x9412ec1091261 0x7d443b81c50922)) (q (w 0x6ae0d5820b103a 0xa720e2c5b7091d 0x7d61f8835507d6 0x253214ec4370ac9) (w 0x82c40e80250b5e 0x13fa0fac1f50356 0x143c1c242a58d7e 0x9408485ce8637)))))) (q (q (q (q (q (w 0x13ec24a821086db 0x172414142118356 0x13ec24a81090422 0x84601281ab03ea) (w 0x82c40e881f04b9 0x6ac10883f1004a 0x11140b241ab83ea 0x84610184da83eb)) (q (w 0x24220d5c1ab0a09 0x1654141c0250416 0x15602a829a86e7 0x941a7c8bb069d) (w 0x82c0ea825f05ee 0xde62a7828286ef 0x1724141437786ee 0xbb4080839686fb))) (q (q (w 0xd8c1aa83768203 0xdde0d5836706be 0x14f21d2c49d0a69 0x163a1d3c499093a) (w 0x174c1bb43b98502 0x173407484dc86ef 0xd642e743c78b9e 0x1aba1acc51f09ba)) (q (w 0xf7e2ad84e71162 0x1cfc2e743e5804a 0x17641bc44018a3e 0x15f21bcc37707d6) (w 0x23c3814403804a 0xd6427d80250806 0xa0c45d820b03aa 0x61427d43598bb2)))) (q (q (q (w 0x6141ac84f6830b 0xd661bb835506f2 0xc9c3db806b0849 0xa9601282a486f3) (w 0x97c201c2f709ee 0xdac1b4820b03aa 0xa0c2a783550356 0xa9617b82a48507)) (q (w 0xd641bb85d90505 0x1dc04480aa86b3 0x1046012858086ef 0xd6420883e9074d) (w 0x10bc1f8854e885f 0xfc4489435986b2 0x10fe1388768885f 0x111627b82d10a01))) (q (q (w 0x139a224c0930e95 0x14f2225c0250de2 0xd3a226c49f0946 0xbdc012820b03aa) (w 0xfac1d0841f069f 0x2240e0445186aa 0xdf20e0c3270846 0x12a42f480250212)) (q (w 0x6ac1ac845106fb 0x117624c854888af 0x108c0e0806b0129 0x82c1a783270d32) (w 0x97c1d0406b9266 0x9cc138841f0383 0x1ac084845d054a 0x6ac1aa845108ae))))) (q (q (q (q (w 0x94105835903aa 0x19c1f5837280d7 0xfbc27784fb0bae 0x1ac0d5835906ce) (w 0x17a41414327804a 0x6ac193806b06ce 0xa0e24d854280d7 0xc9e1de86b70825)) (q (w 0xfac1d0834f06f1 0x175a1b9c20b06aa 0x6ac1ac81090952 0xa3a20fc02506e6) (w 0x4540cb8413069e 0x183c20f843f05ca 0xd641aa837307d6 0x10b40e584730856))) (q (q (w 0x5921b9c1ab00d6 0xdf40d5441f8b92 0xde21bec37306b2 0x126428041c18382) (w 0x82c1a781c086f3 0xde4084434f84e2 0xd541b9837d069e 0x6ac035842b06b2)) (q (w 0x126c2ad434f804a 0x7021b9c4ef0286 0x82c0ea83550806 0x6ac1a7836b0856) (w 0x65c20941c180d6 0xc8c147828b022a 0xa0c30782a507d6 0x1c3c0e081090bd2)))) (q (q (q (w 0x72c216834f06ce 0xd540ea806b08e6 0x940d583590416 0x70608281e080d7) (w 0xfc41bc85950821 0xde20f0c06b07d2 0x784084820b87d2 0x1ae012835900d6)) (q (w 0x14d20f0c33f0951 0x6141c24283923e 0x1764197835507ca 0x940d5806b03c2) (w 0x150a152c3e9051f 0x15621a7c55b108e 0x17641a7843707d6 0xd3e0d582a506ce))) (q (q (w 0xcbc1aa857f0635 0x941b385d906d6 0xa9403581ab069e 0x3a427542a587d2) (w 0xe1414188410a7a 0x19f41074283804a 0x2dc11282f7089e 0x139c2ae844b0ab2)) (q (w 0x8a2107c4690a6e 0x83c141829d0d56 0xd54234828f07e2 0x78415283a7065e) (w 0x83e012806b0356 0x83c114c36709f5 0x1aac28f42838356 0xe12147c0250b6e))))))) (q (q (q (q (q (q (w 0x941d3835501de 0x1ac2bf832f09ea 0x6ac107836b054a 0x7841ef40ef8506) (w 0x940d5806b06aa 0x10ba107c1ab0452 0x7841f485e908d2 0x940d5806b041e)) (q (w 0xfac084830c8357 0x6ac24d802501de 0x11a4147848e841f 0x42401283810bd2) (w 0xcbc1aa820f0bd2 0x6ac1c080ef00d6 0x17a412e406b804a 0xfc41f480250702))) (q (q (w 0x1ac0d5846901de 0x3be012893080d7 0x6ae248849d0a7d 0xfac107c7a7108d) (w 0x6ac292852d0453 0x19ec0dd86a484bb 0xfbc147c0ef0507 0x1ac12e83eb0742)) (q (w 0x1bd214ec3370356 0xa763f7829d060e 0xfbc152c2831261 0xc2c12e83eb0742) (w 0xcdc0d5806b053a 0x2bc291425d804a 0x6ac0f28924815f 0x16343c741e5804a)))) (q (q (q (w 0x7960f284f5120e 0x1e44275866709a9 0xa7628281ab05c2 0x1c0a986310305) (w 0x222410e887d006e 0x7940dd829d0446 0xfe42778375066e 0x9741aa806b015e)) (q (w 0x38426c418386e2 0x60c070c4f5098e 0xc340ba82828307 0x2bc0d581830742) (w 0x5d61aa806b04ba 0x14020c1c0251271 0x141427f81e5910a 0x138c15784e8853b))) (q (q (w 0xa760d584f5053a 0x206400b83af0511 0x6ec04781ed0656 0x2bc0ba8341053a) (w 0xdc43f7806b06aa 0xeac35040af84ba 0xc1c32e833b0646 0x2be1b887ef015e)) (q (w 0x1ac20bac81d02c9 0x1e9c0ba425d860e 0x2bc1f881ab00d6 0x192c315852682eb) (w 0x940d58930853b 0xf3435685dc855f 0xfd41aa82af0506 0x1a843ff802505ee))))) (q (q (q (q (w 0xfc412e8175071a 0xb863f78371015e 0xc6e3e482d302d5 0xfc412e82e10fc9) (w 0xd3e05787ef06e2 0x177436d887d0c71 0xa0c35283cd0846 0xfd41a782af0376)) (q (w 0x2bc1f8825d02ea 0x135a0bac7ef06e2 0x14fc3f283410972 0xfa40ba845b1236) (w 0xfc412e83f509de 0xb843f78371015e 0x3841a0834e815f 0x13ca057c371015e))) (q (q (w 0x12440f9417580d6 0x1a6c209425d8a0a 0x165412e42af877a 0x5d41f783eb09ca) (w 0xeac1ae425d815e 0xb86183833b0646 0xa7c388866f0d45 0x24ec09f851f0b6e)) (q (w 0xb8419b83550306 0x77401283710392 0x4fc05a830c827f 0x2bc0ba825d03ba) (w 0x2d4498413f804a 0xfa43ff802503ba 0xfc405783710fde 0x232c3f940af827e)))) (q (q (q (w 0x4fe39a877c816b 0x149429681fb0a21 0x7262cd86cc8307 0x192a0fdc025063d) (w 0x2442093c1270126 0x976444875b006e 0x83e292820f0a59 0xcdc0d583a1051d)) (q (w 0x1ac0d583ef041e 0x83e1f583a10cba 0x156c2ac82450a31 0x14cc2488228848b) (w 0x8a603585250a5a 0x71c1038341072d 0x9a40ce840f0b3a 0x123a0e3c0fd04d6))) (q (q (w 0x16540e3828f903e 0x8cc1f583a109ca 0x83c1f783370452 0x1b4a0e3c025015e) (w 0x14bc1a682f70672 0xd54292852d0a66 0x19ec0e5825c841f 0x6ac20f4229824e)) (q (w 0x13ba170c3370357 0x4ec0a0802d0636 0x1d0c2ee81150c3a 0x8dc11d80cd00fe) (w 0x9741d583ad0196 0x83c1fc82e1024e 0x33603580af038e 0x6aa170c40102c9)))))) (q (q (q (q (q (w 0x1ac10780cd0452 0x3360e38337015e 0x4fe39a8911027d 0x86c10f80bb0b35) (w 0x83e01283868357 0x4520c1c1dd0305 0x72410f85fb028e 0x9ac13481351126)) (q (w 0x17bc41e41c98466 0xd8443b858f072e 0x724143813506ca 0x60c119826b04d2) (w 0x77407e810907f2 0x19c0c14229804a 0x940ee852909de 0x940ee81c480cf))) (q (q (w 0x72406e82e08307 0x9740ee83550306 0x8a41fc80670466 0x3340358337038e) (w 0x2341a54183815e 0x72634c832d0616 0xbdc1aa83370d59 0x9416c82870392)) (q (w 0x1acc07a82068393 0x6dc087815504d6 0x72410f821d02a6 0x19c09380010466) (w 0x2bc11483f900d6 0x60c03581c7019a 0x33625b820e80cf 0x1494296834d0a65)))) (q (q (q (w 0xb5c077418386aa 0x86407741c98742 0x7740e4813f0196 0x1a8c17b818305fe) (w 0x1ac0578337038e 0xa9403383a10cba 0x1a8c17b818303ba 0x71c03383a10cba)) (q (w 0x19e012806b066e 0x1e9c247413f87ea 0x60c1f880668307 0x1ac2998491103a) (w 0xfa4033406b804a 0x16540ee848e8307 0x1fe442441c7804a 0x216c0c081f10393))) (q (q (w 0x116c48d853f0a42 0xfc40ee84ef038e 0x21dc033813f0306 0x230c2cf41c7815e) (w 0xe5c31f8135040e 0x704135873704d2 0x1e4c0e3823301fa 0x4fc035806710ee)) (q (w 0x8620c1c183015e 0x1e4c3b884491126 0x2bc0c183f110ee 0x1a820c1c06b00ce) (w 0x10ca0e3c3070616 0x8741108237079a 0x942ca828e8433 0x60c03383f10ffa))))) (q (q (q (q (w 0x8a60bc88108443 0x8641e680cb1111 0xb6405781c70506 0x19e0dd806707e2) (w 0x2be183830f1191 0x4fc0c180670441 0xe940e2406780d6 0x3ba035c0250a8e)) (q (w 0x4fe2e983eb0a36 0xe9c0c1c43b03e5 0x7841a941c5827e 0x71428e8465053e) (w 0x19c1af836306aa 0x14ea0e2c02500d6 0xe9c4814219908e 0x2d421242218b2a))) (q (q (w 0x1ac09f82208467 0x151c4a5406b838a 0x156a09fc0250a86 0xd54423856b0e7e) (w 0x3a42ad41c58bb2 0x17640e2884709d2 0x1002074c5d90432 0xd5409f80e9078e)) (q (w 0x1af2074c3eb00d6 0x151c247413f804a 0x240c01285950bb2 0x1ac07485950bb2) (w 0xed40c081c880d7 0x24742a4854503c2 0x1402074c3a70a6a 0xfa41fa84ef0b1a)))) (q (q (q (w 0xb4c0b641c580d6 0x71427a416d896a 0x39425741c589e2 0xe5c3fb80e589b2) (w 0x374033835f03c2 0x144c08c816c8393 0x14e40f083970fee 0x3a40e280dd0392)) (q (w 0xfc41f4835f09de 0x3a6033806b07ea 0x5b648e88490a91 0xb3c11583350219) (w 0x5ec0128259070a 0x15740f8860302fa 0x5b4154835509d6 0x1462086c58d0bb2))) (q (q (w 0xfa40b6810d11ea 0x71c1fa836f09de 0x10fc03583f106aa 0x436074818501d2) (w 0x14d41aa83e912b9 0x4340c2816d8a6e 0x60a035c0e900d6 0x1ac1b384f10bb2)) (q (w 0x181c28040e980ce 0xfc427d84fd088a 0x3a41f483f509de 0x19c03583670bb2) (w 0x43610c853481d3 0x434033836702d9 0x3a42e683670bb2 0x14ea086c06700d6)))))))))) (q (w 0xddc003813f0e6e 0x143c1a183b9003e 0x1c3c08680dd01e2 0xdac07485370b9a) (w 0xd9c2ec8175047e 0x35c06700d6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(9,1094477526137757831),(13,65289410570967669760229511),(16,8486326506314072334430),(17,39881505362609284601698881876350075014),(18,95),(19,896308694488260742),(20,1139544310817661106),(22,6494024117452704669832),(42,574469467897426504580433453201),(45,1094498968694874259),(49,1013428676367556761),(50,8117414157133615882380),(51,1135040711592960206),(53,8966113033551816949942),(55,133605830647955),(60,64383048328715367900954771),(63,70730536237648054674604166),(65,7969961829224621981831),(66,117657945169943),(84,55616380669045303061651592),(87,1094496219781619895),(90,7969961829223347151000),(95,12483526811),(96,123709286916303),(99,121508115734677),(102,72543149884024840413478944),(104,9335065929424584671392),(111,85772108693537),(112,105563586494497),(113,85772108308513),(114,85771571175457),(115,702645114417979425),(118,76171182140358783877128334),(119,126456052056186),(120,123158188392481),(128,1013428676904296593),(131,972895731106586825),(132,106115154051166),(139,76473487328187847724949713),(141,72544035503384064554704990),(145,968374537145409671),(146,1040432681274695830),(147,8966158069546815512711),(150,851250702679736368),(152,9335142496116747722961),(155,8855504605810728960144),(159,8590901355),(168,8590934071),(177,1085473624679514269),(178,8590934134),(180,1035942827086372998),(184,8966153571994233585811),(186,1094496219915993274),(187,9335146978823103701131),(194,123158188490785),(209,1139539363686260893),(211,1089989317391147143),(212,1080969475564880016),(213,8965964399368534728838),(215,517946946456313882),(216,864791194214334521),(223,1094478076094660755),(224,1013428676904624273),(225,8929070911221921120426),(227,8486497687635838484680),(229,16443482301),(234,15704998011),(237,4353895502947090317359),(238,16913399937),(239,118761685377159),(240,1139534415615697111),(241,1139516820207960209),(242,8855000164164052721693),(245,1024118),(249,128656685924470),(250,70376932302903),(253,7969961796233971073098),(254,1925166),(261,1925249),(263,576514084792041504),(264,869290946692645017),(265,806211407468380186),(276,927838839681441834),(280,76473524077542662844252320),(281,73450582442805770187096216),(288,1892398),(290,70730646958636093793894479),(291,123155504037921),(296,563012082338488352),(302,8965964399369407144070),(303,8523368657785053659340),(311,8264789925496936398880),(322,576514084792107040),(326,8966126544349155229843),(328,508963939007725616),(334,601708380297284471357550477462),(343,72846488431842885293703328),(344,62871706699349633019265160),(352,58829241442374),(354,463918595744325646),(355,576522881623261232),(356,1053928080886325307),(361,1080969473349263407),(363,9298253512116429840519),(365,116562259992721),(367,71334740879533037279838348),(370,132506252378321),(371,8302003221998886633617),(372,132505379938449),(373,58830449401898),(375,139104060121269),(390,1053968770467807360),(393,73752592532275843088703636),(394,83020846137431),(397,8855365002466603425834),(402,1974391),(403,72846488431842885293801648),(404,74055672591451736891768982),(411,16913350779),(418,1085491220019675289),(420,8301998717852187885720),(429,8855473096554242375727),(438,1008912427993981024),(441,8634085128478770290731),(443,65289927079803932852248712),(444,1966209),(445,133055337078985),(447,103366643605651),(449,139101174472872),(462,133056611278947),(465,1090000867967975594),(467,16107700353),(468,62871558931738411075223692),(472,123155772473377),(476,968386083560824967),(482,486447588594638895),(496,8892366572059559641222),(499,1135037413930541228),(515,316949526463943144520972509231),(537,1135040711928217778),(538,16242229367),(543,123160135016604),(546,131955220553809),(548,972895730502393991),(550,131954281291873),(551,63779258556504),(553,531488534214410296),(556,869290946961080477),(568,563012083009683516),(592,508942495779258400),(595,1139534414675706009),(596,139103322218696),(597,510077240679960836480355237920),(600,8486331036855090684078),(603,1080977169931051089),(605,8265069165717538734161),(612,100065759207481),(624,7084252354570109820987),(643,468427693399482423),(646,9334921796642510594208),(647,105563317608481),(651,126458199982199),(653,1917051),(659,73450729886136376067539078),(678,8966171588593846730898),(679,1884279),(681,869295344739156113),(682,3800421136337515962385),(699,14832836817),(703,119311441690777),(705,8855473062466563088465),(706,131951059804241),(707,10201079865),(708,70376932302942),(709,463901001410535466),(711,968386083359498375),(712,15436791927),(713,14362787959),(714,15436529783),(715,481917598943272974),(716,35737819283488),(717,1094477525801844870),(719,118211527385238),(721,9335151508261589835914),(723,106115288629401),(724,1085491219751624864),(725,1085473625417785504),(726,1085491219751575712),(728,1139531664957218976),(731,113261912449102),(734,1040432131183337622),(735,106114953126063),(736,68727195009084),(737,9334921794992907550880),(738,1139516820879220896),(739,1753207),(740,1491063),(744,2064513),(745,1572993),(746,9298172437973059895374),(747,1835137),(749,123157517180982),(750,1094477526070542490),(751,1139543762806472877),(752,1139543209829310624),(753,1134992872366907451),(754,126458870636646),(755,118211795427475),(756,16107962497),(757,914334090999971996),(758,8966135550998922846354),(759,101717040799896),(760,47832447107097),(762,105565532897453),(764,65289669010057027776749704),(765,102816753819802),(768,463901001343385614),(772,12885368887),(774,463901001410535438),(775,1085473625686335657),(776,851250702679670816),(778,1085491220020134095),(779,1139544860908855483),(782,8855301948225745174700),(784,1013428127551529110),(785,563012083009585200),(786,118211594215559),(790,123709622509772),(792,105565532823704),(797,8302007728900404797600),(798,106115020226720),(800,1859759),(801,138554908508349),(802,100616656593031),(804,7121289989249471611032),(805,1094477526070509718),(806,123709555318944),(809,869297544030929050),(811,123709823721632),(814,133605831188693),(815,1094498968359362743),(816,1013430876196315281),(818,16443400371),(820,8855450584058294812829),(822,508960089509019662),(824,1892430),(825,123709622419609),(826,134702725243050),(828,1040449725315375251),(829,1099011914909311159),(831,61057026490673648194666635),(832,8966176068551893532811),(833,76171292807286590339997865),(836,1040432130579177622),(838,869297544769020057),(840,55616491349509745386070151),(843,15704481907),(844,118761685926023),(848,8486475169637500305608),(851,8486331036855090659496),(858,58337607614445821954859142),(863,4501487490828480430159),(865,1053937981860438171),(867,94018714427538),(868,6936818042713121456274),(872,133605831123122),(874,53330676514841),(876,869291496716894365),(877,14564352151),(879,123708816728209),(882,1139540462862344379),(887,1040449725516660871),(888,423388948011114525),(889,8590876766),(893,130304208887976),(896,1085473625619144864),(898,1974378),(902,118211594018951),(903,139103053611165),(905,576529479498563676),(906,599232500218713724553526886600),(908,1085473625686147217),(909,824258249557745814),(910,1139544311555875029),(911,972895730301067417),(919,1139516821147566234),(921,508963389251706905),(925,1085491220020101280),(926,1085491220020125856),(928,1089998117913944265),(929,1094477526137757862),(932,9335110953324888121517),(934,1139544862318362829),(936,1139539913106481325),(938,65288746528717261354746001),(939,1139531665762648237),(941,1094478076094898330),(942,1139544862318100653),(945,1139544861915488429),(946,126457662332999),(950,121510599155912),(951,9334921798840191492241),(954,1013424279059169433),(955,133055471313042),(959,1139544311153000629),(960,1139544312226742453),(961,132504104632497),(962,9335151511563211866289),(963,74055672631994578025996458),(964,1013428126947156118),(965,94018647244934),(968,4722875425365692899360),(969,123709890822301),(971,1139540463198052540),(974,1094478076094881962),(976,106114214731921),(977,869298094323531929),(978,106115020071065),(981,103366643761299),(983,85771571437601),(984,91812442529806),(988,8486470663288824971398),(990,9335151502765642449052),(991,1085473625619234989),(993,8302030247448095752349),(995,79170139185167),(996,113259361722383),(1001,102816753819818),(1002,76473487157030168680571050),(1003,121510397894802),(1004,72542633190526147178725401),(1005,134156727500975),(1007,73450730012249808406995078),(1009,1974499),(1011,869297544769216672),(1012,9335151511563211866284),(1013,626471413208682846405227020459),(1015,138553297805468),(1016,1135030814645682332),(1018,96217066512527),(1019,123709286916241),(1021,113809252556943),(1022,2064507),(1023,123709890822267),(1024,8389550174),(1025,132503232192657),(1026,65289410570967669760229521),(1027,1139516821147680944),(1028,1982587),(1029,1085491220020134100),(1030,626471110645348694403258187926),(1031,1139544862318485692),(1032,927820691297132586),(1033,1925198),(1035,1139544860908757149),(1037,4787193422950786419182440184782988),(1038,16912957563),(1039,16913268865),(1043,1135035757279961163),(1046,1085491218744606873),(1047,1085473625149415592),(1048,1085491219280551951),(1049,15772074103),(1052,8302025744398761451680),(1053,1013428127618662560),(1055,65288783476248604570755208),(1060,508942495779250208),(1061,1103488024195801264),(1062,7121285485649575911576),(1063,7121289989249203282072),(1064,1139516820879220912),(1066,101167351849095),(1068,106113677393936),(1070,1099011915244781735),(1073,8265136729060617158800),(1075,8633945524040772264110),(1077,968375087236792473),(1079,9298253512116429856951),(1086,10470252679),(1087,842273747646120104),(1088,1013429227197423769),(1092,1094478076094898346),(1093,1094498966681591986),(1095,1139543762470928564),(1097,102814874558598),(1099,626471715514158939377377943724),(1100,9335151511560124752044),(1101,842270998262898835),(1105,131951059410991),(1110,1892458),(1113,1139516821147631786),(1114,1139544861982597307),(1115,1974318),(1117,10469466139),(1118,1139516820946329760),(1119,4722875425365692973103),(1120,1139544311555645621),(1126,124806113878154),(1130,601695383127017796403838025776),(1132,1013428677307007121),(1133,1094498968627724434),(1135,123709823328401),(1137,486447588930183215),(1138,1139544311153205436),(1141,103916131229862),(1142,65288746582760457151651976),(1143,9334921794992437723281),(1154,16912228445),(1157,55617266144289887205113992),(1158,9335147005211651268781),(1159,1094492919233421465),(1163,100615582834826),(1168,8966135550998989988018),(1171,98967926169768),(1172,12214788211),(1173,16241836151),(1178,1094498966950027442),(1181,138550679928951),(1185,797195961876471822),(1188,1523835),(1192,869297544030847121),(1193,1139543209829400749),(1197,1085473625350676640),(1201,8965959893569615552647),(1202,66800715464475091397607563),(1206,118209782145162),(1216,5132051341127000919071551087108270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8740a5887d000d 0x8d417f841b1166 0x201c052826a81d3 0x3a4350834b0b7e) (w 0x19040e388c10f7a 0x1ac11a84a907f2 0x2132052c06702ea 0x43611a87e90f0a)) (q (w 0xacc15c8783064d 0x71c1fe88c106de 0x19c11a84a90742 0x172409f84fe82db) (w 0x2940b683eb0bd2 0x19c0ba806b0952 0x106c43e821c814b 0x4fe11a810d012a))) (q (q (w 0x1e1414a84170765 0x18c13583970252 0xbfc09f81030772 0xfe41f5825f0656) (w 0x9c4316827304fe 0xa7c0fd4129846a 0x4ec14d84ff0642 0x10242068115100e)) (q (w 0x230411a88b50eba 0x1b24459413f8742 0x4fc119417b846a 0x120c0bd841b0742) (w 0x8cc17f84f7061a 0x9cc17285ad0206 0x4a41d082710c5a 0x4340748232827f)))) (q (q (q (w 0x40c03185c281d3 0x230409f83fd01d2 0x10fc31681290742 0x5d41aa80a504e2) (w 0x22d2031c06700d6 0xf341e488b30832 0x13f4451860c814b 0x13bc3e483e909e2)) (q (w 0x12a40f081c107ea 0x19c035806307e2 0xbfc20d817a81d3 0x5e40cd88108253) (w 0x1a841a585a7100e 0x5040a481150252 0x1ef415c82ad079e 0x3a438e843f06de))) (q (q (w 0xfd427780a51182 0x5d411a806307e2 0xeca031c06700d6 0x2d404a82990c4a) (w 0x87420c841b101a 0x10b432480c5037e 0x9fc1b38235021a 0x5540d540b587d6)) (q (w 0x1a341dc826b0b4e 0x1c3c1b580b501ea 0x12ac12240b5846a 0x3742eb802509ee) (w 0xe8446082350c92 0xe84460864901f2 0x18c1b380b5046a 0xd54033806b02ea))))) (q (q (q (q (w 0x169c0aa86b4816b 0x3d434683b904d6 0x3e41ad40e9846a 0x13bc2f488c10c92) (w 0xfc41fa83e9014a 0xd9c38780e9016a 0x1ac11a806306d6 0x332031c06702ea)) (q (w 0x18427d844d01ce 0x2224224878a80d7 0x72c25481e10eb6 0x1afa052c05b0cf6) (w 0x13fc05ac02508ca 0x78412f82f709ee 0xd541b180a50742 0x5d403180af00ce))) (q (q (w 0x1d6c3638888819b 0x1f8c02d867b0396 0x1d6c01b888881cf 0x7fc085806a806f) (w 0x4543a181350276 0x11dc11c823d10ba 0xd540938007006e 0xaec15981bb00ce)) (q (w 0x33407380af06de 0x1a035c06302ea 0x19ec09181cb006e 0x6ec03583a107fa) (w 0x1ae031817501ce 0x16c03f83ab0f71 0x1414682ff010e 0x18c066806b0006)))) (q (q (q (w 0x54c1dc863080b7 0xdc091801304ee 0xdac11f825d1112 0x5d40dd80af00b6) (w 0x140202dc06300ce 0x13bc07084f50f22 0x222414e8223011e 0xfc41fa83cd03c2)) (q (w 0x19c1f483a7014a 0x1ae031817500b6 0x157401b81810c21 0x24c08d80070a6e) (w 0xe9c146834b053a 0x45203fc02509de 0x243c435808783fe 0xfc41fa818500fe))) (q (q (w 0x2bc0dd806b087e 0x16c03383e9121a 0xc6a035c06302ea 0x1874005800f00ae) (w 0x4c0a084ef0c96 0x222406280c90126 0x8fc1fa875b04ba 0x5d448683e900d6)) (q (w 0x2e033806300b6 0xe841d5896d0651 0x5b202dc0a503c2 0x17a41f583ef087e) (w 0x6ec45985a300b6 0x4240338235006e 0x94005806302ea 0x1ac062823080d7)))))) (q (q (q (q (q (w 0x168c02d85e90c1e 0x6ec10e88b30212 0x5d411a8063006e 0x16e01280670016) (w 0x5341f483f11301 0x5d402d81bb1166 0x2e03180670016 0x2c35081c70e29)) (q (w 0x18e012838880b7 0xc5a033c02506a1 0x9418c406b804a 0x29601282c280ff) (w 0x1bca057c0251001 0x9437840c9804a 0x39e0128588819b 0x9ba074c0250211))) (q (q (w 0x9401040f9804a 0x426012811a8043 0x13c2012c025080d 0xf9c2094085810a) (w 0x1fa085c10f026a 0x13f203fc4850eca 0x340d3410d8c02 0x4a601f80d48237)) (q (w 0x18a09fc29f0149 0x15dc0594025804a 0x15dc03040b381aa 0x31c05541538156) (w 0x124c0b240c78726 0x5d615a83a282db 0x11406a80a100c1 0x5f60dc889a82f7)))) (q (q (q (w 0x592035c33300d5 0xfb40d4418388c2 0x1f4c0e1419b87f6 0x6a626481b0834f) (w 0x5920d5c5d302c9 0x4e41dd41b18886 0x6fe11e87568373 0xd120e1c59302c9)) (q (w 0x2aa0e2c82d0f26 0xfbc029400d801a 0x2061888080838f 0x69608881130349) (w 0x12a4080c3470201 0x3fc4a841c991be 0x56444741e18b4e 0x8e433a847c83e3))) (q (q (w 0x866177888e83f7 0x86a0e2c0f70389 0xc02110c21d0d86 0x8ae10e842500de) (w 0xfa43f189350441 0x249a118c1b70226 0x8ce1358269026a 0x8e61ec87870ec5)) (q (w 0xf9a043c1f9010d 0x1832122c16108f2 0x10f42814259808e 0x97e198828484bb) (w 0x2012137c2ab0561 0x19a4179428381e6 0xd9c07b8394850b 0xa3e05c80d2851b))))) (q (q (q (q (w 0xa562b0866d0a95 0x13ea12ec25d02c9 0xd8c0df42998a1e 0x5d61558174837f) (w 0x4a214ec90509f5 0x3740c280f10176 0x12dc25d855c854b 0x6ce0d9871a8553)) (q (w 0x14a2156c43502c9 0x1402158c3730936 0x84c21242bb87d6 0x4bc2fd81148427) (w 0x154c2e288ee8587 0xb3e2f481dd020a 0x9a216cc37901d1 0x4520fbc1f711d6))) (q (q (w 0x165c27f42e18b8a 0x19e45d806685e7 0xc2e27b83ed05b1 0x2f2186c49101d1) (w 0x56410c875b02e2 0x8bc08a40bd828e 0x10cc07b80bc82b3 0x43c35388890c62)) (q (w 0x8f421940bd8376 0x104a05ec1bb017a 0x4d409e843308ea 0x11d434142198842) (w 0x1d0c25881330826 0x2f411081150432 0xfac11883e90616 0x1b44172842107de)))) (q (q (q (w 0x88205ec1bb0fc6 0x6fc33941338396 0x43c35386310866 0x2f439d83970266) (w 0x8c421086d105ca 0xfa41f783eb0fc6 0x8aa05ec1bb0616 0x8f41ee84810016)) (q (w 0x10cc099c1bb0da2 0xfbc0dd82310fc6 0x1b542a141cb87da 0x88c1858535017a) (w 0xfbc0e583e90442 0x236a05ec1bb07da 0x2f426781ff10d6 0x8c40b881cb022a))) (q (q (w 0xfbc1f583ed0fc6 0x5432540bd8376 0xcc40314015802e 0x18e0078962802f) (w 0x5c60be815706fd 0x55e2ee81570585 0x197a0e5c37f000d 0x5f40368171119a)) (q (w 0x55c3ad4171800a 0x55e0dd81e703da 0x1bc32083ad0a4d 0xc0b881ed02ae) (w 0x60409641718376 0xf342a485351112 0xeb427783a107e6 0x2f418585d30c82))))))) (q (q (q (q (q (q (w 0x6ec0f681e703de 0x45411e82d6825b 0x79c097842103a6 0x21f20bec1bb03da) (w 0x10cc2c7848106d6 0x222437d85ed0412 0x55c0b8801502fa 0x10840e981ed025e)) (q (w 0x149a00ac1bb03ce 0x4b418580150ce2 0x4b61fd84f6802b 0x21bc3534015802a) (w 0xfec1f983f70742 0x8f40dd810f09ee 0x1f6c42e812a82fb 0x44608881d711d6))) (q (q (w 0x236c095c8130741 0x14da0ffc1bb02e2 0xb6c06082d304b6 0xf3c27783fd0596) (w 0xc8423a810902ee 0xa4095865f0842 0xe4018825301c2 0x88c18585d30176)) (q (w 0x6ec08880bd02fa 0x540ff808f042a 0x13d2014c171000e 0x304169824704b6) (w 0x25c19082cb05b6 0x23c46d40978ba6 0xff432f86d1012e 0x1a040a583a109de)))) (q (q (q (w 0x177400380330076 0x88c0b8830b0052 0xa60dd80bd002a 0x4540c0811f11a9) (w 0xfdc27785490a6a 0x174c088802907f2 0x5f411181bb0616 0x22fc29a4029817a)) (q (w 0x7bc18585d30a92 0xfcc1fb854c8077 0x5c40dd84ef0076 0xa4049812d0026) (w 0xa600a80bd0446 0x6ec08788cd1241 0x222a01dc889006e 0x25e3188209119a))) (q (q (w 0x4c04580930076 0xa401b88890396 0x5618581bb002a 0x72a014c1130fa9) (w 0xcc4229403b806e 0x2f607284f48117 0x174a072c3ef0461 0xfac1f04111859e)) (q (w 0x4ae242836c823f 0xee2096c49b0041 0x4f4085414b84e2 0x862e980208217) (w 0xb1a0bec49908a9 0x3cc0bd41cb8932 0x7fe139828482f7 0x82612a85d304b5))))) (q (q (q (q (w 0x39a0acc1590ba5 0x124438942158932 0x7fe13a81fe8433 0x17c208bc38b022d) (w 0x1824278422b8232 0x8f607e83928463 0x4ca129c60f0229 0xafc2ef87490742)) (q (w 0x3a2099c2350616 0xedc20942558bae 0x9c624c84c084b7 0x1994240826103cd) (w 0x954316874d07b6 0x1cc08f42618db6 0xc1413083010006 0x1ce07485d10db6))) (q (q (w 0xe44184840b08f5 0x3a42e880731016 0xe74175407384aa 0x50c10981430782) (w 0x120c05b83ef09de 0xe8418584fd01d2 0x214205bc3eb0782 0x21fc08a82210322)) (q (w 0x13cc11a81330c1e 0x3a42e883c1016e 0x1364039870507d6 0x13ca039c25501fa) (w 0x13bc1ea886705e6 0x11f40e684b0816f 0x3a42e883eb016e 0x1e0c132826302f2)))) (q (q (q (w 0xc2c0c884ef0092 0x2de12a838110b2 0x454099806709e5 0xd5407e8413076e) (w 0xfac42884a90906 0xe3c1f484ff053e 0x3a42e880b70616 0x94a033c25500e6)) (q (w 0x2144033847907ba 0x1cc07485d1016e 0x1244261406785b2 0x2de121877e80e7) (w 0x17431e815f0229 0x154c17881a10e32 0x44603382550222 0x22dc02482e100e5))) (q (q (w 0x256c02381110616 0x12445b411f80ce 0xc2c08f85e100e6 0x47e023811100ce) (w 0x1242e2850d09dd 0x44408f827103ba 0x3a402380670616 0x58c3f882ae8223)) (q (w 0x65c13581610bc2 0x4ce2488532823f 0xb3408880a50615 0x2960338255023e) (w 0xa7c18683e90add 0x19c2f0830b014a 0x7dc0bc87b0814b 0x256c08881150c7a)))))) (q (q (q (q (q (w 0xde403380a5116e 0xaac151406781d2 0x2fc01580da814b 0x3d422c402b8186) (w 0x3a614d82de817f 0xa52018c0310185 0x4462a58573104e 0x47e06e80d90309)) (q (w 0x14dc29c87d90999 0x131c399850082bf 0x58e27d84fd09e2 0xdda0e6c0890151) (w 0x116c07741f78afe 0x8c425040ef8a0a 0x1d2109c18109ea 0x8b429940758112))) (q (q (w 0x205a116c5e309be 0xac06b4231885a 0x35e3d283b08057 0x161a0bec3b502f9) (w 0x452121c1ef10d6 0x3820c4c189031a 0x19220c6c235047e 0x1dc147425380ce)) (q (w 0x1fdc17881fe84ab 0x1b7c41d862d05c6 0x9861fb854e83ff 0x2a131c3f709f9) (w 0x792130c5c704c2 0x1364254850506aa 0x22b41f584f50f26 0x9840b641e580ce)))) (q (q (q (w 0x14143ff83eb0a02 0x1ffc0b2416d8952 0x7940b6892b04c3 0x12a428285010926) (w 0xbe406684f282db 0x5b61f5816c819b 0x9720f2c3ed0f91 0x17440b684fd0ffe)) (q (w 0x1744130425d8952 0x5b60b6854f0952 0x9860ad815d0901 0x9f400588090559) (w 0x23c19584a904fe 0x9c62e986310bea 0x2a098c131072d 0x9942f78131094e))) (q (q (w 0x4c6130827100ce 0x9c6089800b111d 0x6e414d80090045 0x9c41fb827d0c42) (w 0x6540ae810f0952 0x65c1348103071e 0x260ad82610262 0x12a440487410559)) (q (w 0x8e13080090ba6 0xfdc0dc80550335 0x30406883ed04fa 0x2425480230016) (w 0x26130836306be 0x8e05881d10155 0x214263806b09f1 0x19c124864880ab))))) (q (q (q (q (w 0x34601a82bc80d7 0x131a098c37902a1 0xc3ef41978666 0x87c0db82328337) (w 0x1a42de41b9843a 0xe7c0374069837a 0x6f61b488e480df 0x39a00bc01709f1)) (q (w 0x17a400b85830a36 0x8bc3ce401789f6 0x7461ab821881cf 0x242a10cc1ef0941) (w 0xfcc28d421d83f2 0x1c4036815684c3 0x1b60dd865f11b6 0x2f406e82e7072d))) (q (q (w 0x1c60c280e10682 0x55e03380e1011e 0x141a138c0dd072d 0x22041c94273876a) (w 0x2c1c94285872a 0x41e08386a0851f 0x7660ec83eb0b29 0x7fa14ac23f1111)) (q (w 0x40c14241ff81f6 0xa6e0818774850b 0xe4440582fb020d 0xa3c28141078c2a) (w 0xa8e44b87e8851f 0x13dc27c827b00a9 0xfe428b83fb09fa 0x19c11a82670b4e)))) (q (q (q (w 0x40c0f0801680ab 0xfe41f780550bde 0x9ac06e826700ce 0x1faa00bc23507ea) (w 0x61c08a80e7085a 0x8d400b81910316 0x64411a8898802f 0x1540b9867480ab)) (q (w 0xa8a02ac18b022a 0x19c0d3814d07de 0x8d400b805504ce 0x1540a2802880ab) (w 0xa200bc067002e 0x44c11a806703e2 0x19c0aa884e8053 0x4c42784055846a))) (q (q (w 0x4c603380e78a36 0x516089823504a5 0x19c3728137109d 0x8e20a6c10f046a) (w 0x53406281310bd6 0x194c10d8145020a 0xa400b823500aa 0x19cc14b80c6818b)) (q (w 0x21f404c829b0952 0x16c411983670f56 0x8d403381030372 0xa60df80290226) (w 0xa406285ef0f7d 0x22c27d402980ce 0x164c23e84270117 0x9a413581ef02ba)))))))) (q (q (q (q (q (q (q (w 0x19c014823509f2 0xa404584f88133 0x22e033859303de 0xd542f4825f09f5) (w 0x22c21386170eba 0x374014823509f2 0x1614107408b8132 0x1b941aa85e909f6)) (q (w 0x22c403895302ba 0xa404c80dd01fe 0x654431814c8117 0xa400b880712a6) (w 0x22c02a8653028a 0xa6033808b0bde 0x131c278822b09f9 0x19c00b84f909de))) (q (q (w 0x22e03384f080ab 0x19c07383eb00a9 0x3e202ac05507e2 0x37428084fb0662) (w 0x40c27c823504d2 0x169c11a826901fe 0x7ea04cc02900aa 0x103408a8221042e)) (q (w 0x31611a819d07d2 0xa42d388070132 0x1f2204cc055002e 0x13c40b5858b04c6) (w 0x5040bc84ef00ce 0x9a407f80990e5e 0xa402a85a7100e 0xac200bc235002e)))) (q (q (q (w 0x50c279402982ce 0xd04004405589fe 0x6dc09a8115028a 0x22cc134826b034e) (w 0x19c02a8235002e 0x9a2004c1410ba6 0x4540ac80558fa6 0x1cf415c82af033a)) (q (w 0x774380862d05ca 0x5042e9833f0676 0x8bc02a40998012 0x42c13640558ba6) (w 0x1c0402a8115033a 0x5041c585d303ba 0x15542b440558012 0xbc403984910baa))) (q (q (w 0xffc1f58395059a 0x26402a84f903ba 0x12442a540558012 0x197428182f9016a) (w 0xe5c1c982e506aa 0x13fc2d483eb0742 0x16a039c0550012 0x13e41c985ad07d6)) (q (w 0x77402a85a900e6 0x50c00481330012 0x4d408a400989fe 0x8d4134826b0fa6) (w 0x17a42e98701103e 0x260a080090052 0xa63df80c5100d 0xf6c316800b0721))))) (q (q (q (q (w 0x15638e82e50826 0x16e1f581db0bc9 0x4f41f687e300a9 0x9943e981a7040e) (w 0x5c11a810300ce 0x174439780290ba6 0x241bc85d309e6 0x59c0a084ff0286)) (q (w 0x7940b540098bae 0x242e981a102f2 0x121402d402986f2 0x6b42e980670bb6) (w 0xa42e9826703de 0x22c2e940558bd2 0xfb43e4805b821a 0x154082837907d6))) (q (q (w 0xa400485d304d6 0x120c10684f28053 0x8d40048223035a 0xa62e885d30052) (w 0x11fa02ac3ed09ed 0x81a039c5d31096 0x19c13582670206 0x20bc3c0808b8ba6)) (q (w 0x103404cc5d30f02 0x1fa05ac5d10bae 0xb941f5829b010a 0x2c27c842305ee) (w 0x19c21680b706be 0x15415f85d30052 0x2d404585d10bae 0x17442eb809907b6)))) (q (q (q (w 0x21604585d680ff 0x152039c0730ba1 0x884279408b8592 0x1cc1aa83670116) (w 0x17441ee802902ce 0x2042014c0850bae 0x5e402a82bf0012 0xa62e980290342)) (q (w 0x1ce2e981050e31 0x10c4177822904cd 0xafc004879708fa 0x17442eb807300aa) (w 0xe0c014807f0ba6 0x96a014c5d30ba2 0xd7c12284a905ca 0x1744014819d0bae))) (q (q (w 0x21641ca40738ba6 0xe042e980491062 0xfac004805a8093 0x1542eb80730092) (w 0x4643e4816e8093 0xfac13584fd020a 0xa40ce804909e2 0x19c02a82bf0bae)) (q (w 0x82c1bc80090ba6 0x13bc1f783788013 0xa60e180098012 0x1654024c00902c9) (w 0x16e0cd850280ab 0xd0446c800b11bd 0x38405e80dd0b8e 0x1ff40b24073830a)))))) (q (q (q (q (q (w 0x2f407080730392 0x131a039c009030a 0x19fa03fc4af01d6 0x240a840858096) (w 0x2661cf85028117 0x140a05ac4150861 0x107428140c58b36 0x39e20a8302818f)) (q (w 0x140a075c2fb0a05 0x106c28140f985fe 0x42e0048404820b 0x140a086c00908d9) (w 0x197c28141138376 0x4c634085028233 0x140a099c64b0a05 0x24064413d8da2))) (q (q (w 0x50620a837a8193 0x140a0a1c00904ad 0x10cc281414590de 0x4e0098502829b) (w 0x140a0a8c67b0a05 0x105421a41559112 0x596293850282b3 0x46a084c0090211)) (q (w 0x5dc281411b882a 0x45e20a811682d7 0x140a005c00b0a05 0xdc2814127824e) (w 0x5be4868502806f 0x140a0b9c00903e5 0x240d841778bba 0x3960728502830f)))) (q (q (q (w 0x202200ac0150a05 0x25c281418b882a 0xee01d8502812f 0x1dda0bac41502e9) (w 0x5c42814191882a 0x18e031850282e3 0x140a05bc0b70a05 0x105412e419b8462)) (q (w 0x3be00480ee833b 0x140a0d0c1bd0a05 0x1bc28141a7852a 0x6b600481f480df) (w 0x140a012c0090049 0x1b4281406980d2 0x26004818280db 0x140a083c1070a05))) (q (q (w 0x1cc28141838f02 0x6c60d9850280e7 0x3620d9c9290091 0x6ca032c0650186) (w 0x28402c41b78316 0x6ee0db800a8373 0x8120dec15b049d 0x20e411e41c3839e)) (q (w 0xb7441d41db81fa 0x3f40ed879306ca 0x61e22d818683b7 0x19ca0eec7c30725) (w 0x68c324848107ae 0xd9c07e8249047a 0xa3415a848081fb 0x146c02441a3847e))))) (q (q (q (q (w 0x7661f481d903c3 0xc520d7c8bb035d 0x20fc05484f9065e 0x3741778183039a) (w 0x5ca054c24b003e 0x7dc05483d50b22 0x374078870f003e 0xfb41f5836b0532)) (q (w 0x66402180608153 0x67c0e3805e82e7 0xfb40548173022a 0xa6438782e9003e) (w 0x1400180dd01e2 0x76427840a986d2 0x2a6054818380ce 0x2a40ccc1830309))) (q (q (w 0x74c40781e08153 0x146c0d541c78b92 0xa641a185c707d2 0x6641b4836b04ee) (w 0x1fd400680528357 0x17c067803f0ff6 0x71c41f400d80c2 0x34401824b11da)) (q (w 0xa64174801f0356 0x9dc05480dd01e2 0x60c0cc836906d6 0x14e1088114801b) (w 0x19c054c08b09e1 0x2a0ccc51b0307 0x252410a41ab87e6 0x13f40d58017038f)))) (q (q (q (w 0x20cc004850107e2 0x74e033800d0332 0x6da0ecc4410011 0xd9c14c81e580ce) (w 0x3320f9c0e103e3 0xbb441d84f9002e 0xd8c0ce80df09b2 0x7cc0f8835501ba)) (q (w 0x67607184fa819b 0x2f2066c1f1019a 0x4040b641e583ca 0x14fa066c1e5019a) (w 0x1a0f2c22d09c2 0x1220f8c0f1009a 0xfdc13081f38a9e 0x13416d82ca83eb))) (q (q (w 0x8161cb829883f7 0x1644024420781ba 0xbc01c80d48417 0x3ce07981288073) (w 0x148a094c3370091 0x6120f2c1e5045a 0x9da01cc0dd0072 0x7ec150802f0752)) (q (w 0x302017c2db009a 0x40c1428397060e 0x7ee0338054809b 0x362106c0e70015) (w 0x16aa020c04112ca 0x9d4106420f8406 0x2fc3d280528423 0x71417a405381ea))))))) (q (q (q (q (q (q (w 0x72425381a3072a 0x1b205fc3670cae 0x3d60c5851b079a 0x24c0f6811d012d) (w 0x1c009811301ea 0x452049c0670316 0x4c049864503f2 0x62c28d80070292)) (q (w 0x24c0d387fc8127 0x24e05d80b90316 0x264099896d0415 0x4c08a8145023a) (w 0x2662e38048812f 0x25c0a283a1024e 0x8dc11d88930026 0x24c05d8155034e))) (q (q (w 0x1e617e80788127 0x2b203fc07f09e9 0xd0407b83770276 0x4242ae409780ee) (w 0x1d607c807481eb 0x1f5a049c09302ed 0xd0407a40f7841a 0x4ee0ea804881eb)) (q (w 0x44c009803b03cd 0x51610781148077 0x9ac0c780530f5d 0x64011405381ba) (w 0x66c0354155811a 0x2407180dd03a6 0xe0403384f10876 0x1ae3fe80488013)))) (q (q (q (w 0x19c278843b0012 0x38e3f1814c8013 0x260ff800909f5 0xcfc316816d0cc1) (w 0xe4c0e0816c829b 0x240ce80dd029a 0x5360ec800a8013 0x37c0ed80670375)) (q (w 0x2da0bbc009048e 0x1ff403380fd022e 0x5dc1c983950116 0x37400480df048e) (w 0x532004c06709e2 0x2de1a0839303b6 0xe4c06687ef02d9 0x13c400480b70682))) (q (q (w 0x18ea05bc0dd00ce 0xd041c9800b009a 0x37400480b7009b 0x33622d808a816f) (w 0x1aa06fc08d0d21 0x80c08a843b03c6 0x2403384f101ba 0x3740ca826c822f)) (q (w 0x1e8408a4117822e 0x207208bc009022e 0x80406e8183117a 0x8043f38009022e) (w 0x45e00480dd022e 0x35e00480b701ae 0x6e1a1808d0035 0x35c00480dd0289))))) (q (q (q (q (w 0x35c3c180dd0db2 0x35e05b81170762 0x33603380cd09e1 0x12020a2c0b709f5) (w 0x9ac101813703a6 0x14c06b80dd04d2 0x14141d88249028a 0x2405b8117019a)) (q (w 0x17c15b80568013 0x17e1f8851a80a7 0x36409a815b0229 0xa042fc40b780c2) (w 0x1140218277022a 0x640ef8058819b 0xe5c07840d781ba 0x81400480dd01ae))) (q (q (w 0x81a06bc00901ba 0x33c00d41178012 0x33200dc3990f26 0x55405880ab00fa) (w 0x23400d80f10032 0x2406e80d7022e 0x6c1cb81848037 0x36a00dc00901ba)) (q (w 0x1ec10e80df0386 0x2340b9819f022a 0x11406e801900c2 0xd0407881850afe) (w 0x2152066c0090036 0x403180c3016e 0x13c03081a50006 0x61402280dd00b2)))) (q (q (q (w 0x17c024406381e2 0x13c421d825909fa 0x46c10880cd00c6 0x1840bc80030e1a) (w 0x164028804f09de 0x15fc02280dd0032 0xd0400480f1030a 0x7fc03f401b8036)) (q (w 0x14614c804f81c2 0xe4a00dc0090036 0x3c405e83410f26 0xa5c00480dd00fe) (w 0x7fc07040638036 0x18c00c8299016f 0x2402740198012 0x1e4c07b808280c7))) (q (q (w 0xc03e80c10726 0xd0404680ab0036 0x20e00c80dd00c6 0x2ac04180810725) (w 0x18c04683410046 0x8e00c800301ba 0xf3c063821b00c9 0x141431184ff02ea)) (q (w 0x1a6416680010902 0x5e415a82b704de 0x4d408a815b124e 0x9dc02981550162) (w 0xba428081df0296 0x6404680ab00fa 0x3c400d81850532 0x84401180dd0012)))))) (q (q (q (q (q (w 0xc0a5869904ee 0x234055807d05b6 0x61414c801901ba 0x6c004802301e2) (w 0x13f40bc81ca80c7 0x374008828700a6 0x14042bf8019059a 0xa64031833d05d2)) (q (w 0x2400d802301e2 0x140440e82148023 0xa64031833d05d2 0x2400d802301e2) (w 0xe6c14f83c28103 0x43c00783bf0766 0xf4c0de824f00a6 0xfc406a84ff00f6))) (q (q (w 0x61400c80dd0186 0xb6c27b82b70526 0x3c419e82e90a02 0x13f402f80010a0a) (w 0x15dc15a847b0102 0x15fc00880030036 0x24011829900c6 0x4840f480a8801f)) (q (w 0x2414c808d00be 0xa1c19681050046 0x354051844f09fa 0x2d412681150186) (w 0x3c21381d70c86 0x614001800101ba 0xadc2bb832f011a 0xcf417485010afe)))) (q (q (q (w 0x8c078829900c6 0x2a2007c0090036 0x140410a84fd024e 0x18c19e80f105d2) (w 0x8c00782990036 0x64437740118012 0x116c10a801109fa 0xc007823f0a0a)) (q (w 0xba4280808d030a 0x3c414c8063067a 0x3e004801b0046 0xcb4073803b0151) (w 0x116c10a84fd050e 0x23400184810a0a 0xcf41748501056a 0x3c06d80a301e2))) (q (q (w 0x15fc15b80dd0aee 0xa6403181850036 0x3c03280090046 0x18c2bb857f056e) (w 0x6c0118299030a 0x600480dd0002 0x3cc06c807b0379 0x5043c94003807e)) (q (w 0x3e0ee83930016 0x13ca008c009016d 0x7940ab84f1035e 0x440e481ff00e6) (w 0x76414740118012 0x4403f834101ba 0x193417a40198012 0x64278808f0b3e))))) (q (q (q (q (w 0x1fc05e8341038a 0x4600480dd0022 0x13dc16682c11159 0xa2c000828904f2) (w 0x93412581148033 0xf4c1e282408037 0x14141f884ff053e 0x8e280821509fa)) (q (w 0x427e821501e9 0x6a01dc0090532 0x13c401d84810d12 0x15dc0c280230116) (w 0xad419e80f105d2 0x8e00482990afe 0x13cc011808f0151 0x24008829909ee))) (q (q (w 0xee07583228047 0x8c14c871f0151 0x7d400c80090022 0x14da00cc2710023) (w 0x10a40e8810d044e 0x14e09280a88047 0x14141fb80af0015 0xa0a02fc1f30e1e)) (q (w 0x1a405440638686 0xaf41e883c509de 0x1bc27f82a7053e 0x13cc06484f7000a) (w 0x17c02280d50cf2 0x4406e806304ee 0x1dc0f985e70112 0x1e24013837680bf)))) (q (q (q (w 0x17c0788341012e 0x224000800901ba 0x9e004808900e2 0x7d402fc0c90015) (w 0xee189803a80c7 0x1961e2819309dd 0x9dc15e83d101da 0x75c0e780ad0076)) (q (w 0x13fc00d8115053e 0xfc400e801f02b6 0xac018805900ba 0x4406e80d50072) (w 0x7cc0fa84f709e6 0x40138007007e 0x2400c80f1030a 0xbca015c0c900c6))) (q (q (w 0x62402384ef07e2 0x274030805902f2 0x7cc279801101ba 0x40138007007e) (w 0x614015807b01e2 0x2c201dc0090032 0x1a600e8061026a 0x6f40b080d100b9)) (q (w 0x9dc034801b022a 0x37401d832b04fe 0x1c01f81f30022 0x18c0788001004e) (w 0x614015807d00f6 0x206a01dc0090032 0x7c08a827702ba 0xc402c805d003a))))))))) (q (q (q (q (q (q (q (w 0x1ec03e803b023e 0x1c01f80630056 0x37400c818501e2 0x9c00880010012) (w 0x36c01881b88033 0x3c40c280dd023e 0x7c1fb805e803f 0x1c01f81f30022)) (q (w 0x3c40c28001004e 0x7e00480190682 0xd5438785c10a09 0x238c27f402b830a) (w 0x5ec00183d107ae 0x13cc06e802b057a 0xe0788185007e 0xfc40bd894309fd))) (q (q (w 0x13dc27780030016 0x7c401a804b0062 0x13cc0f98011008e 0x1c19e834304ee) (w 0x3c40c28001004e 0x88c00480190682 0x1941f1402b803e 0x13fc15e829f07a2)) (q (w 0xfc00583f10072 0x2427b80f1030a 0x241e880228063 0xfc01c82bc8047) (w 0x13ba01cc0f1030a 0x1db406580530006 0x141401880230072 0x284053815b0036)))) (q (q (q (w 0x17427b801d013e 0x88c01583f700b2 0x1c13b803f003e 0xd0c0c280f109e6) (w 0x9c00c8341067a 0x44000800901ba 0x2524004805103e6 0xfc00580d88007)) (q (w 0xc06e80bb07e6 0x2e403b80748023 0xc0008007018a 0x6600481850532) (w 0x116c1f881ad09f9 0x3c4008823f0a0a 0x6405d813109e2 0x460018009030a))) (q (q (w 0x1834074827f09f9 0x5e409c857f04ee 0x13c406e8061057a 0x11c04284ef0126) (w 0x45400e82a500fa 0x2c08f823b046e 0x14000803d03e2 0x61400c803f0176)) (q (w 0x2407882990006 0x6c166813e8037 0x11c00884ff07c6 0x47c11f823b09ee) (w 0x401e81f10016 0x6401f80bb000a 0x240c2800301e2 0xba40cf80608037))))) (q (q (q (q (w 0x1f408a801d0036 0x47c152823b046e 0x37401e81f10016 0x2ec00282990002) (w 0x61400c803f0006 0x34a002c00901e2 0x141200dc07b046e 0x88c11f829d08e2)) (q (w 0x1f416d800b023e 0x67c09a85010166 0x45400e802d00b2 0x4427f81470066) (w 0x2ec078803f0036 0x2414c81850032 0x2ca00fc0dd0006 0x29409a82db00fa))) (q (q (w 0x8e00e805900ae 0x1f4017827d04ed 0x36406980410016 0xd401181150476) (w 0x4400d801f000a 0x37400c80bb007e 0x3c40c282990006 0x51c10f40058012)) (q (w 0x8ec12a80070176 0xc00080dd0086 0x2407881850532 0x6610f80028023) (w 0x8fc28280af0009 0x7e00481850006 0x8e0d9808f0ea9 0x61405d801f0031)))) (q (q (q (w 0x8a00cc0030012 0x3c414c80dd0526 0x141200fc0050012 0xacc08f823f0c46) (w 0x140403e801f04ee 0x67c09a82cd0166 0x13fc34b805902f2 0x640a78033005a)) (q (w 0x2ec00d8115003a 0x61414c800301ba 0x44002800901e2 0x73409a8152800b) (w 0x6c06a8115003a 0x1c05c808900ee 0xc00080dd000a 0x2407881850532))) (q (q (w 0x6d403c40058022 0xa0c00e8277022a 0x7dc05c808900ee 0xfc02280070afe) (w 0x6140788011000a 0x400480dd0532 0x26c02740018006 0x2001c0090002)) (q (w 0x55c0db400583fe 0x16004800500e6 0x2f41a0800f072d 0x400184c7000a) (w 0x14e2000c00901ba 0x822001c53f030e 0x401440058446 0x1fdc32b83488013)))))) (q (q (q (q (q (w 0xd9c0e481ff01f6 0x46048805a801f 0xcac19180f90129 0xd9c0cd80fc8033) (w 0x2524024401b80ce 0x7e0338833003b 0x13c400f81d50115 0x59c1fe401f80ce)) (q (w 0x9e09184ee8047 0x13ba015c16702c9 0x427c402d82d6 0xc60978114805f) (w 0x1402019c01f09e9 0xb44012403587d2 0xb441da82908073 0x13f428081f509ee))) (q (q (w 0x140427d83f10302 0x153a019c1fd0066 0xcc0ea80490482 0x13ec0ea80388077) (w 0xec27a84f70a02 0xce0fa801f0066 0xe6080816d11bd 0x90401dc54f0039)) (q (w 0x13641128142807b 0xe601c81ff0b0e 0x22b401c87c90b2d 0x140427984f50302) (w 0xec01981f50b8e 0x7601e801f003a 0x4ea00fc1c709f9 0x7400085c707e2)))) (q (q (q (w 0xec1f58501003e 0x7e0bc810a803b 0x72019c22f0039 0x53c00e40398292) (w 0xf611f801c8077 0x7201fc1130039 0x4cc00e40418232 0x1163a8801c8087)) (q (w 0x72023c6e50039 0x201c00e404b8e5e 0x1460a8801c809f 0x72029c9510039) (w 0x49c00e402b8056 0xde01b801c80af 0x7202cc0e50039 0x5400e405b837e))) (q (q (w 0x1760c6801c802b 0x7202fc06d0039 0x5bc00e4017802e 0xb6016801c80c3) (w 0x72009c0130039 0x2fc00e40638ede 0x1a6049801c80cb 0x15200ec1710039)) (q (w 0x7f428d406d8a36 0x166427a406f80aa 0x7f40f0407189e2 0xb4321407582b2) (w 0x9c0088007006e 0x17c02882bf027a 0xe8403a8015007e 0x13e2008c06f03fa))))) (q (q (q (q (w 0x90400840278486 0xb607f80628023 0x14da028c21309e9 0x57a010c0670042) (w 0x6a428083f11092 0x140202fc0110532 0xfa402f40639092 0xe440b4801880bf)) (q (w 0x6a403184f48033 0x1740d0800e80c7 0x3e064807300fe 0x17c00783e900c5) (w 0x7bc009405d8022 0x42010c02102be 0x14042c3805f9092 0x8606482990042))) (q (q (w 0x13d42c3800f00bd 0xfa41f880210a02 0x17c01a400f80ba 0xa010c4f50b0e) (w 0x84017800f07e2 0x161c0cb817c8007 0x164400184fd0a02 0xfa40108001005e)) (q (w 0x3e0f0800387e2 0x17240f040218b92 0x153c42482ba806b 0x8401f80110486) (w 0x13d400782990192 0x452007c00f0b8e 0x16c021802b023a 0x41c316831d01c6)))) (q (q (q (w 0x164020813d01ee 0x4400e83eb0fc6 0x2122015c0c9007e 0xac280803f0486) (w 0x10600880010192 0x15c0038005006d 0x14040c0801d0046 0x4400080c90056)) (q (w 0x3c001802109ea 0x6001851b0132 0xafc00a806d07ee 0x606480030002) (w 0x19c1f883e902c5 0x21f400c40038002 0xf5c1e5862d0096 0x19c00d800b008e))) (q (q (w 0x324000801707e2 0x66400040038006 0x19c07740038006 0x1600183f10002) (w 0x403385c90251 0xfdc001c0050006 0x1241308002800b 0x403380050b2a)) (q (w 0x140402880108003 0x21c009812c8007 0x1600080c90aba 0x60408482190025) (w 0xfc400284f509f6 0x44064800300c2 0xfc43fe81f28007 0xe1f48003000b))))))) (q (q (q (q (w 0x724257817f00e1 0x4427a80030002 0x1282003c83300d6 0x12bc16a82c5004e) (w 0xb4c27a84fd0a02 0x40e483f10f8e 0x5400183e9007e 0x1400880c9000e)) (q (w 0xf5400684808007 0x13ec13984fc800b 0x1428084f507e2 0x13c40648073007a) (w 0x111c0358003005e 0x16001802f09e2 0xc2003c9170001 0x1c02181e70362))) (q (q (w 0xfc034803b0072 0x1aa003c0010192 0x13c4002844700ca 0x3740178073000e) (w 0xe00080c90006 0x16278843b03c2 0x1e28084450049 0xafc00383250091)) (q (w 0x13ec00880c9002a 0xc002851b09ea 0x1c21c802e800f 0x1e001851b0092) (w 0x32400a82bf0081 0x1c002851b0132 0xd2001c4f50006 0x16001806707e2)))) (q (q (q (w 0xf442d3801f009d 0x14040d58047008a 0x5c06483e90552 0x1b40008003005a) (w 0x160018067000a 0xfcc1fb851b03f5 0x1e8a002c003000a 0x1e8402981150066)) (q (w 0x1e000800301fe 0x19c1f8800501dd 0x7ac088400b8006 0x24ec12885b6801b) (w 0x19c280800d0256 0x1f24001800b000a 0x152003c0070022 0xc033800707d6))) (q (q (w 0x1e002800b066e 0xc00380670011 0xfdc002800b066e 0x7cc00287fc800f) (w 0x5c3fe4005800e 0x3240028103009a 0x13401480030002 0x1408180670192)) (w 0x30002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h79 h95 h109 h119 h123 h124 h128 h136
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u60 := (R (R (R Z3979 u15 15) u79 79) u124 124)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1432,(R (R Z2880 u55 55) u184 184),(R u65 Z24 65)⟩,⟨(R Z510 u66 66),Z1781,(R (R Z3227 u125 125) u128 128),(R Z510 u66 66)⟩,⟨Z821,(R (R Z2112 u97 97) u109 109),(R (R Z3977 u15 15) u79 79),Z821⟩,⟨Z1191,Z2435,Z1191,Z1191⟩⟩,⟨⟨Z186,(R (R Z1499 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z186⟩,⟨Z606,Z1882,(R u63 Z3273 63),Z606⟩,⟨Z953,Z2211,Z4049,Z953⟩,⟨Z1228,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1228,Z1228⟩⟩,⟨⟨Z282,Z1538,(R u63 Z3031 63),Z282⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1979 u55 55) u167 167),Z3914,(R (R Z668 u79 79) u109 109)⟩,⟨Z1023,Z2256,Z4103,Z1023⟩,⟨(R Z1282 u81 81),Z2700,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z405,Z1644,(R u63 (R u45 Z3136 45) 63),Z405⟩,⟨Z789,Z2045,Z3946,Z789⟩,⟨(R u82 Z1120 82),Z2368,Z4140,(R u82 Z1120 82)⟩,⟨Z1381,(R Z2800 u114 114),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1446 u124 124),(R u119 Z2886 119),(R u65 Z116 65)⟩,⟨Z542,(R Z1795 u97 97),(R u63 Z3237 63),Z542⟩,⟨(R Z825 u79 79),(R u98 Z2151 98),Z4022,(R Z825 u79 79)⟩,⟨Z1211,(R Z2460 u176 176),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z221 65),Z1510,(R u60 Z2966 60),(R u65 Z221 65)⟩,⟨Z612,Z1905,Z3641,Z612⟩,⟨(R Z964 u81 81),(R Z2220 u123 123),Z4056,(R Z964 u81 81)⟩,⟨Z1232,(R (R Z2619 u55 55) u179 179),Z1232,Z1232⟩⟩,⟨⟨Z310,Z1542,(R u60 Z3073 60),Z310⟩,⟨Z706,(R u119 Z1990 119),Z3923,Z706⟩,⟨Z1058,(R Z2273 u124 124),Z4110,Z1058⟩,⟨(R u82 Z1319 82),(R u119 Z2727 119),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1655 u95 95) u128 128),(R u63 (R u45 Z3140 45) 63),(R u65 Z443 65)⟩,⟨Z793,Z2053,Z3956,Z793⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2374,Z4157,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R Z1391 u123 123),(R u127 (R u119 Z2834 119) 127),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1471 u31 31) u157 157),Z2901,(R u65 Z127 65)⟩,⟨Z554,(R u98 Z1829 98),(R u63 (R u60 Z3265 60) 63),Z554⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z4034,(R u82 Z907 82)⟩,⟨Z1217,(R (R Z2482 u111 111) u128 128),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z231 65),Z1528,(R (R Z3015 u114 114) u124 124),(R u65 Z231 65)⟩,⟨Z616,(R u98 Z1938 98),Z3900,Z616⟩,⟨(R u82 Z999 82),(R u60 Z2229 60),Z4062,(R u82 Z999 82)⟩,⟨Z1262,(R u119 Z2639 119),Z1262,Z1262⟩⟩,⟨⟨Z333,Z1551,(R (R u60 Z3093 60) u188 188),Z333⟩,⟨Z716,Z2019,Z3934,Z716⟩,⟨(R Z1071 u81 81),(R (R u45 Z2300 45) u173 173),Z4119,(R Z1071 u81 81)⟩,⟨(R u82 Z1328 82),Z2753,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1735 98),(R Z3201 u190 190),(R u65 Z450 65)⟩,⟨Z797,Z2057,(R (R Z3964 u15 15) u79 79),Z797⟩,⟨Z1156,(R Z2378 u109 109),Z4162,Z1156⟩,⟨(R u60 Z1401 60),(R u127 (R u119 Z2843 119) 127),(R u60 Z1401 60),(R u60 Z1401 60)⟩⟩⟩,⟨⟨⟨Z172,(R Z1494 u95 95),Z2947,Z172⟩,⟨(R Z564 u79 79),(R u98 Z1839 98),(R u63 (R u60 Z3269 60) 63),(R Z564 u79 79)⟩,⟨Z935,(R Z2196 u171 171),Z4041,Z935⟩,⟨Z1224,(R Z2487 u128 128),Z1224,Z1224⟩⟩,⟨⟨(R u65 Z238 65),Z1533,(R u63 (R u60 Z3024 60) 63),(R u65 Z238 65)⟩,⟨Z650,(R u98 Z1948 98),Z3907,Z650⟩,⟨(R u82 Z1009 82),(R u60 Z2242 60),Z4073,(R u82 Z1009 82)⟩,⟨Z1273,(R (R Z2694 u114 114) u124 124),Z1273,Z1273⟩⟩,⟨⟨Z401,(R (R Z1629 u31 31) u160 160),(R u63 Z3126 63),Z401⟩,⟨Z721,Z2039,(R (R Z3940 u15 15) u79 79),Z721⟩,⟨(R u82 Z1109 82),(R u45 Z2333 45),Z4135,(R u82 Z1109 82)⟩,⟨Z1341,Z2788,Z1341,Z1341⟩⟩,⟨⟨Z489,Z1746,Z3223,Z489⟩,⟨Z817,(R u45 Z2076 45),(R (R Z3970 u15 15) u79 79),Z817⟩,⟨Z1182,(R u63 Z2390 63),Z1182,Z1182⟩,⟨Z1423,(R u127 (R u119 Z2850 119) 127),Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1437,(R (R Z2881 u55 55) u184 184),(R u65 Z25 65)⟩,⟨Z512,Z1789,(R u63 Z3232 63),Z512⟩,⟨Z822,(R (R Z2115 u97 97) u109 109),(R (R Z3978 u15 15) u79 79),Z822⟩,⟨Z1192,(R Z2456 u176 176),Z1192,Z1192⟩⟩,⟨⟨(R Z188 u66 66),Z1500,(R (R Z2961 u123 123) u125 125),(R Z188 u66 66)⟩,⟨Z607,(R (R Z1899 u97 97) u109 109),(R u63 Z3274 63),Z607⟩,⟨Z960,(R (R Z2217 u111 111) u123 123),Z4050,Z960⟩,⟨Z1229,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1229,Z1229⟩⟩,⟨⟨Z287,Z1539,(R u63 Z3035 63),Z287⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1982 u55 55) u167 167),Z3917,(R (R Z670 u79 79) u109 109)⟩,⟨Z1038,Z2258,Z4105,Z1038⟩,⟨(R Z1285 u81 81),(R (R Z2721 u55 55) u181 181),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z434 65),Z1646,(R u63 Z3137 63),(R u65 Z434 65)⟩,⟨Z790,Z2046,Z3949,Z790⟩,⟨(R u82 Z1121 82),Z2369,Z4153,(R u82 Z1121 82)⟩,⟨(R Z1388 u95 95),(R Z2801 u114 114),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1447,(R u119 Z2888 119),(R u65 Z117 65)⟩,⟨Z546,(R u98 Z1826 98),(R u63 Z3239 63),Z546⟩,⟨(R Z826 u79 79),(R u98 Z2154 98),Z4028,(R Z826 u79 79)⟩,⟨Z1213,Z2472,Z1213,Z1213⟩⟩,⟨⟨(R u65 Z225 65),Z1512,Z2997,(R u65 Z225 65)⟩,⟨Z613,(R u98 Z1932 98),Z3895,Z613⟩,⟨(R Z966 u81 81),(R (R Z2221 u111 111) u123 123),Z4059,(R Z966 u81 81)⟩,⟨Z1233,(R u119 Z2632 119),Z1233,Z1233⟩⟩,⟨⟨Z329,Z1545,(R u60 Z3079 60),Z329⟩,⟨Z707,(R Z2006 u111 111),Z3924,Z707⟩,⟨Z1063,(R Z2275 u124 124),Z4113,Z1063⟩,⟨(R u82 Z1322 82),(R u119 Z2730 119),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1656 u95 95) u128 128),(R Z3198 u190 190),(R u65 Z446 65)⟩,⟨Z794,Z2054,Z3957,Z794⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2375,Z4158,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2837 119) 127),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1473 u31 31) u157 157),(R Z2911 u128 128),(R u65 Z128 65)⟩,⟨Z558,(R u98 Z1836 98),(R u63 Z3266 63),Z558⟩,⟨(R u82 Z910 82),Z2166,Z4035,(R u82 Z910 82)⟩,⟨Z1218,(R (R Z2484 u111 111) u128 128),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z232 65),Z1529,(R (R Z3017 u114 114) u124 124),(R u65 Z232 65)⟩,⟨Z617,(R u98 Z1942 98),Z3902,Z617⟩,⟨(R u82 Z1000 82),(R u60 Z2233 60),Z4064,(R u82 Z1000 82)⟩,⟨Z1265,(R Z2644 u123 123),Z1265,Z1265⟩⟩,⟨⟨(R Z352 u79 79),Z1552,(R (R u60 Z3094 60) u188 188),(R Z352 u79 79)⟩,⟨Z718,Z2020,Z3935,Z718⟩,⟨(R Z1072 u81 81),(R (R u45 Z2301 45) u173 173),Z4120,(R Z1072 u81 81)⟩,⟨(R u82 Z1329 82),Z2755,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1736 98),Z3220,(R u65 Z452 65)⟩,⟨Z814,Z2058,(R (R Z3965 u15 15) u79 79),Z814⟩,⟨(R u119 Z1159 119),(R Z2379 u109 109),Z4164,(R u119 Z1159 119)⟩,⟨(R u60 Z1404 60),(R u127 (R u119 Z2846 119) 127),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨Z176,(R (R Z1495 u95 95) u125 125),Z2948,Z176⟩,⟨Z565,Z1850,(R u63 (R u60 Z3270 60) 63),Z565⟩,⟨Z948,Z2198,Z4044,Z948⟩,⟨Z1225,Z2488,Z1225,Z1225⟩⟩,⟨⟨(R u65 Z239 65),Z1534,(R u63 (R u60 Z3025 60) 63),(R u65 Z239 65)⟩,⟨Z652,(R u98 Z1949 98),Z3909,Z652⟩,⟨(R u82 Z1010 82),Z2250,Z4074,(R u82 Z1010 82)⟩,⟨Z1274,(R (R Z2695 u114 114) u124 124),Z1274,Z1274⟩⟩,⟨⟨Z402,(R (R Z1630 u31 31) u160 160),(R u63 (R u45 Z3127 45) 63),Z402⟩,⟨Z723,Z2041,Z3943,Z723⟩,⟨(R u82 Z1113 82),(R u45 Z2339 45),Z4136,(R u82 Z1113 82)⟩,⟨(R (R Z1363 u31 31) u155 155),Z2793,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z497,Z1763,(R (R Z3224 u125 125) u128 128),Z497⟩,⟨Z818,Z2093,(R (R Z3972 u15 15) u79 79),Z818⟩,⟨Z1184,(R u63 (R u45 Z2394 45) 63),Z1184,Z1184⟩,⟨Z1425,(R u127 (R u119 Z2852 119) 127),Z1425,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1442 u124 124),(R (R Z2883 u55 55) u184 184),(R u65 Z28 65)⟩,⟨Z522,Z1790,(R u63 Z3233 63),Z522⟩,⟨Z823,(R u98 Z2145 98),(R (R Z3980 u15 15) u79 79),Z823⟩,⟨Z1202,(R Z2458 u176 176),Z1202,Z1202⟩⟩,⟨⟨(R Z189 u66 66),Z1503,(R (R Z2964 u123 123) u125 125),(R Z189 u66 66)⟩,⟨Z610,(R (R Z1903 u97 97) u109 109),Z3328,Z610⟩,⟨Z961,(R Z2218 u111 111),Z4053,Z961⟩,⟨Z1230,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1230,Z1230⟩⟩,⟨⟨Z288,Z1540,(R u63 Z3036 63),Z288⟩,⟨Z701,(R (R Z1983 u55 55) u167 167),Z3918,Z701⟩,⟨Z1051,Z2262,Z4108,Z1051⟩,⟨(R Z1286 u81 81),(R (R Z2724 u55 55) u181 181),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z437 65),Z1649,(R u63 (R u45 Z3138 45) 63),(R u65 Z437 65)⟩,⟨Z791,Z2051,Z3950,Z791⟩,⟨Z1126,Z2370,Z4154,Z1126⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2802 u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1469 u31 31) u157 157),(R u119 Z2889 119),(R u65 Z125 65)⟩,⟨Z547,(R u98 Z1827 98),(R u63 Z3242 63),Z547⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2157 98),Z4030,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1214,Z2474,Z1214,Z1214⟩⟩,⟨⟨(R u65 Z226 65),Z1516,Z2998,(R u65 Z226 65)⟩,⟨Z614,(R u98 Z1936 98),Z3896,Z614⟩,⟨(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),Z4060,(R u82 Z997 82)⟩,⟨Z1235,(R u119 Z2633 119),Z1235,Z1235⟩⟩,⟨⟨Z330,Z1546,(R u60 Z3081 60),Z330⟩,⟨Z713,Z2011,Z3925,Z713⟩,⟨Z1064,(R (R u45 Z2297 45) u173 173),Z4115,Z1064⟩,⟨(R u82 Z1323 82),(R u119 Z2739 119),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1657 u95 95) u128 128),(R Z3199 u190 190),(R u65 Z447 65)⟩,⟨Z795,Z2055,Z3960,Z795⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2376 u109 109),Z4159,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2840 119) 127),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1481,Z2912,(R u65 Z129 65)⟩,⟨(R Z559 u79 79),(R u98 Z1837 98),(R u63 Z3267 63),(R Z559 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2193 u171 171),Z4038,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1222,(R (R Z2485 u111 111) u128 128),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z233 65),Z1530,(R u63 (R u60 Z3019 60) 63),(R u65 Z233 65)⟩,⟨Z618,(R u98 Z1943 98),Z3903,Z618⟩,⟨(R u82 Z1007 82),(R u60 Z2235 60),Z4067,(R u82 Z1007 82)⟩,⟨Z1267,(R u60 Z2652 60),Z1267,Z1267⟩⟩,⟨⟨Z396,Z1606,(R (R u60 Z3096 60) u188 188),Z396⟩,⟨Z719,Z2021,Z3936,Z719⟩,⟨(R u82 Z1103 82),Z2329,Z4121,(R u82 Z1103 82)⟩,⟨(R u82 Z1331 82),Z2781,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z455,(R u98 Z1739 98),Z3221,Z455⟩,⟨Z815,Z2060,(R (R Z3966 u15 15) u79 79),Z815⟩,⟨(R u119 Z1168 119),(R Z2380 u109 109),Z4166,(R u119 Z1168 119)⟩,⟨(R u60 Z1413 60),(R u127 (R u119 Z2847 119) 127),(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1496 u95 95) u125 125),Z2958,Z184⟩,⟨Z593,Z1852,(R u63 (R u60 Z3271 60) 63),Z593⟩,⟨Z951,Z2200,Z4045,Z951⟩,⟨Z1226,Z2499,Z1226,Z1226⟩⟩,⟨⟨Z244,Z1535,(R u63 Z3029 63),Z244⟩,⟨(R (R Z666 u79 79) u109 109),Z1955,Z3912,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),Z2253,Z4075,(R u82 Z1011 82)⟩,⟨Z1277,(R (R Z2697 u114 114) u124 124),Z1277,Z1277⟩⟩,⟨⟨Z403,(R (R Z1631 u31 31) u160 160),(R u63 Z3128 63),Z403⟩,⟨Z777,Z2042,Z3944,Z777⟩,⟨(R u82 Z1115 82),Z2345,Z4137,(R u82 Z1115 82)⟩,⟨(R (R Z1366 u31 31) u155 155),Z2794,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨Z498,Z1777,(R (R Z3225 u125 125) u128 128),Z498⟩,⟨Z819,Z2094,(R (R Z3975 u15 15) u79 79),Z819⟩,⟨Z1187,(R u63 (R u45 Z2396 45) 63),Z1187,Z1187⟩,⟨Z1426,(R u119 Z2855 119),Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1444 u124 124),(R (R Z2884 u55 55) u184 184),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z541,Z1792,(R u63 Z3235 63),Z541⟩,⟨(R Z824 u79 79),(R u98 Z2148 98),Z4019,(R Z824 u79 79)⟩,⟨Z1210,(R Z2459 u176 176),Z1210,Z1210⟩⟩,⟨⟨(R Z190 u66 66),Z1504,Z2965,(R Z190 u66 66)⟩,⟨Z611,(R (R Z1904 u97 97) u109 109),Z3496,Z611⟩,⟨Z963,(R (R Z2219 u111 111) u123 123),Z4054,Z963⟩,⟨Z1231,(R (R Z2616 u55 55) u179 179),Z1231,Z1231⟩⟩,⟨⟨Z300,Z1541,(R u63 Z3037 63),Z300⟩,⟨Z704,(R u119 Z1987 119),(R (R Z3919 u15 15) u79 79),Z704⟩,⟨Z1057,Z2267,Z4109,Z1057⟩,⟨(R u82 Z1316 82),(R (R Z2726 u55 55) u181 181),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1654 u95 95) u128 128),(R u63 Z3139 63),(R u65 Z440 65)⟩,⟨Z792,Z2052,Z3952,Z792⟩,⟨Z1129,Z2371,Z4155,Z1129⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2804 u114 114),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1470 u31 31) u157 157),(R u119 Z2895 119),(R u65 Z126 65)⟩,⟨Z548,(R u98 Z1828 98),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z548⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z4033,(R u82 Z906 82)⟩,⟨Z1216,Z2476,Z1216,Z1216⟩⟩,⟨⟨(R u65 Z227 65),Z1527,(R (R Z3013 u114 114) u124 124),(R u65 Z227 65)⟩,⟨Z615,(R u98 Z1937 98),(R (R Z3897 u15 15) u79 79),Z615⟩,⟨(R u82 Z998 82),Z2223,Z4061,(R u82 Z998 82)⟩,⟨Z1248,Z2636,Z1248,Z1248⟩⟩,⟨⟨Z332,Z1548,(R (R u60 Z3092 60) u188 188),Z332⟩,⟨Z715,Z2016,Z3928,Z715⟩,⟨Z1069,(R (R u45 Z2299 45) u173 173),Z4118,Z1069⟩,⟨(R u82 Z1325 82),(R Z2751 u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z449 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3200 u190 190),(R u65 Z449 65)⟩,⟨Z796,Z2056,(R (R Z3963 u15 15) u79 79),Z796⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2377 u109 109),Z4161,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1394,(R u127 (R u119 Z2841 119) 127),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1490,Z2946,(R u65 Z130 65)⟩,⟨(R Z560 u79 79),(R u98 Z1838 98),(R u63 Z3268 63),(R Z560 u79 79)⟩,⟨Z917,(R Z2195 u171 171),Z4039,Z917⟩,⟨Z1223,(R (R Z2486 u111 111) u128 128),Z1223,Z1223⟩⟩,⟨⟨(R u65 Z237 65),Z1532,(R u63 (R u60 Z3023 60) 63),(R u65 Z237 65)⟩,⟨(R u45 Z628 45),(R u98 Z1944 98),Z3906,(R u45 Z628 45)⟩,⟨(R u82 Z1008 82),(R u60 Z2240 60),Z4070,(R u82 Z1008 82)⟩,⟨Z1268,Z2692,Z1268,Z1268⟩⟩,⟨⟨Z400,(R (R Z1628 u31 31) u160 160),(R u63 Z3125 63),Z400⟩,⟨Z720,Z2031,Z3939,Z720⟩,⟨(R u82 Z1107 82),(R u45 Z2332 45),Z4123,(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),Z2787,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z486,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3222,Z486⟩,⟨Z816,Z2064,(R (R Z3969 u15 15) u79 79),Z816⟩,⟨(R Z1176 u95 95),(R u63 (R u45 Z2385 45) 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1421,(R u127 (R u119 Z2849 119) 127),Z1421,Z1421⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1497 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z185⟩,⟨Z600,(R u45 Z1866 45),(R u63 Z3272 63),Z600⟩,⟨Z952,Z2205,Z4046,Z952⟩,⟨Z1227,Z2525,Z1227,Z1227⟩⟩,⟨⟨Z275,Z1536,(R u63 Z3030 63),Z275⟩,⟨(R (R Z667 u79 79) u109 109),Z1958,Z3913,(R (R Z667 u79 79) u109 109)⟩,⟨Z1021,Z2254,Z4078,Z1021⟩,⟨Z1280,(R (R Z2699 u114 114) u124 124),Z1280,Z1280⟩⟩,⟨⟨Z404,Z1643,(R u63 Z3135 63),Z404⟩,⟨Z788,Z2044,Z3945,Z788⟩,⟨(R u82 Z1119 82),Z2367,Z4138,(R u82 Z1119 82)⟩,⟨Z1370,Z2799,Z1370,Z1370⟩⟩,⟨⟨(R Z509 u66 66),Z1780,(R (R Z3226 u125 125) u128 128),(R Z509 u66 66)⟩,⟨Z820,Z2106,(R (R Z3976 u15 15) u79 79),Z820⟩,⟨Z1190,(R u63 Z2399 63),Z1190,Z1190⟩,⟨Z1428,Z2859,Z1428,Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
