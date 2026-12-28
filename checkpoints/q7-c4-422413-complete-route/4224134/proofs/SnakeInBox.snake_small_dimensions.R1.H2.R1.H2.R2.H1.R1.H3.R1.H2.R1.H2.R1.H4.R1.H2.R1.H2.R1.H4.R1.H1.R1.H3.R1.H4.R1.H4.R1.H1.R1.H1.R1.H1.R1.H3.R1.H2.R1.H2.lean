import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1552437 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 120960977551514) (lf 141838208024582) (lf 141838208024582)) (node (lf 3959644171) (lf 7449960495) (lf 3959644171) (lf 3959644171)) (node (lf 96768768688270) (lf 3457327) (lf 96768768688270) (lf 96768768688270)) (lf 58829979639883)) (node (node (lf 80396297311661228071944203) (lf 139103053766813) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 19193397262) (lf 8389615707) (lf 19193397262) (lf 19193397262)) (node (lf 2007225) (lf 3162439) (lf 2007225) (lf 2007225)) (lf 61028331806791)) (node (node (lf 5301739535) (lf 123709823778976) (lf 5301739535) (lf 5301739535)) (node (lf 15100813457) (lf 1007727) (lf 15100813457) (lf 15100813457)) (node (lf 102816283967642) (lf 3457387) (lf 102816283967642) (lf 102816283967642)) (lf 123709085556881)) (node (node (lf 12013756563) (lf 109412288176133265261609002) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 3326221) (lf 129205167055019) (lf 129205167055019)) (node (lf 12349472928) (lf 3473791) (lf 12349472928) (lf 12349472928)) (lf 14564368533))) (node (node (node (lf 9799024774) (lf 53332555817037) (lf 9799024774) (lf 9799024774)) (node (lf 120409073868939) (lf 15906513073) (lf 120409073868939) (lf 120409073868939)) (node (lf 26941189333009) (lf 3424567) (lf 26941189333009) (lf 26941189333009)) (lf 129207314768011)) (node (node (lf 13624270987) (lf 123709890863261) (lf 13624270987) (lf 13624270987)) (node (lf 2214830097) (lf 8255135803) (lf 2214830097) (lf 2214830097)) (node (lf 20804206630) (lf 3293523) (lf 20804206630) (lf 20804206630)) (lf 113813011087502)) (node (node (lf 113811198697611) (lf 1908963) (lf 113811198697611) (lf 113811198697611)) (node (lf 3154452519) (lf 1056865) (lf 3154452519) (lf 3154452519)) (node (lf 1548475) (lf 3482023) (lf 1548475) (lf 1548475)) (lf 15101206673)) (node (node (lf 46731190542357) (lf 129758144512202) (lf 46731190542357) (lf 46731190542357)) (node (lf 128655344099466) (lf 3391773) (lf 128655344099466) (lf 128655344099466)) (node (lf 1745101) (lf 1179664) (lf 1745101) (lf 1745101)) (lf 1777753))) (node (node (node (lf 10134610055) (lf 68725718605853) (lf 10134610055) (lf 10134610055)) (node (lf 1286173) (lf 15570960560) (lf 1286173) (lf 1286173)) (node (lf 1466419) (lf 3506491) (lf 1466419) (lf 1466419)) (lf 6241787981)) (node (node (lf 15944059559947) (lf 8265136760400524181660) (lf 15944059559947) (lf 15944059559947)) (node (lf 6509830161) (lf 139104664527069) (lf 6509830161) (lf 6509830161)) (node (lf 1531963) (lf 3318163) (lf 1531963) (lf 1531963)) (lf 123709085573325)) (node (node (lf 1187857) (lf 1859783) (lf 1187857) (lf 1187857)) (node (lf 11678310534) (lf 3326211) (lf 11678310534) (lf 11678310534)) (node (lf 16980091067) (lf 3449251) (lf 16980091067) (lf 16980091067)) (lf 1744981)) (node (node (lf 1253401) (lf 68726792478765) (lf 1253401) (lf 1253401)) (node (lf 61026184060967) (lf 3473695) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893181639) (lf 1277980) (lf 13893181639) (lf 13893181639)) (lf 6510288921))) (node (node (node (lf 13745036271623) (lf 123709890977997) (lf 13745036271623) (lf 13745036271623)) (node (lf 8117414157133615890572) (lf 1693423836420964440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515699) (lf 3178821) (lf 1515699) (lf 1515699)) (lf 15906480331)) (node (node (lf 112159850864778) (lf 12987084341976047943712) (lf 112159850864778) (lf 112159850864778)) (node (lf 10805813393) (lf 139104597278908) (lf 10805813393) (lf 10805813393)) (node (lf 11585104750433446215706) (lf 3514795) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 15101206735)) (node (node (lf 1204243) (lf 1908841) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 3514795) (lf 58827831894059) (lf 58827831894059)) (node (lf 16980091037) (lf 3416479) (lf 16980091037) (lf 16980091037)) (lf 14832804051)) (node (node (lf 3959660571) (lf 15906726093) (lf 3959660571) (lf 3959660571)) (node (lf 11142328842320922066958) (lf 3309861) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14564335817) (lf 1785946) (lf 14564335817) (lf 14564335817)) (lf 1794139)))) (node (node (node (node (lf 1138823) (lf 120410617757850) (lf 1138823) (lf 1138823)) (node (lf 6107389979) (lf 7449731119) (lf 6107389979) (lf 6107389979)) (node (lf 96768768655502) (lf 3522863) (lf 96768768655502) (lf 96768768655502)) (lf 58829979607051)) (node (node (lf 10403029131) (lf 139103322218709) (lf 10403029131) (lf 10403029131)) (node (lf 19193348110) (lf 8389615675) (lf 19193348110) (lf 19193348110)) (node (lf 2007229) (lf 3293521) (lf 2007229) (lf 2007229)) (lf 114363102478534)) (node (node (lf 43433863553039) (lf 123709555343520) (lf 43433863553039) (lf 43433863553039)) (node (lf 1008894837687255184) (lf 210015311839342) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1548349) (lf 3342701) (lf 1548349) (lf 1548349)) (lf 15101206729)) (node (node (lf 14161240211) (lf 109412288176133265261412394) (lf 14161240211) (lf 14161240211)) (node (lf 129204361715851) (lf 3457297) (lf 129204361715851) (lf 129204361715851)) (node (lf 178126521466952) (lf 3506559) (lf 178126521466952) (lf 178126521466952)) (lf 16443482325))) (node (node (node (lf 4764803079) (lf 68725987057755) (lf 4764803079) (lf 4764803079)) (node (lf 981870491076804746) (lf 15839592656) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1450159) (lf 3506487) (lf 1450159) (lf 1450159)) (lf 1053955576194228362)) (node (node (lf 11476885643) (lf 139103322218653) (lf 11476885643) (lf 11476885643)) (node (lf 6509830173) (lf 2072701) (lf 6509830173) (lf 6509830173)) (node (lf 1515577) (lf 3359063) (lf 1515577) (lf 1515577)) (lf 1712209)) (node (node (lf 113811198697607) (lf 1908935) (lf 113811198697607) (lf 113811198697607)) (node (lf 3154436103) (lf 3162371) (lf 3154436103) (lf 3154436103)) (node (lf 12685107357) (lf 3309941) (lf 12685107357) (lf 12685107357)) (lf 1728595)) (node (node (lf 1243039678521843730) (lf 129758144512170) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 3020251149) (lf 3359007) (lf 3020251149) (lf 3020251149)) (node (lf 14228750536) (lf 123155503644696) (lf 14228750536) (lf 14228750536)) (lf 794713))) (node (node (node (lf 11208351879) (lf 68725987057693) (lf 11208351879) (lf 11208351879)) (node (lf 85837127663781805736280076) (lf 8389566549) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3959840787) (lf 3522875) (lf 3959840787) (lf 3959840787)) (lf 7315496973)) (node (node (lf 24740957921293) (lf 1843297) (lf 24740957921293) (lf 24740957921293)) (node (lf 18143888220177) (lf 139104127525053) (lf 18143888220177) (lf 18143888220177)) (node (lf 33539064487979) (lf 3375457) (lf 33539064487979) (lf 33539064487979)) (lf 14027448525)) (node (node (lf 82208726765350394861289480) (lf 1859751) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1400875) (lf 3350935) (lf 1400875) (lf 1400875)) (node (lf 139100906021021) (lf 3187075) (lf 139100906021021) (lf 139100906021021)) (lf 6241820755)) (node (node (lf 10330573028833030774804) (lf 1639370194860736556) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 61026049810471) (lf 3490079) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416071) (lf 1425454) (lf 5436416071) (lf 5436416071)) (lf 123709622493337))) (node (node (node (lf 22541666230281) (lf 139103322218715) (lf 22541666230281) (lf 22541666230281)) (node (lf 157232310468622) (lf 1693423836420833336) (lf 157232310468622) (lf 157232310468622)) (node (lf 1548467) (lf 3195205) (lf 1548467) (lf 1548467)) (lf 14832771277)) (node (node (lf 1171471) (lf 123709890896033) (lf 1171471) (lf 1171471)) (node (lf 15100813469) (lf 139104060407996) (lf 15100813469) (lf 15100813469)) (node (lf 103366643826858) (lf 3539297) (lf 103366643826858) (lf 103366643826858)) (lf 123709085573265)) (node (node (lf 5570453523) (lf 1908937) (lf 5570453523) (lf 5570453523)) (node (lf 58827831861259) (lf 3547567) (lf 58827831861259) (lf 58827831861259)) (node (lf 12617973936) (lf 3359103) (lf 12617973936) (lf 12617973936)) (lf 16443416787)) (node (node (lf 6107144219) (lf 16980484301) (lf 6107144219) (lf 6107144219)) (node (lf 97318524477583) (lf 3326245) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 1835104) (lf 15638077641) (lf 15638077641)) (lf 12765696388745191309338)))) (node (node (node (node (lf 1204359) (lf 1810525) (lf 1204359) (lf 1204359)) (node (lf 120409073885339) (lf 1648378493627121710) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450033) (lf 3277107) (lf 1450033) (lf 1450033)) (lf 129206509478091)) (node (node (lf 10403045515) (lf 123709890928797) (lf 10403045515) (lf 10403045515)) (node (lf 1318945) (lf 8255266907) (lf 1318945) (lf 1318945)) (node (lf 3825623079) (lf 3162451) (lf 3825623079) (lf 3825623079)) (lf 114363102478478)) (node (node (lf 5301985295) (lf 2900067) (lf 5301985295) (lf 5301985295)) (node (lf 19596148776) (lf 1056893) (lf 19596148776) (lf 19596148776)) (node (lf 33539064438813) (lf 3211631) (lf 33539064438813) (lf 33539064438813)) (lf 123709085524113)) (node (node (lf 7748434236364146507923) (lf 130307900334283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266259726474) (lf 3178773) (lf 102266259726474) (lf 102266259726474)) (node (lf 1679561) (lf 3539327) (lf 1679561) (lf 1679561)) (lf 22951952466))) (node (node (node (lf 4764852231) (lf 53332555816989) (lf 4764852231) (lf 4764852231)) (node (lf 981886983818403986) (lf 15839592624) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11879702673) (lf 3522871) (lf 11879702673) (lf 11879702673)) (lf 1053962173263995018)) (node (node (lf 13624369291) (lf 139103053717661) (lf 13624369291) (lf 13624369291)) (node (lf 2214797329) (lf 68727329235005) (lf 2214797329) (lf 2214797329)) (node (lf 466969) (lf 3424599) (lf 466969) (lf 466969)) (lf 53331750412305)) (node (node (lf 783705509597364358) (lf 1908903) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1324083581899038726) (lf 3187075) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 16980091067) (lf 3375481) (lf 16980091067) (lf 16980091067)) (lf 1522266157712302098)) (node (node (lf 10268876947) (lf 129758144315562) (lf 10268876947) (lf 10268876947)) (node (lf 1433647) (lf 3408159) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 1245208) (lf 1630279) (lf 1630279)) (lf 6510288921))) (node (node (node (lf 13355835527) (lf 68725718491165) (lf 13355835527) (lf 13355835527)) (node (lf 121506840682651) (lf 204517485224020) (lf 121506840682651) (lf 121506840682651)) (node (lf 168229171781650) (lf 3350935) (lf 168229171781650) (lf 168229171781650)) (lf 14027432139)) (node (node (lf 42333143965709) (lf 12987084341976316444704) (lf 42333143965709) (lf 42333143965709)) (node (lf 10805813401) (lf 139104597410012) (lf 10805813401) (lf 10805813401)) (node (lf 33539064487963) (lf 3440993) (lf 33539064487963) (lf 33539064487963)) (lf 123709085573321)) (node (node (lf 82209907429036952849072140) (lf 1630375) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32438747504683) (lf 3449251) (lf 32438747504683) (lf 32438747504683)) (node (lf 1548445) (lf 3219847) (lf 1548445) (lf 1548445)) (lf 5704933397)) (node (node (lf 10330573028833030774792) (lf 1639378441399271468) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11142328842871013457934) (lf 3522847) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14027399367) (lf 1523770) (lf 14027399367) (lf 14027399367)) (lf 123709622395033))) (node (node (node (lf 40133852274697) (lf 139103053766869) (lf 40133852274697) (lf 40133852274697)) (node (lf 19193397274) (lf 1693423835615526968) (lf 19193397274) (lf 19193397274)) (node (lf 2007219) (lf 3293509) (lf 2007219) (lf 2007219)) (lf 15906611405)) (node (node (lf 1140973579) (lf 123709823844560) (lf 1140973579) (lf 1140973579)) (node (lf 10805780625) (lf 1056891) (lf 10805780625) (lf 10805780625)) (node (lf 103366643826842) (lf 3342691) (lf 103366643826842) (lf 103366643826842)) (lf 14027448465)) (node (node (lf 10403111059) (lf 1925227) (lf 10403111059) (lf 10403111059)) (node (lf 10994736874783114616842) (lf 3383707) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12617973920) (lf 3383707) (lf 12617973920) (lf 12617973920)) (lf 14832836821)) (node (node (lf 50031738724379) (lf 138554371817676) (lf 50031738724379) (lf 50031738724379)) (node (lf 96218744414351) (lf 3260711) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638143177) (lf 1917034) (lf 15638143177) (lf 15638143177)) (lf 120960977617098)))) (node (node (node (node (lf 1204363) (lf 53332555817045) (lf 1204363) (lf 1204363)) (node (lf 120409073868947) (lf 15906709681) (lf 120409073868947) (lf 120409073868947)) (node (lf 26941189365777) (lf 3309875) (lf 26941189365777) (lf 26941189365777)) (lf 129207314800843)) (node (node (lf 11476787339) (lf 139103322218701) (lf 11476787339) (lf 11476787339)) (node (lf 2214830105) (lf 8255266875) (lf 2214830105) (lf 2214830105)) (node (lf 20804206642) (lf 3277139) (lf 20804206642) (lf 20804206642)) (lf 114363102445710)) (node (node (lf 113811198713999) (lf 1917155) (lf 113811198713999) (lf 113811198713999)) (node (lf 1368103) (lf 8658067553) (lf 1368103) (lf 1368103)) (node (lf 68723570860061) (lf 3285391) (lf 68723570860061) (lf 68723570860061)) (lf 14027399313)) (node (node (lf 15944596496403) (lf 130307900137643) (lf 15944596496403) (lf 15944596496403)) (node (lf 128654538793098) (lf 3424537) (lf 128654538793098) (lf 128654538793098)) (node (lf 1745097) (lf 83572547584016) (lf 1745097) (lf 1745097)) (lf 22951952454))) (node (node (node (lf 4765048839) (lf 51133398229021) (lf 4765048839) (lf 4765048839)) (node (lf 981886983818403978) (lf 15839396016) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1450129) (lf 3391803) (lf 1450129) (lf 1450129)) (lf 5436448843)) (node (node (lf 13624500363) (lf 139103053652125) (lf 13624500363) (lf 13624500363)) (node (lf 6509830169) (lf 114852675792889672121417788) (lf 6509830169) (lf 6509830169)) (node (lf 1515673) (lf 3391835) (lf 1515673) (lf 1515673)) (lf 12396644407632502292552)) (node (node (lf 927820697673220230) (lf 15637995687) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11745419399) (lf 3260675) (lf 11745419399) (lf 11745419399)) (node (lf 12685107357) (lf 3424633) (lf 12685107357) (lf 12685107357)) (lf 14228807826)) (node (node (lf 10134634630) (lf 129207784521898) (lf 10134634630) (lf 10134634630)) (node (lf 26941189349415) (lf 3440927) (lf 26941189349415) (lf 26941189349415)) (node (lf 1468216364308684806) (lf 119857237147676) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 729113))) (node (node (node (lf 11208417415) (lf 123709890978005) (lf 11208417415) (lf 11208417415)) (node (lf 8117414157133615939732) (lf 16980549845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12550824083) (lf 3547567) (lf 12550824083) (lf 12550824083)) (lf 14832738507)) (node (node (lf 9887797121270329483274) (lf 12987084341976316379168) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 123705863938201) (lf 139104597409980) (lf 123705863938201) (lf 123705863938201)) (node (lf 11585104750433446281242) (lf 3490145) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 14027448521)) (node (node (lf 114910844559503) (lf 127558517047462) (lf 114910844559503) (lf 114910844559503)) (node (lf 32438747488267) (lf 3482023) (lf 32438747488267) (lf 32438747488267)) (node (lf 2072765) (lf 3391869) (lf 2072765) (lf 2072765)) (lf 14564368595)) (node (node (lf 1269787) (lf 16980484331) (lf 1269787) (lf 1269787)) (node (lf 11142328842871013425166) (lf 3178789) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14564270279) (lf 1687630) (lf 14564270279) (lf 14564270279)) (lf 119311240331416))) (node (node (node (lf 2885787659) (lf 139103053766861) (lf 2885787659) (lf 2885787659)) (node (lf 157232310468622) (lf 8389615723) (lf 157232310468622) (lf 157232310468622)) (node (lf 1548473) (lf 3342661) (lf 1548473) (lf 1548473)) (lf 1695823)) (node (node (lf 3154255887) (lf 123709823844512) (lf 3154255887) (lf 3154255887)) (node (lf 15100813465) (lf 1056879) (lf 15100813465) (lf 15100813465)) (node (lf 103366643761306) (lf 3391851) (lf 103366643761306) (lf 103366643761306)) (lf 15101206733)) (node (node (lf 12013723795) (lf 61030211084331) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649227) (lf 3391755) (lf 102816082649227) (lf 102816082649227)) (node (lf 12617908384) (lf 3441023) (lf 12617908384) (lf 12617908384)) (lf 16443449557)) (node (node (lf 3959644179) (lf 7449960527) (lf 3959644179) (lf 3959644179)) (node (lf 96768768688294) (lf 3326251) (lf 96768768688294) (lf 96768768688294)) (node (lf 43435877294091) (lf 2064508) (lf 43435877294091) (lf 43435877294091)) (lf 120960977617050)))))
set_option maxRecDepth 65536 in
private def p1552437 : Prog := (q (q (q (q (q (q (q (q (w 0xbaa1c0c17902d5 0x9c02642eb86ba 0xe161a8834e8707 0xd3e1a783510669) (w 0xb0a1c3c2eb0665 0xd6a16ec2dd06b6 0xd6e161833306ba 0x61c0fe43898472)) (q (w 0xe360ca83808717 0xb0a1c7c2db05e9 0xb6c1b2436386c6 0xbc217ac2f50586) (w 0x27a1c8c3010692 0x36407a43938106 0xe5e1c8809e872b 0xa2a1ccc0af0141))) (q (q (w 0x6e4121439b84ee 0xcde19c8336873b 0xc2219cc1c30485 0xd6418742d585aa) (w 0xc7a187c2ed0613 0xc7e17d816305a6 0x89c11181b502d5 0xb0a1cfc23f0486)) (q (w 0x6c4120435f86be 0x7d40f9816b044e 0x88c0b541b1873e 0xb5c18043a1844e) (w 0x23c003808c85af 0x4a416c830a811b 0xd44196408f85e6 0x79c196c2ef0603)))) (q (q (q (w 0xcae1ae832a8747 0xc0a1aec2d505dd 0x87c0b5430385b6 0xe961958332843f) (w 0xbca1abc35906ad 0xb4c17d42d985b2 0x53409e42d3818a 0xbee085815a85e7)) (q (w 0x13204dc35d0135 0x1360d381a30052 0x9040d1819702d5 0xea61d180a0874f) (w 0xeae02480df0201 0xa421d6c2f50141 0xa721d7c17902fa 0x47c09e434d869a))) (q (q (w 0xd4c16543b18232 0x31400082f70767 0xede0f8829a876b 0xb2e16682cb0001) (w 0xc4a166c1b702d5 0x4b41db42db85b6 0xede0c381a88627 0xee6013802904dd)) (q (w 0xad21a7c34f0539 0x87410f43bb84ee 0x4b404d8126843b 0x87e1a483408137) (w 0xd0615d81230569 0xcfa131c0d904c5 0x96c145433f86b2 0xc641a98324877b))))) (q (q (q (q (w 0x8f60dc823c864b 0xae214ec2590539 0x8640b543bf829a 0xf0e0ee816a8783) (w 0xa6a1e0c2170781 0x6e40d1429b83de 0x58408f815e878b 0x41d98318878f)) (q (w 0x19c00e801902c6 0x2cc039807500d2 0x19e08983b48033 0x312034c1c302d5) (w 0x77c15a41c3863e 0xc660c381a2856b 0x8d218fc21b0571 0xbb21d9c09d070e))) (q (q (w 0xd6c11a43c986b2 0x7f4016818a86b7 0xd74050402d83fe 0x67413e43cb824e) (w 0x79c1d28238879b 0xcbe1e4832e874b 0xf260fa81f302d5 0xa2a1e7c1bf00d1)) (q (w 0x48c09d43cd879a 0xe1c11c4123823a 0xf4603c809c870f 0x2821aec35d024d) (w 0x272196c1e5065a 0xe8c04e4387870e 0x6c605f81b08747 0x5821e9c2db06c9)))) (q (q (q (w 0xc5c18643d5825e 0xb0c0938365061b 0x69400a81a2862f 0x5721ebc1b9002b) (w 0x43c1ea43d9817e 0xcd418081e487b7 0xf76072826e866b 0x58a18ec31d02c5)) (q (w 0xb0a192c1cd064a 0x90a09bc13707a6 0x4f21e9c24103ba 0xb2418943df8296) (w 0xb4616880008627 0x82000c2cf0001 0xbdc062402185be 0x31617c80c4859f))) (q (q (w 0xa120b1c31b02c5 0xd941614285868a 0xb0e1b082c285bf 0x82174c35905d1) (w 0xd44173402186b2 0xb8e1a482e285cf 0x58a17bc3530641 0xd1c17e416386aa)) (q (w 0x61a3800085f3 0xca217ec3310645 0xcc418e431b8662 0xb8618a82e0863b) (w 0xb4217fc31505fd 0xac07342d1862a 0xc8609e813b062b 0x69c0d180290319)))))) (q (q (q (q (q (w 0x9f613e828a8647 0x572073c02701cd 0xcc60aa8329825e 0x2721a2c14d0575) (w 0xd261b1834785b2 0x220a9c1530571 0x2b419643518026 0x8bc0b5432d83de)) (q (w 0xb4c1a1422f845a 0xad60ee82b485a7 0xa321a9c10f02bd 0xa420bdc28f02f6) (w 0x43c1474355821e 0xa6614a829886b3 0xd020c5c1990315 0x9dc1ac419984ee))) (q (q (w 0xd8619a823486b3 0x5060a0811b027d 0x5f60bc817d0735 0x73e1008063039d) (w 0x9f21b2c3cf0481 0xce213ec16504b6 0x96c1cd43e182fa 0xf96087816087c7)) (q (w 0xe060ee819b0701 0xe920e7c1cf03f9 0xf3c1cd43e7815e 0xfa60cd816a8737) (w 0x76e0f181db0715 0x8c21f5c0270349 0x65c1e143ed82ce 0xfbe01d81a48787)))) (q (q (q (w 0xb321aac1bd06a9 0xad40b541b38366 0xd2a15ac27702fa 0x9ec1a042cd863a) (w 0xa5e14b816a84f7 0x5940bb817d0645 0xb6e16d813882fb 0x40a18ec12102b9)) (q (w 0xc9c0e640cf819e 0x1fc04082d08647 0x8a4112816a85a3 0x88e11182ba8453) (w 0x34600980fb01a1 0x7f207dc26504ad 0x6320fec20100c6 0xb3414c418d832a))) (q (q (w 0x9960dd8240832b 0x18609f80610275 0xa5214cc07b013d 0xc1c1a581150546) (w 0x17e02f8008852b 0x80c10081d907d1 0x69a0bac17503b3 0x5d40d2418d831a)) (q (w 0x61c13741758352 0x92e12583a6859b 0xc601880330769 0xd42019c2130469) (w 0xc1e08080ff004a 0x4ea030c13f00c2 0x4ea193c119023e 0x52409e434b82a2))))) (q (q (q (q (w 0x7040e2816a86a3 0x4400b81028383 0xe8410e82308023 0x5e0f1822f0336) (w 0x66e081802701d1 0x9f21d3c14d02b5 0xaea0b3c167079e 0xec200bc2b7002e)) (q (w 0x9dc15b427d862a 0x7ee0c081fa876b 0x5aa130c0d904c1 0x70a1f4c27904b6) (w 0x6920e1c01d0036 0x7bc1b543f1830e 0x9c07f436b83d6 0xf2419c40278206))) (q (q (w 0x29c04e43c982ca 0x4fc06f805e87e7 0xa041ca405f827a 0x4fe05a833081bf) (w 0x9820bcc17902f9 0x7b41f3417d854e 0x5f6140817c83db 0x5d20ffc20503fd)) (q (w 0x66c07f4261830e 0xc1e01583068337 0x9ac134802f01c9 0x12e02580ce84d3) (w 0x33e0de81b90185 0x93e081824f034d 0xde2135c2770689 0x182108c3710422)))) (q (q (q (w 0x2e40af406181c2 0x7fe0e581fe8663 0x1a610c821700d1 0xe4c10cc07906dd) (w 0x8d41bd4345813e 0x20c10c436f857a 0xe560a682b68433 0xd6a021c04306ed)) (q (w 0xdec1b682c903e2 0x25c011803887cf 0x1e41f940238132 0x4e407981288073) (w 0xb6418482d506c6 0x27a04bc2ed05de 0x3ce0418099807e 0x520c4c18904dd))) (q (q (w 0x2041654015830e 0xb2e0c383d68103 0x9b216dc2db05bd 0x90a0c2c279030a) (w 0x8940e042798376 0xf1a0e0c243047e 0x2e41e342258176 0xfd6127829087af)) (q (w 0x5aa1ecc12f07b1 0x67614783af033a 0x5f6138824502f9 0x90203fc07f0101) (w 0x19a040c3d3033a 0x35406b80cb0192 0x35e19e817c81ab 0x9920bec277051d))))))) (q (q (q (q (q (q (w 0x7740ce42458182 0x7760dc8290833b 0x3d2132c3a1047d 0xac0ba42718722) (w 0xada015c26f0772 0x9d208fc121023e 0x71c148417585a6 0x1141c941c784b6)) (q (w 0xaa40c0826284df 0x9fc1bb41818506 0xd7404e426386fa 0xa86150837884eb) (w 0xdc2169c29f06f9 0xa841bf433d8426 0xd7603d83b28543 0xdf21c8c0450141))) (q (q (w 0x8341ae43af854a 0xbc133818a841b 0x20c15483488317 0xebe1d7837886bb) (w 0x1600180050115 0x22e1ba82a706f9 0xf92153c1490651 0x6b41b443b3817a)) (q (w 0xdd4151837e835b 0xa9e05e82a68773 0xdd21cbc39701e9 0x7ea1f2c3790552) (w 0x43c0ad41fb854a 0xfde05c8352854b 0xd9e05880af06cd 0xdfa134c27704d1)))) (q (q (q (w 0x6b41bb42d385a6 0xb7616e834c835b 0xda21a6c18707b9 0x2ac10640438086) (w 0xae413d82968157 0xf4c0fb420d843a 0x2a414c41f78486 0xda41bc8371007e)) (q (w 0x9041c681ce852f 0x8fc0f98364839f 0xe3610d82408533 0x4e20fec1fd0011) (w 0x29c1b843dd81a6 0xe8415d43f986da 0xff60f5837a87f7 0x9040af82890575))) (q (q (w 0x7b20acc22b02b2 0x8141b0422b82da 0x80610182010396 0xfaa071c0e30311) (w 0x2ec0ac4189805e 0x69c068825682b3 0x70e0e180748407 0xf5a0fdc32f03f5)) (q (w 0x43c1e342bb821e 0x7160e28242865f 0x71a1b0c08f0139 0x9dc0bd410d821a) (w 0x5960b283ec82f7 0x27a0e2c0c10389 0x23c1c841c783f6 0x7ee09782fa811f))))) (q (q (q (q (w 0x27a1ebc0410141 0x9c4050409f80f2 0x8e21f5c03f04e3 0x5b40d343ed8666) (w 0xf6c1b443ff86ee 0x29405780b106da 0x10060b681e687b7 0x20608781c90101)) (q (w 0x702201c2f50145 0xf6c1bd80a50102 0x20405683688103 0xcbc1b4408186da) (w 0xdb404083710166 0x35407b4081814a 0x43c0548368815b 0x9041148371033a))) (q (q (w 0xdec05283c90486 0xdc207bc08107b6 0x7cc11f82290152 0x3dc0e483cf06d2) (w 0xf6c1bd80a50792 0x7d40e240818102 0x706003830681ef 0x8b413b81b30779)) (q (w 0xb241c341c5845e 0x6360c681a883e7 0x7d613b817b07f5 0x992113c22704f5) (w 0x8ec1f1422d8672 0xc3c09c422f8742 0x99613b80168477 0xa7213dc1ef03c9)))) (q (q (q (w 0x1ec1f9429d825a 0xc3e0de828e860f 0xcbe1e482290531 0x8e21e7c20b0469) (w 0x48c15b43e38356 0x2dc197412382a2 0xcbe13b8122816f 0x9f61d3827d064d)) (q (w 0xc9c1d882770629 0x42c0084327823e 0x69c0bb83c28023 0x2040504177834a) (w 0x88418f80c2834b 0x662061c2b30562 0x86c1f241a78442 0x8bc1f042218772))) (q (q (w 0x76c1dd42b18742 0x76e0db81b3043a 0x22a015c1870055 0xe520d3c3e5034e) (w 0x1dc1cb42b3823a 0x47408280d3027a 0x53408f83a70246 0xf941608277072a)) (q (w 0xddc02283af0542 0xc7e01f8396823f 0xebc1f282b104d5 0x9ac1f242b18542) (w 0x1821cac3af0542 0xc9c0ad43a782a2 0x4141d38105029a 0xe9e1d782a107ca)))))) (q (q (q (q (q (w 0x5c0cb83ef072d 0xdc40b2823100f6 0xebc160811f038a 0xdcc1d382b106f2) (w 0xa8415b81e301a6 0xcbc1d7407b872a 0x1ea08fc3e50542 0x53408f80e104ee)) (q (w 0x2041d782a107ca 0x47e13b82b280f7 0x7920b2c3810339 0xd7c180835b03fe) (w 0x67617a8392832f 0xc7a0e2c2c506fd 0x5e41d041e380f2 0x6e41cf838d0482))) (q (q (w 0xae409082fa82f3 0x48604582d302a2 0x79c1bb81b707fd 0xda40d2803b0082) (w 0xcec1c7821d021a 0x7ac11a83330656 0x48410d837b040a 0xaf404082d3075e)) (q (w 0xae408e83208083 0x10413e808a821b 0x30c0ae412185a6 0x34c0868123064e) (w 0xb04138814d021e 0x2041b9808b075e 0x484082804100e2 0x43c1b440c385a6)))) (q (q (q (w 0xdcc0618123807e 0xdca061c0410242 0x48602081210246 0x7ac175833306dd) (w 0x8141bd8081034a 0x22c0a6810d07b2 0x30c1b6804105a6 0x22400440418242)) (q (w 0x7ac11a4087810e 0x8fc0ef81ce8113 0xce16380328117 0x70a061c2c7079d) (w 0x38408040b38166 0x75c15a802c81c3 0x8fc1c68365037e 0x9401481d8805b))) (q (q (w 0xa61a780c2804b 0x43610c823b0689 0xdfa090c2a90339 0x69c1dc41238422) (w 0x3dc1e0824082a3 0x5bc17b82e481ef 0x1d40ea801d00d6 0xbbc02d82e700e6)) (q (w 0x1ae0f780a1065a 0xbbc00582e700e9 0x7bc1e580a100d6 0x7ac1c4400b825a) (w 0x4dc06a82da80d7 0x5be03b8196826f 0xb3a0cbc1f306f5 0x28c03f82d101ae))))) (q (q (q (q (w 0x324161821f071e 0xb7c18180f90196 0xa203fc281053e 0x28e1b6802983e2) (w 0x39206bc0c706c1 0xa240db826d004a 0x9618c8187076e 0x16c14a831b0399)) (q (w 0x23e096808e81cb 0x1ce05981d500e5 0x5c41de80fb0345 0x2ce0c2816b04b6) (w 0x2cc0b3824b0799 0x3440dc83d30482 0x6e41ce824102ee 0x3460b882028167))) (q (q (w 0xc5a07dc26106ed 0x984020837d0502 0xdc4164830706f2 0xda406080b906f6) (w 0x11401f82d906ee 0x49c1e5830b0076 0x5740968167814a 0x46408d83730222)) (q (w 0xec02280fa82d7 0x1ec0a080d304e2 0xca07dc2c10082 0xed41bf803383d6) (w 0xbac140833306fa 0x20416480a1075a 0xda401f83710283 0x56c08280fa830b)))) (q (q (q (w 0x20405e80b5030a 0xdb41ec837b02ba 0x47408d837302d6 0x4b41b640fb8232) (w 0x5040ae8371016a 0xa941b4803f04ea 0x47408d811106e6 0x20407d80770232)) (q (w 0xda401f809a823b 0xf640ae836d0182 0xdcc040811d06f6 0x1dc08c811b0222) (w 0x4b4093409b81f6 0x4761f982ef05aa 0x8dc0d580150359 0xdfc17582130666))) (q (q (w 0xdec1b4811f0132 0x4741b683d9017a 0x46c088837302ba 0x10415e80770232) (w 0x1ec0428371010e 0x26e04080fb0136 0x8141bd82c90111 0x57413580a5017e)) (q (w 0x26c0a6812f0642 0xdea07dc2eb0666 0xca405280bf0066 0xccc0a480fb06fe) (w 0x3ee09f837105d6 0x692088c13f06e1 0xa9c07d8369007e 0xc741df40fb86e6)))))))) (q (q (q (q (q (q (q (w 0x4661028123029a 0xc1c1b8814b0661 0x1ec16f838f06f2 0x47e0a583f68237) (w 0xa40af80c106f5 0x9dc1bf8149025a 0xfe408d828106fa 0x43c1878259023e)) (q (w 0xa61bc836d06aa 0x140f784010099 0x33c1778301027a 0xa41bc836d060e) (w 0xdc41b9809b01f6 0xdac06140058292 0xf7c04a826b06fe 0xa04175837d0666))) (q (q (w 0xdec01f83ad0732 0xdb405280050176 0xa41b4837900f6 0x161b9809b01f6) (w 0xf7c1c780770131 0xdb40f882350676 0x26c07d802906d2 0x2aa026c37b06e6)) (q (w 0xdc41bd837906d6 0x54a026c0fb009a 0x4641bf814b063a 0xdec02682050416) (w 0xf12026c00506f2 0x7dc1de817104ce 0x5940bb80b301ce 0x6e4120824302f2)))) (q (q (q (w 0x132002c00501f6 0xa4002837b06ce 0xeb2002c0fb06e6 0x204014c283008a) (w 0xdcc03d800506ee 0xcec1c78390800b 0x9ac18a404d846a 0x84c1bf834b05e6)) (q (w 0xdec1b5804d040a 0xdcc04d80fb0102 0x3040a48352809b 0x25608f8371009a) (w 0x41414783e90521 0x4ec19080d307d6 0x1a404d83730292 0xa4c0724069842e))) (q (q (w 0x4b414d827b024e 0xb54180826b06fe 0xa41778041070a 0x7e41b6806907ae) (w 0x3ec0408283000a 0xdcc1bb809506d2 0x21604283de80d3 0xb7a04ac09b06a1)) (q (w 0x2ae020837d0502 0x2ac04382cb00d1 0xdb4053809d071e 0x14042837101f6) (w 0xdcc04a80770136 0x6ac1b5823880d3 0xdec0268377002a 0xe3c19980ab00d2))))) (q (q (q (q (w 0x21c053809d05d6 0x2141b8809500ee 0xdb404d8373000a 0x8bc116400581f6) (w 0x89c19082b504d6 0xb241bd81c5029a 0x82002c09b000a 0x7d4033837d0306)) (q (w 0x43408281070286 0x32406a80f50062 0x44c1b082d70196 0x59c01f82ed05e2) (w 0xa5c0418371011a 0x30405d812d06d2 0xdd40d8817906da 0x20415f837900f6))) (q (q (w 0x136164837b038a 0x60407c80c902e9 0xcfc16b820f028a 0xbb417881c7021a) (w 0x1f406c826f008a 0xde4040807b06e2 0x1341bb82c5057e 0xb241bd81c502b2)) (q (w 0x55c111404d86ea 0x9dc13482490736 0x7141b9804d06fa 0x13600282c906f6) (w 0x8400e818f035d 0x19c029805505fa 0x3240788031018a 0x44c09981450196)))) (q (q (q (w 0x4b408e80970252 0xbbc17882d505c6 0xa401f835d05da 0xdb41b882970106) (w 0x1ec05280bf0176 0x761b4823306f2 0x5940a383dd0165 0x5e41ce824106fe)) (q (w 0xc2414183770372 0xa5c05482ed0242 0xde4041807b06e2 0xe8a029c369007e) (w 0x7a4040836d0016 0xa0c1bb839d016e 0x14c2018091007e 0xde403d8083007e))) (q (q (w 0x4a2005c01d06d2 0x5840a1812b026e 0x2c1ba401d82be 0x2e1b98005009a) (w 0x43c16f830d0039 0xdd404182830182 0x59200ec37900f6 0xddc13c8245021e)) (q (w 0xdcc00580c1003a 0x28a005c04d000a 0xf1c05e836d025a 0xc3c12c827706fe) (w 0xa041be810f06aa 0xddc04083490102 0xaec1b8401d8106 0x1ec00e837280a7)))))) (q (q (q (q (q (w 0xdd4005837b009a 0x22200ec379000a 0x55c00b40558416 0x9dc124828b036e) (w 0x1541bf801784d2 0xbac1c783330156 0x741b480b101e6 0xde4002837506e6)) (q (w 0xddc005837b009a 0xa0400b837c8017 0x9ba00bc00506e6 0xde400283750102) (w 0x2c141836305b2 0x2e03d804d06e6 0x8e40d583590359 0x1041dc833303e2))) (q (q (w 0x2bc1cc83ad05d6 0x1141648283033e 0xff40d68238803b 0x4bc16482330766) (w 0xdc404f82eb0666 0x2040cf837502a2 0xb6404f8110809b 0xdb4040804d06c6)) (q (w 0xdd41648045003a 0x761b98283000a 0x2fc1e483c10531 0x88404583ba808b) (w 0xb2026c0410772 0x714014402d8436 0xdec0268081005a 0x14005819f003a)))) (q (q (q (w 0x2b40f1402986e6 0xb604f82f105ae 0x5fc0f7807304f5 0x49403380310042) (w 0xbb403c80cb01de 0x27c177830105ce 0xb408381090226 0x47404782830102)) (q (w 0x10c1b8808100f2 0xa406080bb06d2 0x741bd804506da 0x141ba8373033e) (w 0x55c106401d8016 0xdec0ee81c504b6 0x2ac06f82c9020a 0xb32010c03f06fa))) (q (q (w 0xf141f8838304a2 0xa60c381b90596 0x9441b583e30631 0xb61bd82c90102) (w 0xb4015c02b0699 0xb5c19980210052 0x28417882eb071e 0x141ba8373007e)) (q (w 0x2c00e83770102 0x912010c05100e2 0xb241bd81c50436 0xc601c80528053) (w 0xb40dd82510631 0xe3c19980ab0056 0xda4014803105d6 0xdd41b980710042))))) (q (q (q (q (w 0x741bb800b000a 0xc6402b83c68043 0x2f40158251076e 0x6ec035837a805b) (w 0x5bc1a440318356 0xc407b837b03d6 0xdcc1be82810102 0xa4002802d0082)) (q (w 0x2c010836d017a 0x1fa014c01d06ee 0x941ea402d81b2 0xb41be802b04a2) (w 0x141ba8373007e 0xda4010836d0016 0x9600e83770052 0x26417583330065))) (q (q (w 0x2d41bd837100f2 0xdd41b98025017e 0x841b68081000a 0x342012c02906d2) (w 0x56c1068247050e 0x4bc0ab81990682 0x2241c482050356 0xdec1b1833703d6)) (q (w 0x941bf81b1002e 0x2c00e83770102 0xc6200bc02106da 0xee4015825103b6) (w 0xddc00280170082 0x712002c00b003a 0x14164837b0362 0x741bb802106da)))) (q (q (q (w 0x61c00a81fc800b 0xd2409a81268017 0x1ba00ac2df061a 0xe0018007800e) (w 0x174002814900bd 0x1400880030012 0xc4416c83d08007 0x1408080d30272)) (q (w 0xee403c8147014a 0x42c1ba837106fe 0x42c0024011800a 0x18c0da81d8802f) (w 0xe2c005818706f6 0xdfc10281230426 0xbfc1a1400b86e2 0xd412f80dd04e6))) (q (q (w 0x24c15780eb003e 0x7a40968018803b 0x2fc11e80db06da 0x84c005837b06fa) (w 0x2400e8205042a 0x3b4023804906d2 0xbbc173835705d2 0x34c00b80ff0026)) (q (w 0x1e417683090272 0x27c16c8363028e 0xdc401d8005038a 0x38a005c0a506fe) (w 0xdec060804f04a6 0xdfc00281230426 0xd0a009c01306e2 0x64c01b827305c2))))))) (q (q (q (q (q (q (w 0xabc00e80eb003e 0x98c13f80130126 0xba4076800b06ee 0x34c00b80ff06ae) (w 0x1e417683090272 0xb641b1837f028e 0xdc4052803b013e 0xee40088005038a)) (q (w 0xab411a400b86ea 0x2ec1bd831303e2 0xbec097815f06da 0x4e40a1814706e2) (w 0xbac18483850666 0xa8c00282ed05de 0xc42008c2ab038a 0x272009c139068e))) (q (q (w 0xf1a008c0170022 0x5ec13240198016 0xdec0f58238803b 0x6ac00e82630372) (w 0x8606b819a803f 0x1417d812b02fa 0xbac199801e804b 0x42c0a18025013a)) (q (w 0xdfc09880050026 0x4ac00a40138022 0x4c16d814305f6 0x4ac0104013800a) (w 0x1408582fb03ea 0x4c40ab82c906f6 0x4e009801106fe 0x560bd821d0331)))) (q (q (q (w 0x4c085807b0082 0x46008837f000a 0x4f402581170011 0x652009c0050756) (w 0x30c103820902e6 0x7ac04483a3070e 0x7e1ed829104b2 0x860d4802f0319)) (q (w 0x404012c03b0349 0x2040354029800a 0x7c416e402b8592 0x56c0fd812b06da) (w 0x964164800502ae 0xac0d580170522 0x2e419e83e6805b 0xf1c1198081017a))) (q (q (w 0x5c0d6802d06fe 0x94127402d8056 0x6ac00b802d0522 0x141b182d90056) (w 0x541dc402b8592 0x18200ac07b0082 0x1402080150292 0x740be40158056)) (q (w 0x5600b8014803b 0xc074804b000d 0xe00a800504c6 0x98c074814f0025) (w 0xcd40194007802a 0x1941bf81cb03d6 0x20408b806d05e6 0x98c02580090006))))) (q (q (q (q (w 0x1c1b88005002a 0xdd403c80108007 0x20400383710006 0x7ac1d2400381a6) (w 0xbc0d581a902da 0x1400180490312 0x5413182c90102 0x6ac11581a88007)) (q (w 0x140248189005e 0x1e00a82630592 0x8400081f90645 0x940f2800d007a) (w 0xccc1c7832b0142 0x7441b4816d0676 0x6cc0de81ed0472 0x98c16480810356))) (q (q (w 0xfd40024001802a 0x95a006c01504c6 0xbbc0b68385053a 0xec07e80a10752) (w 0x2041b58001001a 0x16412382c90466 0x12c1b680070012 0xc002801504c6)) (q (w 0xbac0d583ec8003 0x7ac12680290522 0x204002800101fe 0x58c14240018592) (w 0x5cc0d0819103a6 0x79c0f282390112 0xbbc17583010666 0xb24040800501da)))) (q (q (q (w 0x62c1464003802a 0x20c1bc83b70402 0x38412a824d06ea 0x28401d81030202) (w 0x140f58003013a 0x412e82c90102 0x5cc00f83248003 0x79c0e981ab0322)) (q (w 0x7ac0f28239046a 0xbac1c283010666 0x2402c809d05de 0x1dc16480810096) (w 0xe00280010382 0x7ac0cb81a10745 0x403b82330102 0x5c00a800306ee))) (q (q (w 0x1408580608003 0x55c00c40038292 0x140858155000f 0x2c0af40098006) (w 0x42c0048003003a 0xce41144003800a 0x724011400b82ca 0x90411f816903c2)) (q (w 0x41bd800b06ca 0x1408580030012 0x41bd80030176 0x52405d80068007) (w 0x41bd816102b6 0x1e41d88374800f 0x8941b8400980ee 0x1c09583610012)))))) (q (q (w 0x41bd8081018e 0xc1417c80cc8013 0xda408a800f0036 0x30402d81e700ea) (w 0xdb41e3827b03de 0x3b4074812f0262 0x41bd80030102 0xc04173802701fe)) (w 0xbbc16a81270252 0x24081803b034a 0x1c0958005000e 0x2e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1552437 : (runProg 5 (evenMask 217) (s1552437,get4 s1552437 0) p1552437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h57 h79 h86 h90 h95 h96 h115 h120 h123 h125
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have u17 := (R (R Z4011 u57 57) u121 121)
  have u27 := (R (R (R Z4047 u57 57) u91 91) u121 121)
  have u33 := (R (R Z4097 u57 57) u121 121)
  have u97 := (R (R Z4098 u57 57) u121 121)
  have u43 := (R (R (R Z4121 u57 57) u107 107) u121 121)
  have u50 := (R (R Z4147 u57 57) u121 121)
  have u60 := (R (R (R Z4165 u57 57) u121 121) u124 124)
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s1552437 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2326 u111 111) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z632 15),(R u63 Z2821 63),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3540,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,Z1866⟩,⟨⟨Z218,Z2365,Z218,Z218⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R u63 Z3127 63),(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3642,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,Z1964⟩,⟨⟨(R u15 Z309 15),(R (R Z2485 u111 111) u128 128),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 Z823 96),(R u63 Z3238 63),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3806,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2052⟩,⟨⟨(R u65 Z449 65),Z2722,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1064,Z3380,Z1064,Z1064⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3884,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,(R u98 Z2158 98)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2331,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z664,(R u120 Z2901 120),Z664,Z664⟩,⟨Z1188,Z3575,Z1188,Z1188⟩,Z1898⟩,⟨⟨(R u65 Z233 65),Z2370,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u15 Z779 15),(R u63 Z3140 63),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),Z3704,(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59)⟩,(R (R Z2010 u111 111) u119 119)⟩,⟨⟨Z342,(R u123 (R u115 Z2622 115) 123),Z342,Z342⟩,⟨(R u27 Z922 27),(R u63 (R u60 Z3270 60) 63),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z3830,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,(R u120 Z2057 120)⟩,⟨⟨Z472,(R (R Z2747 u119 119) u125 125),Z472,Z472⟩,⟨(R (R Z1074 u81 81) u86 86),Z3452,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u98 Z1739 98),(R (R Z3915 u57 57) u121 121),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2223⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2339,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z671,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z671,Z671⟩,⟨Z1235,Z3595,Z1235,Z1235⟩,(R u34 Z1916 34)⟩,⟨⟨Z249,Z2377,Z249,Z249⟩,⟨(R u15 Z786 15),Z3220,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1447,Z3756,Z1447,Z1447⟩,Z2039⟩,⟨⟨Z353,(R u123 (R u115 Z2634 115) 123),Z353,Z353⟩,⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z3327,(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨(R u90 Z1533 90),Z3861,(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2117⟩,⟨⟨Z565,Z2762,Z565,Z565⟩,⟨Z1136,Z3464,Z1136,Z1136⟩,⟨(R u115 Z1778 115),(R (R Z3958 u57 57) u121 121),(R u115 Z1778 115),(R u115 Z1778 115)⟩,(R u60 Z2242 60)⟩⟩,⟨⟨⟨Z146,Z2357,Z146,Z146⟩,⟨Z723,(R u60 (R Z3092 u59 59) 60),Z723,Z723⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3632,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u98 Z1937 98)⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z2460 u47 47),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u96 Z817 96),(R (R Z3226 u125 125) u128 128),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R Z1471 u31 31),Z3763,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u120 Z2045 120)⟩,⟨⟨Z406,Z2647,Z406,Z406⟩,⟨Z1038,Z3337,Z1038,Z1038⟩,⟨(R u96 Z1542 96),Z3875,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u98 Z2148 98)⟩,⟨⟨(R u15 Z621 15),(R u120 Z2782 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1155 u31 31),Z3495,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u98 Z1836 98),(R (R Z4130 u57 57) u121 121),(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2328 u111 111) u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z634 15),(R u63 Z2826 63),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3543,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1872⟩,⟨⟨(R u65 Z225 65),Z2367,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u63 Z3128 63),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3694,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,(R (R Z2005 u111 111) u119 119)⟩,⟨⟨Z310,(R (R Z2486 u111 111) u128 128),Z310,Z310⟩,⟨(R Z825 u79 79),(R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1500,Z3817,Z1500,Z1500⟩,(R u120 Z2054 120)⟩,⟨⟨(R u65 Z450 65),Z2724,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1065,Z3395,Z1065,Z1065⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3885,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u98 Z2160 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2332,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z666 u79 79),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z3578,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,(R Z1901 u97 97)⟩,⟨⟨(R u65 Z237 65),Z2371,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u15 Z781 15),Z3177,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1394,Z3716,Z1394,Z1394⟩,Z2011⟩,⟨⟨Z345,(R u123 (R u115 Z2628 115) 123),Z345,Z345⟩,⟨(R u27 Z934 27),Z3317,(R u27 Z934 27),(R u27 Z934 27)⟩,⟨(R u96 Z1529 96),Z3848,(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2064⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R (R Z2748 u119 119) u125 125),(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨(R u18 Z1082 18),Z3460,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3931,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u60 (R u43 Z2229 43) 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2345,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z695,(R u60 Z2977 60),Z695,Z695⟩,⟨(R u27 Z1247 27),Z3596,(R u27 Z1247 27),(R u27 Z1247 27)⟩,(R u34 Z1924 34)⟩,⟨⟨Z261,Z2435,Z261,Z261⟩,⟨Z788,Z3223,Z788,Z788⟩,⟨Z1452,Z3758,Z1452,Z1452⟩,(R u120 Z2040 120)⟩,⟨⟨Z374,(R u123 (R u115 Z2635 115) 123),Z374,Z374⟩,⟨Z1023,Z3328,Z1023,Z1023⟩,⟨Z1536,Z3866,Z1536,Z1536⟩,(R u34 Z2122 34)⟩,⟨⟨(R Z588 u11 11),(R (R Z2776 u50 50) u56 56),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1142,Z3465,Z1142,Z1142⟩,⟨(R u34 Z1800 34),(R (R Z4031 u57 57) u121 121),(R u34 Z1800 34),(R u34 Z1800 34)⟩,Z2262⟩⟩,⟨⟨⟨Z158,Z2358,Z158,Z158⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),(R u60 (R Z3094 u59 59) 60),(R (R u15 (R Z745 u11 11) 15) u31 31),(R (R u15 (R Z745 u11 11) 15) u31 31)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3633,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R u98 Z1942 98)⟩,⟨⟨Z300,Z2476,Z300,Z300⟩,⟨(R u96 Z819 96),(R (R Z3227 u125 125) u128 128),(R u96 Z819 96),(R u96 Z819 96)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3764,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2046⟩,⟨⟨(R u1 Z426 1),(R u120 (R u115 Z2679 115) 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1043,Z3339,Z1043,Z1043⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3880,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,(R u98 Z2151 98)⟩,⟨⟨(R u15 Z622 15),(R u120 Z2793 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1161,Z3496,Z1161,Z1161⟩,⟨(R u98 Z1837 98),(R (R Z4138 u57 57) u121 121),(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R Z2300 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2329,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z654,(R (R Z2829 u51 51) u56 56),Z654,Z654⟩,⟨Z1182,Z3559,Z1182,Z1182⟩,Z1881⟩,⟨⟨(R u65 Z231 65),Z2368,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z777,(R u63 Z3138 63),Z777,Z777⟩,⟨(R u27 Z1343 27),Z3697,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R (R Z2008 u111 111) u119 119)⟩,⟨⟨(R u15 Z320 15),(R (R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51) u57 57),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u63 (R u60 Z3265 60) 63),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1508,Z3820,Z1508,Z1508⟩,Z2055⟩,⟨⟨Z455,Z2732,Z455,Z455⟩,⟨(R (R Z1070 u81 81) u86 86),Z3412,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u98 Z1735 98),Z3886,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2333,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z667 u79 79),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u120 Z1218 120),Z3579,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R Z1903 u97 97)⟩,⟨⟨(R u65 Z238 65),Z2374,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u15 Z782 15),Z3196,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u60 (R u27 Z1404 27) 60),Z3719,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,Z2020⟩,⟨⟨(R Z347 u79 79),(R u123 (R u115 Z2629 115) 123),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R (R Z940 u17 17) u51 51),Z3318,(R (R Z940 u17 17) u51 51),(R (R Z940 u17 17) u51 51)⟩,⟨(R u96 Z1530 96),Z3858,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2089 u33 33) u57 57)⟩,⟨⟨(R u90 Z488 90),(R (R Z2750 u119 119) u125 125),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1129,Z3462,Z1129,Z1129⟩,⟨Z1746,(R (R Z3937 u57 57) u121 121),Z1746,Z1746⟩,(R u43 Z2230 43)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2349,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z701,(R (R (R Z2990 u26 26) u50 50) u57 57),Z701,Z701⟩,⟨(R (R (R Z1260 u17 17) u26 26) u57 57),Z3613,(R (R (R Z1260 u17 17) u26 26) u57 57),(R (R (R Z1260 u17 17) u26 26) u57 57)⟩,(R u98 Z1932 98)⟩,⟨⟨Z262,(R Z2458 u47 47),Z262,Z262⟩,⟨(R u96 Z815 96),(R (R Z3224 u125 125) u128 128),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨Z1453,Z3760,Z1453,Z1453⟩,Z2042⟩,⟨⟨Z377,(R u123 (R u115 Z2640 115) 123),Z377,Z377⟩,⟨Z1025,Z3333,Z1025,Z1025⟩,⟨(R u96 (R u90 Z1538 90) 96),Z3868,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,(R u34 Z2126 34)⟩,⟨⟨(R Z590 u11 11),(R (R Z2779 u50 50) u56 56),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R Z1153 u31 31),Z3467,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u98 Z1826 98),(R (R Z4062 u57 57) u121 121),(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2267⟩⟩,⟨⟨⟨Z159,Z2361,Z159,Z159⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),(R u60 (R Z3096 u59 59) 60),(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3639,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R u98 Z1948 98)⟩,⟨⟨(R u15 Z302 15),(R (R Z2482 u111 111) u128 128),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 Z820 96),(R u63 Z3232 63),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3774,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u120 Z2047 120)⟩,⟨⟨(R u65 Z443 65),Z2700,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1046 u17 17),Z3341,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3881,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,(R u98 Z2154 98)⟩,⟨⟨Z628,(R (R Z2804 u86 86) u114 114),Z628,Z628⟩,⟨Z1167,Z3503,Z1167,Z1167⟩,⟨(R u98 Z1839 98),(R (R Z4159 u57 57) u121 121),(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R (R Z2323 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2330,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z663,(R u120 Z2898 120),Z663,Z663⟩,⟨Z1185,Z3560,Z1185,Z1185⟩,Z1892⟩,⟨⟨(R u65 Z232 65),Z2369,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u15 Z778 15),(R u63 Z3139 63),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),Z3703,(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59)⟩,(R (R Z2009 u111 111) u119 119)⟩,⟨⟨Z336,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z336,Z336⟩,⟨Z917,(R u63 Z3267 63),Z917,Z917⟩,⟨Z1510,Z3823,Z1510,Z1510⟩,(R u120 Z2056 120)⟩,⟨⟨Z460,Z2736,Z460,Z460⟩,⟨(R (R Z1072 u81 81) u86 86),Z3434,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u98 Z1736 98),Z3895,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2338,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z668 u79 79),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z3591,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,(R u34 Z1906 34)⟩,⟨⟨(R u65 Z239 65),Z2375,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u15 Z784 15),Z3201,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z3735,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,(R Z2032 u56 56)⟩,⟨⟨(R Z348 u79 79),(R u115 Z2630 115),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u115 Z962 115),Z3323,(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R u90 Z1532 90),Z3860,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R (R (R Z2114 u97 97) u107 107) u121 121)⟩,⟨⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R (R Z2752 u119 119) u125 125),(R (R (R Z564 u79 79) u91 91) u107 107),(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨Z1130,Z3463,Z1130,Z1130⟩,⟨(R (R Z1769 u33 33) u51 51),Z3951,(R (R Z1769 u33 33) u51 51),(R (R Z1769 u33 33) u51 51)⟩,(R u60 (R u43 Z2233 43) 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2356,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z720,(R u90 Z3010 90),Z720,Z720⟩,⟨(R u90 Z1267 90),Z3620,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u98 Z1936 98)⟩,⟨⟨(R Z270 u2 2),(R Z2459 u47 47),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z816,(R (R Z3225 u125 125) u128 128),Z816,Z816⟩,⟨(R Z1470 u31 31),Z3762,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u120 Z2043 120)⟩,⟨⟨Z389,(R (R u115 Z2643 115) u119 119),Z389,Z389⟩,⟨Z1037,Z3335,Z1037,Z1037⟩,⟨(R u96 (R u90 Z1539 90) 96),Z3874,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,(R u98 Z2145 98)⟩,⟨⟨Z618,(R u120 Z2781 120),Z618,Z618⟩,⟨(R Z1154 u31 31),Z3488,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u98 Z1827 98),(R (R Z4111 u57 57) u121 121),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R (R Z2273 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2363,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u63 Z3126 63),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3641,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,Z1958⟩,⟨⟨(R u15 Z308 15),(R (R Z2484 u111 111) u128 128),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 Z822 96),(R u63 Z3234 63),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3803,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u120 Z2051 120)⟩,⟨⟨(R u65 Z446 65),Z2704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1063,Z3363,Z1063,Z1063⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3883,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,(R u98 Z2157 98)⟩,⟨⟨(R u15 Z630 15),(R u63 Z2820 63),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3525,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1856,(R (R Z4166 u57 57) u121 121),Z1856,Z1856⟩,(R (R Z2325 u111 111) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1552437 ok1552437)
