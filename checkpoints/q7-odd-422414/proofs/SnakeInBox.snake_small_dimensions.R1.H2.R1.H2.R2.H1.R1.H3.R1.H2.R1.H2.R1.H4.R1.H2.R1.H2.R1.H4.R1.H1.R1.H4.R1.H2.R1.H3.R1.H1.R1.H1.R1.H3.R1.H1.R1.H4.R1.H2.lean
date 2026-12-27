import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2457765 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 10604183582) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 102816082665643) (lf 114363102478534) (lf 134706416615604)) (node (node (lf 3422740499) (lf 117661569302606) (lf 3422740499) (lf 3422740499)) (lf 3557187605) (lf 12617996333166656897046) (lf 3326257)) (node (lf 50029725442059) (lf 102816351084699) (lf 121510733389981) (lf 3473761)) (node (lf 18143888220177) (lf 5436416071) (lf 108807751456828358694338600) (lf 11678122000))) (node (node (node (lf 13490135177) (lf 12483674170) (lf 13490135177) (lf 13490135177)) (lf 12684992683) (lf 114912858316945) (lf 1711436585126035516)) (node (node (lf 17044108140563) (lf 133055269191766) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 8120901719) (lf 3178813)) (node (lf 102265185861787) (lf 12685107357) (lf 6241853473) (lf 3391851)) (node (lf 352291) (lf 15638012041) (lf 129207784521898) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 117659958689846) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 120410953392339) (lf 3211535)) (node (node (lf 12282224791) (lf 1876080) (lf 12282224791) (lf 12282224791)) (lf 101167352037526) (lf 1794139) (lf 3342663)) (node (lf 121508719730837) (lf 103366442483872) (lf 133056343867619) (lf 3424627)) (node (lf 1324087979945549858) (lf 129207314784459) (lf 62129454063665) (lf 10201563160))) (node (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 63225878470707) (lf 7852433429) (lf 3178789)) (node (node (lf 101715094446217) (lf 16241279088) (lf 101715094446217) (lf 101715094446217)) (lf 12416622745) (lf 1810525) (lf 3342675)) (node (lf 86441664369572614550765582) (lf 56630151028807) (lf 128108608643271) (lf 3391869)) (node (lf 7046832169) (lf 14832771277) (lf 134156727763122) (lf 10469965852)))) (node (node (node (node (lf 1630345) (lf 12482723875) (lf 1630345) (lf 1630345)) (lf 102266259734699) (lf 113813011087502) (lf 66527500640313)) (node (node (lf 5570453523) (lf 126457662455886) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 119311441748119) (lf 3359031)) (node (lf 32437673615371) (lf 103366643761306) (lf 121510263619740) (lf 3162467)) (node (lf 88521357631641) (lf 5973352521) (lf 1925227) (lf 113259361976336))) (node (node (node (lf 2885804043) (lf 14631157850) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 50033618231379) (lf 3187075)) (node (node (lf 47832447000599) (lf 15369715802) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930775) (lf 8120901717) (lf 3277119)) (node (lf 1286173) (lf 12684992669) (lf 12986931216839938277408) (lf 3244397)) (node (lf 434217) (lf 58829979623499) (lf 62129722712109) (lf 102264782405656))) (node (node (node (lf 43432789794827) (lf 126456051843126) (lf 43432789794827) (lf 43432789794827)) (lf 11879702701) (lf 119861130461395) (lf 3277077)) (node (node (lf 963870386419859607) (lf 1876088) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524279136309) (lf 12765570287955625001034) (lf 3244363)) (node (lf 8117414157133615939732) (lf 811075) (lf 860261) (lf 3342709)) (node (lf 127005338443943) (lf 128657491853515) (lf 1657386792259289136) (lf 100066027552796))) (node (node (node (lf 97316510998665) (lf 12483231802) (lf 97316510998665) (lf 97316510998665)) (lf 92487031319405306755432466) (lf 14295916693) (lf 3309861)) (node (node (lf 6789122479188201341064) (lf 16241361010) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638710399027) (lf 6241869853) (lf 3473751)) (node (lf 720663361889681550) (lf 12027736546106405347394) (lf 127558852821158) (lf 3506557)) (node (lf 15637749927) (lf 14832738445) (lf 66528306159701) (lf 100066161770526)))) (node (node (node (node (lf 1368215) (lf 1876003) (lf 1368215) (lf 1368215)) (lf 3288703019) (lf 5436465225) (lf 1693419987324829752)) (node (node (lf 46731190542357) (lf 13825409102) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 118761685926038) (lf 3522871)) (node (lf 50031738707979) (lf 68723570860077) (lf 778271) (lf 3408231)) (node (lf 10805829785) (lf 99135754527527676485877768) (lf 1630362445917470762) (lf 15369109520))) (node (node (node (lf 5033517067) (lf 15704899690) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 63227623530515) (lf 3293443)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947558) (lf 5973286937) (lf 3178821)) (node (lf 85837127663781805736230924) (lf 4228309023) (lf 1585317652275527712) (lf 3408241)) (node (lf 1482921) (lf 50033081278475) (lf 68727060930605) (lf 119856968712216))) (node (node (node (lf 13892722831) (lf 12214796342) (lf 13892722831) (lf 13892722831)) (lf 11879686289) (lf 1744981) (lf 3277083)) (node (node (lf 84628054252200188107210772) (lf 15435956326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279119897) (lf 121510733439179) (lf 3359055)) (node (lf 1302559) (lf 1745097) (lf 1908965) (lf 3424633)) (node (lf 127005875364007) (lf 6241787981) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 6493974569610265067656) (lf 14630469699) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213631667) (lf 16443482325) (lf 3326247)) (node (lf 7969822190145161576584) (lf 32439015923739) (lf 6241820701) (lf 3440987)) (node (lf 87971601760398) (lf 127008023060679) (lf 66528037642343) (lf 3441023)) (node (lf 15637881001) (lf 44535523139599) (lf 68727597867093) (lf 117658348077086)))) (node (node (node (node (lf 22541666230281) (lf 16241279011) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 7583965261) (lf 68726792364093)) (node (node (lf 98966516727957) (lf 15369683030) (lf 98966516727957) (lf 98966516727957)) (lf 16443187381) (lf 1777753) (lf 3391803)) (node (lf 102815008792731) (lf 11658617006051033448476) (lf 6376054863) (lf 3211625)) (node (lf 10805813393) (lf 14564335817) (lf 129207851638955) (lf 133050571571216))) (node (node (node (lf 95118293082253) (lf 1425532) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 63228026183699) (lf 3482023)) (node (node (lf 118208171548823) (lf 15436914790) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957927) (lf 119311441666201) (lf 3293509)) (node (lf 103914386186381) (lf 1548449) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 130307900154029) (lf 128653061865496))) (node (node (node (lf 11745353871) (lf 117660227125306) (lf 11745353871) (lf 11745353871)) (lf 32439284441139) (lf 5704933397) (lf 3440927)) (node (node (lf 101715094462613) (lf 15704391786) (lf 101715094462613) (lf 101715094462613)) (lf 12416639157) (lf 120960977617050) (lf 3490127)) (node (lf 18144022421519) (lf 1876181) (lf 1612345848116297798) (lf 3539321)) (node (lf 3288670247) (lf 14027432139) (lf 1666395090623021106) (lf 126454307012636))) (node (node (node (lf 7674638256168252850312) (lf 917571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133053390700723) (lf 1761367) (lf 3326251)) (node (lf 17044376608779) (lf 11584825526706189451290) (lf 68725718556701) (lf 3318163)) (node (lf 2214846493) (lf 14430101703) (lf 66527500754985) (lf 83572547584016)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 112434676543674628493180980) (lf 126454441230366))))) (node (node (node (node (node (lf 1171593) (lf 10604216350) (lf 1171593) (lf 1171593)) (lf 129204361732267) (lf 936862535504150670) (lf 134705476960436)) (node (node (lf 5570224147) (lf 119860592590926) (lf 5570224147) (lf 5570224147)) (lf 7852171315) (lf 12617996333166656798742) (lf 3162419)) (node (lf 50031738724379) (lf 846779546229620890) (lf 121510666338508) (lf 3490145)) (node (lf 2214830105) (lf 5973286983) (lf 128108541542600) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 1425475) (lf 92919001391241) (lf 92919001391241)) (lf 11611234445) (lf 114912858284177) (lf 778303)) (node (node (lf 30238247673875) (lf 14362280022) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 5973401625) (lf 3244349)) (node (lf 119857371906203) (lf 103916399665309) (lf 6241787937) (lf 3441003)) (node (lf 417827) (lf 1663051) (lf 1941613) (lf 10200834072))) (node (node (node (lf 17043571204107) (lf 119858981978166) (lf 17043571204107) (lf 17043571204107)) (lf 62125695672337) (lf 133605092925651) (lf 3244303)) (node (node (lf 14429708439) (lf 16241279077) (lf 14429708439) (lf 14429708439)) (lf 100617260679318) (lf 51133398278171) (lf 3424585)) (node (lf 121508719730829) (lf 581699) (lf 133056612303075) (lf 3473779)) (node (lf 1324114368224616482) (lf 129207314800843) (lf 1657386792527921232) (lf 86871887822876))) (node (node (node (lf 26939175837705) (lf 128655343566906) (lf 26939175837705) (lf 26939175837705)) (lf 63225610002451) (lf 14564368595) (lf 3195173)) (node (node (lf 119307280490633) (lf 983152) (lf 119307280490633) (lf 119307280490633)) (lf 12416524441) (lf 6241869909) (lf 3359063)) (node (lf 86441664369572064459407374) (lf 56630687899719) (lf 128108608413863) (lf 3416479)) (node (lf 7046897705) (lf 15906513101) (lf 133605831098546) (lf 10469998620)))) (node (node (node (node (lf 1237135) (lf 13825064995) (lf 1237135) (lf 1237135)) (lf 128654538801323) (lf 1712209) (lf 1693419988130267224)) (node (node (lf 1220629) (lf 128656685744206) (lf 1220629) (lf 1220629)) (lf 7852171285) (lf 119311441649815) (lf 3408183)) (node (lf 50029859659787) (lf 102816283967642) (lf 778331) (lf 3309923)) (node (lf 88521357631633) (lf 7047094345) (lf 59930565173323) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 1425509) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 63227757764691) (lf 3195139)) (node (node (lf 30238650327059) (lf 126458467762266) (lf 30238650327059) (lf 30238650327059)) (lf 31339772698647) (lf 5973385241) (lf 3326271)) (node (lf 33537319477275) (lf 851282596235411612) (lf 1585318752055656480) (lf 3309933)) (node (lf 434221) (lf 50032947060747) (lf 68726792478797) (lf 10201096216))) (node (node (node (lf 1216014781417381898) (lf 128655075131446) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 11879702697) (lf 133055269994707) (lf 3211543)) (node (node (lf 1253401) (lf 1015909) (lf 1253401) (lf 1253401)) (lf 31339772715033) (lf 12765570287955625000986) (lf 3342667)) (node (lf 8117414157133615939724) (lf 630857) (lf 893029) (lf 3252619)) (node (lf 12282306727) (lf 1679437) (lf 13577312604388730732592) (lf 102265050841116))) (node (node (node (lf 114910844559501) (lf 12483264570) (lf 114910844559501) (lf 114910844559501)) (lf 102816619602099) (lf 14832836821) (lf 3326245)) (node (node (lf 7969714099905612644488) (lf 1015928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399019) (lf 68725718605901) (lf 3490135)) (node (lf 720663361889681550) (lf 12027736550504451858498) (lf 127558852591782) (lf 3359103)) (node (lf 12416589993) (lf 15906480269) (lf 66528306159669) (lf 102265185058846)))) (node (node (node (node (lf 1630359) (lf 15435874339) (lf 1630359) (lf 1630359)) (lf 4094009387) (lf 7583965263) (lf 68727329366109)) (node (node (lf 10182981059645553156114) (lf 13825441870) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 972895731106496662) (lf 3211577)) (node (lf 85231410240267290920763402) (lf 68723570860061) (lf 6376087639) (lf 3424615)) (node (lf 10805829777) (lf 14027399367) (lf 1630362445917274154) (lf 126453501706256))) (node (node (node (lf 15944059559947) (lf 1425520) (lf 15944059559947) (lf 15944059559947)) (lf 97318524510351) (lf 63228026216531) (lf 3326211)) (node (node (lf 10256777044238889312274) (lf 14630715482) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 11437260579666835947542) (lf 8120901657) (lf 3195205)) (node (lf 121506840682651) (lf 1432179320012849182) (lf 1859683) (lf 3441009)) (node (lf 1876137) (lf 58829174300683) (lf 68726792233005) (lf 10201374744))) (node (node (node (lf 96217938927759) (lf 12214829110) (lf 96217938927759) (lf 96217938927759)) (lf 11879653521) (lf 5973385299) (lf 3522845)) (node (node (lf 84628054252200188107210760) (lf 133056342933606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279021593) (lf 121510733439131) (lf 3408207)) (node (lf 18144022454295) (lf 1876169) (lf 1941733) (lf 3449251)) (node (lf 15503581351) (lf 7315529805) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 7674566190327676371080) (lf 1876035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102266796671155) (lf 14832803989) (lf 3162411)) (node (lf 7969822190145161560200) (lf 11584834534455804051498) (lf 8389369933) (lf 3473755)) (node (lf 87421510402190) (lf 14430052551) (lf 62129454243913) (lf 3473791)) (node (lf 15637749897) (lf 44535523106831) (lf 68727597867061) (lf 119857371365406)))) (node (node (node (node (lf 40133852274697) (lf 983075) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 7583965257) (lf 1711436585663037532)) (node (node (lf 116560313385109) (lf 126458199326806) (lf 116560313385109) (lf 116560313385109)) (lf 12685058197) (lf 5973401685) (lf 3440955)) (node (lf 120407194837147) (lf 11658900734476825231388) (lf 6376054815) (lf 3309929)) (node (lf 10805780625) (lf 15638077641) (lf 129758144512202) (lf 9664659472))) (node (node (node (lf 112710479126669) (lf 102266795671606) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 102157552558725185994768402) (lf 3514795)) (node (node (lf 12282175639) (lf 15704342629) (lf 12282175639) (lf 12282175639)) (lf 101717107957911) (lf 119311374647496) (lf 3342661)) (node (lf 103914654638221) (lf 1515697) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 125356406571176) (lf 99740291233316286277107722) (lf 130307430383788) (lf 10201464856))) (node (node (node (lf 13892837519) (lf 119859250413626) (lf 13892837519) (lf 13892837519)) (lf 63225610018867) (lf 6241853525) (lf 3473695)) (node (node (lf 119307280507029) (lf 133056611369066) (lf 119307280507029) (lf 119307280507029)) (lf 12416639145) (lf 120960977551514) (lf 3162451)) (node (lf 17044242358287) (lf 125358554317000) (lf 1612345848116297766) (lf 3187075)) (node (lf 3825541159) (lf 14832738507) (lf 133605898215603) (lf 128653330300956))) (node (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 48934106587159) (lf 3178801)) (node (lf 32437673631771) (lf 11584834533905444192282) (lf 68725718491165) (lf 3375457)) (node (lf 18144022437905) (lf 15503843527) (lf 66528037642313) (lf 85771570872336)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 112434676557187076642734132) (lf 128653464518686))))) (node (node (node (node (node (lf 1237129) (lf 1425443) (lf 1237129) (lf 1237129)) (lf 129205167038635) (lf 114363102478478) (lf 66528306077785)) (node (node (lf 3422773267) (lf 13825253454) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 12617996332616565440534) (lf 3277107)) (node (lf 32437673615379) (lf 103366643826858) (lf 121510666338460) (lf 3514795)) (node (lf 2214830097) (lf 7047028807) (lf 1049465172316979368) (lf 102264245534736))) (node (node (node (lf 110511187435657) (lf 13825851470) (lf 110511187435657) (lf 110511187435657)) (lf 15906218155) (lf 114912656949392) (lf 25636356158)) (node (node (lf 30238650343447) (lf 14362312790) (lf 30238650343447) (lf 30238650343447)) (lf 34638441930803) (lf 66526426882121) (lf 3277117)) (node (lf 119859250954395) (lf 103916399599773) (lf 5973352481) (lf 3457387)) (node (lf 811043) (lf 50033081294923) (lf 68727060930667) (lf 11678187544))) (node (node (node (lf 43431850270731) (lf 12214640694) (lf 43431850270731) (lf 43431850270731)) (lf 62125695639569) (lf 133605361361107) (lf 3522833)) (node (node (lf 118209782210711) (lf 16242221170) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 51133398212635) (lf 3162443)) (node (lf 6936696433977169445004) (lf 614467) (lf 1876069) (lf 3506547)) (node (lf 100617059377319) (lf 119860593524939) (lf 1657386792527921200) (lf 10469269532))) (node (node (node (lf 82209907429036952849072136) (lf 12483166266) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92484965266054652776169490) (lf 14832804051) (lf 3227941)) (node (node (lf 119309428007061) (lf 1015920) (lf 119309428007061) (lf 119309428007061)) (lf 833265998702641304) (lf 6241869901) (lf 3408215)) (node (lf 88521357615255) (lf 56630687948871) (lf 127008828350631) (lf 3441021)) (node (lf 11879653543) (lf 14027432077) (lf 2007157) (lf 10603487262)))) (node (node (node (node (lf 1368207) (lf 14362001443) (lf 1368207) (lf 1368207)) (lf 128655344107691) (lf 5436465229) (lf 1693419988130267192)) (node (node (lf 15944596496403) (lf 13825343566) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 118211661586583) (lf 3424567)) (node (lf 50031738740763) (lf 1548349) (lf 778327) (lf 3342691)) (node (lf 10805829789) (lf 7047159881) (lf 59930564976683) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 1876142) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 63228026200147) (lf 3227907)) (node (node (lf 47830836371475) (lf 128657491050586) (lf 47830836371475) (lf 47830836371475)) (lf 30239992635415) (lf 66526426865689) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 1585318752055590944) (lf 3285391)) (node (lf 10773348927599370633250) (lf 58829040082955) (lf 68726792478765) (lf 113259898847256))) (node (node (node (lf 10671497359) (lf 12214730806) (lf 10671497359) (lf 10671497359)) (lf 97318524493969) (lf 133055538430163) (lf 3522841)) (node (node (lf 31338296188951) (lf 1876092) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136297) (lf 12765570287955624935450) (lf 3391821)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 958565) (lf 3375481)) (node (lf 127005875314855) (lf 5436448843) (lf 1990771) (lf 10469531676))) (node (node (node (lf 114910844559497) (lf 13825065027) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 16443449557) (lf 3211559)) (node (lf 7969822190145161576596) (lf 33539064487963) (lf 68725718605853) (lf 3359067)) (node (lf 87971601793174) (lf 118211393167559) (lf 127008761233574) (lf 3383707)) (node (lf 15637815465) (lf 1695823) (lf 68727329415253) (lf 10603749406)))) (node (node (node (node (lf 1630375) (lf 15704342563) (lf 1630375) (lf 1630375)) (lf 7315234859) (lf 5436465169) (lf 68727329366077)) (node (node (lf 99516339658901) (lf 119861129461846) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 118761685827734) (lf 3326265)) (node (lf 85232590957988797898440714) (lf 68723570810909) (lf 6376087631) (lf 3457383)) (node (lf 88521223381137) (lf 14564270279) (lf 1630361895557480490) (lf 128652524994576))) (node (node (node (lf 42332338626571) (lf 16241770610) (lf 42332338626571) (lf 42332338626571)) (lf 97318524477583) (lf 50033618214931) (lf 3350935)) (node (node (lf 10671562903) (lf 14630748250) (lf 10671562903) (lf 10671562903)) (lf 11437260579666835849238) (lf 66526426767385) (lf 3227973)) (node (lf 86322065875085) (lf 1548473) (lf 63229100089443) (lf 3457393)) (node (lf 1482925) (lf 58829979607051) (lf 110016382146554406048989228) (lf 15369175064))) (node (node (node (lf 113810124972175) (lf 12482797626) (lf 113810124972175) (lf 113810124972175)) (lf 797232803100295312) (lf 6241820755) (lf 3359007)) (node (node (lf 84628054252200188107194376) (lf 15436021862) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11511025036863824265240) (lf 120410684874907) (lf 3440975)) (node (lf 18144022454287) (lf 1745101) (lf 2007269) (lf 3473785)) (node (lf 15503646887) (lf 7315628109) (lf 1666395641519816754) (lf 10469810204))) (node (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133053122248883) (lf 16443416725) (lf 3244331)) (node (lf 1269787) (lf 11584834534455804051482) (lf 6241755165) (lf 3490139)) (node (lf 1318945) (lf 15503794375) (lf 62129454243881) (lf 3506559)) (node (lf 8560118009301034123400) (lf 43435743043599) (lf 68727329169461) (lf 10604027934)))) (node (node (node (node (lf 10268844169) (lf 1015843) (lf 10268844169) (lf 10268844169)) (lf 7315234829) (lf 5436416017) (lf 1711436585663037500)) (node (node (lf 116560313417877) (lf 128657222615126) (lf 116560313417877) (lf 116560313417877)) (lf 16443220149) (lf 66526426882133) (lf 3473723)) (node (lf 120409073885339) (lf 12685107381) (lf 6375989279) (lf 3342697)) (node (lf 725166411895472272) (lf 15638143177) (lf 129758144512170) (lf 9664692240))) (node (node (node (lf 112161729937549) (lf 12214362166) (lf 112161729937549) (lf 112161729937549)) (lf 96768768655502) (lf 102158438002440724053245970) (lf 3547567)) (node (node (lf 14429659287) (lf 15705350250) (lf 14429659287) (lf 14429659287)) (lf 101167352135846) (lf 119311374549144) (lf 3162439)) (node (lf 103914386137229) (lf 1515681) (lf 133606435250403) (lf 3359091)) (node (lf 1368103) (lf 120410416455883) (lf 62129722695761) (lf 133051108442136))) (node (node (node (lf 13892968591) (lf 12483076154) (lf 13892968591) (lf 13892968591)) (lf 63225878454323) (lf 7852466261) (lf 3490079)) (node (node (lf 119307280507017) (lf 15704457322) (lf 119307280507017) (lf 119307280507017)) (lf 12416639129) (lf 990912328639266970) (lf 3277139)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 1612345848116068390) (lf 3219847)) (node (lf 7046766631) (lf 15906480331) (lf 134156727894226) (lf 10469900316))) (node (node (node (lf 5570207763) (lf 983107) (lf 5570207763) (lf 5570207763)) (lf 3825639475) (lf 48934106488855) (lf 3211569)) (node (lf 50029859676187) (lf 103916399648923) (lf 105181121517887267174711324) (lf 3408225)) (node (lf 2214846489) (lf 15503909063) (lf 66528037642281) (lf 86871082516496)) (node (lf 10994520700901422022666) (lf 12322848423038629232654) (lf 134706483601589) (lf 10604118046))))) (node (node (node (node (node (lf 1368201) (lf 12214255651) (lf 1368201) (lf 1368201)) (lf 129205167055019) (lf 114363102445710) (lf 66528306077753)) (node (node (lf 5570256915) (lf 15369617486) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 119311441748167) (lf 3309875)) (node (lf 50029859659795) (lf 103366643826842) (lf 121510666272924) (lf 3539297)) (node (lf 2214797329) (lf 4899528713) (lf 128108407095464) (lf 9664225296))) (node (node (node (lf 1812062219) (lf 14362722390) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 1728595) (lf 3162371)) (node (node (lf 47830836387863) (lf 14630559834) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930791) (lf 66526426882073) (lf 3309885)) (node (lf 119859250970779) (lf 12685058205) (lf 1585318752055656528) (lf 3506539)) (node (lf 335907) (lf 58829174317131) (lf 62129722712141) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 15369420854) (lf 43432789811215) (lf 43432789811215)) (lf 1369121227708629008) (lf 133605361377491) (lf 3178773)) (node (node (lf 14429905047) (lf 983141) (lf 14429905047) (lf 14429905047)) (lf 31339772813337) (lf 50033349713947) (lf 3195211)) (node (lf 8117288054694580748428) (lf 680003) (lf 827491) (lf 3309941)) (node (lf 11745435815) (lf 128656686547147) (lf 1657386792527724592) (lf 11678220316))) (node (node (node (lf 97316511015049) (lf 133053390143546) (lf 97316511015049) (lf 97316511015049)) (lf 92487031301390908245950482) (lf 16443416787) (lf 3260709)) (node (node (lf 119309428007049) (lf 16241328242) (lf 119309428007049) (lf 119309428007049)) (lf 1531963) (lf 8389369947) (lf 3424599)) (node (lf 88521357615247) (lf 12027664488512367419458) (lf 127558852821190) (lf 3473789)) (node (lf 12416524455) (lf 15906611405) (lf 68727597867123) (lf 11678236702)))) (node (node (node (node (lf 1630351) (lf 14630469667) (lf 1630351) (lf 1630351)) (lf 1417261) (lf 62127843434573) (lf 1693419988130136120)) (node (node (lf 29139004497941) (lf 133054732320846) (lf 29139004497941) (lf 29139004497941)) (lf 12685058227) (lf 118761685926086) (lf 3506487)) (node (lf 50031738707987) (lf 68723570860085) (lf 778319) (lf 3359079)) (node (lf 88521357598865) (lf 7047028745) (lf 1630362445917470794) (lf 9664503824))) (node (node (node (lf 5033385995) (lf 15436464230) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 50033483997203) (lf 3260675)) (node (node (lf 47832446984211) (lf 14630649946) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 8120901705) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 4228341791) (lf 1585318751787155488) (lf 3375473)) (node (lf 1417385) (lf 58829979639883) (lf 68727060930637) (lf 117657945423896))) (node (node (node (lf 11745239183) (lf 133053121708086) (lf 11745239183) (lf 11745239183)) (lf 11879702673) (lf 133055538446547) (lf 3244315)) (node (node (lf 84628054144109948558278664) (lf 128658296356966) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3457357)) (node (lf 8117414157133615890572) (lf 1679561) (lf 1876195) (lf 3408249)) (node (lf 12282355879) (lf 6241755211) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 114910844690577) (lf 14362001475) (lf 114910844690577) (lf 114910844690577)) (lf 133603213615283) (lf 14564368533) (lf 3309863)) (node (lf 7969822186296669536392) (lf 33539064422427) (lf 8389369941) (lf 3391835)) (node (lf 87971601793166) (lf 13893181639) (lf 1908841) (lf 3408255)) (node (lf 12416524425) (lf 44535523139655) (lf 68727329415221) (lf 113260301500446)))) (node (node (node (node (lf 891803995751956616) (lf 917539) (lf 891803995751956616) (lf 891803995751956616)) (lf 4094042157) (lf 62127843434513) (lf 68727329235005)) (node (node (lf 117108525703317) (lf 14362124374) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 118211594469526) (lf 3359035)) (node (lf 85232590957989897410068490) (lf 68723570745373) (lf 6376087583) (lf 3506535)) (node (lf 10805813401) (lf 15638012103) (lf 130307900334283) (lf 9664593936))) (node (node (node (lf 42333143965709) (lf 1425528) (lf 42333143965709) (lf 42333143965709)) (lf 792729753094504590) (lf 63227757748243) (lf 3449251)) (node (node (lf 100615985504407) (lf 15435874405) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 119311441764505) (lf 3260741)) (node (lf 103914386186389) (lf 1548465) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 110016824868412175078228012) (lf 126454038577176))) (node (node (node (lf 113811198713999) (lf 113262180548666) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 7852433491) (lf 3408159)) (node (node (lf 84122774184073) (lf 15436054630) (lf 84122774184073) (lf 84122774184073)) (lf 11511308765289616048152) (lf 120960977617098) (lf 3457359)) (node (lf 34636831121435) (lf 1876173) (lf 1892455) (lf 3506553)) (node (lf 1384489) (lf 100344827939109294114947084) (lf 1666395641519685682) (lf 15369207836))) (node (node (node (lf 7674638256168252850316) (lf 15704342595) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133053390684339) (lf 9003002018649834406036) (lf 3309867)) (node (lf 17044376608787) (lf 11584834534455803985946) (lf 8389369885) (lf 3244381)) (node (lf 18144022470681) (lf 127008023109831) (lf 66527500755017) (lf 3539327)) (node (lf 1400875) (lf 12322848423588720623686) (lf 112434528969722038816768052) (lf 15369224222)))) (node (node (node (node (lf 11342651529) (lf 12215238710) (lf 11342651529) (lf 11342651529)) (lf 11879686315) (lf 7583965201) (lf 1711436585662906428)) (node (node (lf 1237015) (lf 14362214486) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 5973401673) (lf 3522875)) (node (lf 120409073901723) (lf 12685107373) (lf 6241853521) (lf 3359083)) (node (lf 319523) (lf 14564270217) (lf 129758144315562) (lf 85772107743256))) (node (node (node (lf 112161730035853) (lf 113261912113206) (lf 112161730035853) (lf 112161730035853)) (lf 96218677297294) (lf 102158438020455122562727954) (lf 3383707)) (node (node (lf 118209782161559) (lf 917605) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135830) (lf 119311240331416) (lf 3211591)) (node (lf 121506572181645) (lf 1450145) (lf 128658297356515) (lf 3391859)) (node (lf 56628540153895) (lf 129206509478091) (lf 62129722695729) (lf 10201530392))) (node (node (node (lf 113811198828687) (lf 15369453626) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 7852499029) (lf 3522847)) (node (node (lf 119309428007063) (lf 15704490090) (lf 119309428007063) (lf 119309428007063)) (lf 101717107875993) (lf 120410617757850) (lf 3293523)) (node (lf 86441664369572614550798350) (lf 47834058006599) (lf 1612345298024710182) (lf 3375485)) (node (lf 3825606697) (lf 13758980237) (lf 134156727894194) (lf 133051376877596))) (node (node (node (lf 1812127763) (lf 1015875) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 12617996333166656897094) (lf 3244337)) (node (lf 50029725442067) (lf 103916399583387) (lf 121510733455517) (lf 3440993)) (node (lf 2214846481) (lf 1646665) (lf 62129453998121) (lf 9663963152)) (node (lf 10994736873683535806474) (lf 114912858300615) (lf 134706416615636) (lf 133051511095326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfda476c447091d 0x23c620988ef8a1e 0x23ce1a183490ab1 0x23d60cf81a50ab5) (w 0x101247bc39906b5 0xe4c20248f98816 0x1db438748fb8812 0x19563b6865491fb)) (q (w 0x15c447fc4b30f6d 0x238c25987ba9203 0x241621084049207 0x1d4247fc8ff11a9) (w 0x1d4c39949078ea6 0x14f42b349098ea2 0x243625c835a9217 0x1bfa487c571105d))) (q (q (w 0x244e3a889118ea6 0x245e30789158a5e 0x218248cc5710c15 0x1bea48dc8ab021a) (w 0x1dd4312491d8caa 0x1974490c63b123f 0x1892492c1611247 0x1d34493c63f0ed6)) (q (w 0x24ae3b6874c9253 0x1daa496c76d0df5 0x1894497c6fb0eda 0x1d32499c52f1263) (w 0x24642ac893591fa 0x1db434b49378ae2 0x234420f87928d2f 0x1ff420f877c9273)))) (q (q (q (w 0x1ae437c86689277 0x183a49ec34d035a 0x18e438a493f9252 0x24624a1c55f1283) (w 0x24ac34449299252 0x251e1e184d6928b 0x135a4a4c1e90b0d 0x2c203494b888e)) (q (w 0x253e1ec88f6929b 0x1db43974951880e 0xd6a4aac76b12a7 0x1d5a4abc4210846) (w 0x18f432f49598c76 0x1ad43a587288cbf 0x8fa2dbc34d0b6e 0x73c1604729840e))) (q (q (w 0x2576138830492b7 0x257e45784e90fb9 0x18924b0c35d0811 0x1d3431f876b0a1a) (w 0x1faa4b1c4a10c1e 0x14ba4b2c7e7040e 0x12524b3c41f030e 0x143444a4969817a)) (q (w 0x4340af496b8a16 0x25464a8840892db 0x25be28585110fe5 0x216443484a11265) (w 0x25ce0e9856a92e3 0x1984341c75b0d05 0x5ca133c1ad04ce 0x11b42ee4975818a))))) (q (q (q (q (w 0x16124bbc4430922 0x180a2b1c3970ac6 0xc3c30e45858532 0xe6424a49798be6) (w 0x254c387497b8726 0x15744bfc5c312fb 0x17124c0c5a50ae2 0x16942b886111212)) (q (w 0x261614682729307 0x253a4c3c33d02e1 0x7442b4498988c6 0x263617081ba9317) (w 0x263e3b087630df9 0x5b24c8c0b902e1 0x264e3f388270172 0x3ca4cac05f02dd))) (q (q (w 0x18fc3af4997858a 0x266e38287029333 0x1b6236bc7370dad 0x18dc34646d98e0a) (w 0x267648e852c8d1b 0x1bb24cfc32d0fd5 0x268e37d89a18eda 0x1d7a4d2c7630d31)) (q (w 0x18d435d49a79342 0x26ae1bb84009353 0x26323b8c7710c49 0x12dc486498d85c6) (w 0x1fbc28d8880921b 0x147428c87f0935b 0x256430749ad935a 0x26be12b82f492b3)))) (q (q (q (w 0x1b9a4d8c63b0d1d 0x1db437149b38ea6 0x19624dbc74d136b 0x1cdc3b949b98d1a) (w 0x25664ac86ea9377 0x21424dec9b30da9 0x1bea4dfc8410942 0x1d8c3b049c1936a)) (q (w 0x18ee31d865c9387 0x6b4349875d0cc5 0x271612481ba8cbb 0x8ea4e3c8cd1072) (w 0x92c41c49c980be 0x22640dd49c7938e 0x2736358834c9397 0x19aa4e7c8cd0375))) (q (q (w 0x177a31ac1ad0c6a 0x5ca335c54f0aaa 0x143442c49d1823e 0x2756103859e93a7) (w 0x14c2345c9a50d15 0x14f42ce49d7931e 0x276e286852c93b3 0x1bec4eec76d0da1)) (q (w 0x27863b186ee93bf 0x1b5c32d49e38dca 0x11cc0a0809c8cb7 0xcbc41041418536) (w 0x1d4c36a429b8fce 0x27960e8856a8dab 0x22aa4f3c1d1047d 0x15724f4c8d30866)))))) (q (q (q (q (q (w 0x1fe43fe89eb8ae2 0x27b44be85c893db 0x25f63fc87fd0ae2 0x27b628685110fe1) (w 0x1ffc4f7c5350ff5 0x2724f9c51113e3 0x14443fb49f58522 0x25f64be880093ef)) (q (w 0x27e62a785550bb9 0xc124fdc7050ee9 0x10924fec31d04d6 0x101c204839907b2) (w 0x18e631c873493ff 0x280641384a1106d 0x280e2a983e30b75 0x28161a883550849))) (q (q (w 0x1d34503c76d0e3d 0x170c48486109413 0x28361bd84069417 0x283e0d781b505c9) (w 0x28461d1842709bd 0xf22509c7530e81 0x254c38f4a1587b2 0x28663b6873c942f)) (q (w 0x2e450dc18902d9 0x137c1ed83c6943b 0x1743f34a1f89b2 0x2886288850f0fde) (w 0x1cf2511ca190e5d 0x244c298473d9332 0x28963a686109333 0x285e2e38a170b25)))) (q (q (q (w 0x1d4430f86370ec9 0x289e20584068c6f 0x282e2d285711415 0x28a61468295060d) (w 0x189a515c9c30e9d 0x43308a2d8eb6 0x1543c24a2f835a 0x183a518c8570fd6)) (q (w 0x179c4004a338966 0x1cfe3b1873e946b 0x28de2ea8a190e99 0x1eb251cc46f0139) (w 0x28d44014a3b8322 0x18a43138000946b 0x18fc38f85908c4f 0x18fc34482b28c53))) (q (q (w 0x1cc231fc74d04ae 0x4c203471f9386 0x28fe2f385d6947b 0x1422520c21f0419) (w 0x143c4474a4388ca 0x291e287883e948b 0x1362524c50f1121 0x143c4414a4b823e)) (q (w 0x98417d4a4d8a16 0x18f434f4a4f8c46 0x1a7e1e1859a8c7b 0x2664519c2cf1465) (w 0x27c0b949998966 0x15062a7854094a3 0x5c234bc6970ebd 0x13dc30d4a5380b6))))) (q (q (q (q (w 0x295e1e1840894ab 0xf0c52cc50d1101 0x18424b5c50f12d6 0x29762988a5b9226) (w 0x1b4252fc5710c21 0x14443f7495392a6 0x25bc1e18a618a1e 0x29960fb823e94c7)) (q (w 0x81c11d4a67837a 0x29ae20f85c894d3 0x1fa2536c5110f41 0x9842ec4a6f8a22) (w 0x29662878a5894e3 0x1fea539c5110fcd 0x1cdc3924a758a22 0x293c2ca869d0e4b))) (q (q (w 0x884113823a8d3b 0x29e60f2823a94ef 0x1c8253dc26105e9 0x6443d747218ec6) (w 0x94c0384a7d859e 0x1d043a9872294ff 0xb3c2878a3a8e83 0x1d6c36d4a3b9492)) (q (w 0x2972524c6b10db7 0x1b1252ec41f0ae2 0xedc35886c58eb6 0x179c4494a81869a) (w 0x2a162d286209507 0x1cba543c05b0811 0x440b94a89936a 0x111c26f4a8b80b6)))) (q (q (q (w 0x2a3e2d285c6951b 0x1022548c7530e25 0x5424b4a9386ee 0x11ac1ad4a958022) (w 0xf844bd8491152f 0x2a6e02f84049533 0x2a7600680150805 0x1362495c92b0da1)) (q (w 0x262424a4a9f87b6 0x1a7629a869c9313 0xd6a550c379092d 0x1d8c3724aa388ca) (w 0x2a9e253860e954b 0x164a345c68b0565 0x17c2044aa98e4a 0x293c130868a9557))) (q (q (w 0x28b4358468b8c46 0x6c516c34d0002 0x3440698091011a 0x97c5174aad8302) (w 0xa743014aaf84b2 0x2ace13882c29563 0x2ad64128519104d 0x20a255bc31f0611)) (q (w 0x14fa55cc8270a26 0x143c412453f8a9e 0x14141aa85069577 0x2af620f852e8a0b) (w 0x124255fc7050e71 0x24344b44ac1888e 0x2b1623885dc9587 0x1002563c44509b2))))))) (q (q (q (q (q (q (w 0x24742954ac98786 0x2a7c26f4acb82ba 0x146c053815c953f 0x2b3e2f3893e959b) (w 0x1dba568c9310a55 0x18942648ad393c2 0x2b5e28584e715ab 0x2b6600c82d301a5)) (q (w 0x2b6e1d283b11459 0x2b761cd83930ad5 0x58256fc3c709ad 0xc1a570c2b31372) (w 0xbc42ec4ae3823e 0x17943054ae58b2a 0x2b9e2b385dd0ade 0x14ba574c5a50b1d))) (q (q (w 0x572575c4831382 0x28b2576c10d065e 0x14ba577c4350852 0x10540af8af1923a) (w 0x24543084af3808e 0x15c457ac4b3122b 0x2be61bb849695ef 0x8fa57dc4e70999)) (q (w 0x268c2954a7994f2 0x248437a4afd8996 0x18cc35686ca9243 0x5c257fc0010772) (w 0x2c0e02a8b01831e 0x2c0a55fcabf0e05 0xef44824b05816a 0x2c2613885de960f)))) (q (q (q (w 0x2c2e2b9841b0b85 0x5ba586c11902dd 0x2c460c58b0f8236 0x2c4e29789df07ed) (w 0x17824d8c9b10dd5 0xaca58ac299051a 0x24442954b179372 0x2bc40ae46e78dce)) (q (w 0x2bc620985c29223 0x14aa58cc4110a5d 0x10543c04b1b8966 0x1c2c29d8558963b) (w 0x2c860be87a4963f 0x27ee31289fb0dd5 0x248c5764b238906 0x2c963b7862495db))) (q (q (w 0xb02593c4f715a1 0x2b4216fc1cb05be 0xa6c41c8b2989ce 0x1d843b1876e9657) (w 0x186c597c625165b 0x1aee35d834c9663 0x3340ba80ed0f49 0x14ac24182c51667)) (q (w 0x1d3c37e86e50c1e 0x139c30d87610ec6 0x179423684751072 0x1d845528482966b) (w 0x139c59a861b013e 0x120a552c5e51072 0x1c5c371855f055e 0x1c0c37d87050eda))))) (q (q (q (q (w 0x2cd63af861c855f 0x15a259bc331103d 0x161c59cc567002a 0xd5429e85bb035e) (w 0x18944dd87149677 0x26ee41985710ab2 0x15c42ac89350c21 0x1a2249ac82f1066)) (q (w 0x5f4159852b125a 0x24d2344c331014a 0x189259ec49706ba 0x26ec4174b3f8ee6) (w 0x25fe4bf85589377 0x139c293898f0c35 0x10925a0c5e51072 0x24b42934b4380aa))) (q (q (w 0x104c4bf492d8ed6 0x1c143754b458ae2 0x2c41988b228dd7 0x2d1e5a288329647) (w 0x18825a4c5a306ca 0x2d1a596c625165a 0x2a942ee8b478a66 0x2d2e2d1851506ca)) (q (w 0x189417d863d0eed 0x246448485c285f7 0x242641788330ae2 0x1a425a6c16d0fcd) (w 0xacc3bb86918d5e 0x2d461678b4f8c4a 0x20942ee8b47106d 0x1244550835d08da)))) (q (q (q (w 0x2d1e2d180c7092e 0x2d4e24780130921 0x1a243f380c31679 0x20bc5a3881f059e) (w 0x139c41b84b70f4a 0x178412b85dd0a66 0x12642858b5308da 0x102c200468996a6)) (q (w 0x2a945a0882506ba 0x2a9641b85a31696 0x66c2124b3d905e 0xb741608341153a) (w 0xb7c0dd8229045a 0x16c4c342df8176 0x5f41a087e70576 0x63409242bb82ea))) (q (q (w 0x16c54ec17102e6 0x8b415d8b2b0182 0xb7c3d285bb0452 0x20a455c8355105a) (w 0x20945a588368577 0x9c4136882f0576 0x209c55c8b3d0bc2 0x100215dc8290d12)) (q (w 0x2a1a16fc405001e 0xcc415787e706ba 0x1c0c38287750c4a 0x2cae16f840b0a4e) (w 0x2cac4128b49106d 0x139c55285dd0a66 0x209c55c82bb103e 0xaee41788290d12)))))) (q (q (q (q (q (w 0x20a415d86891401 0x1a2600584088577 0x25fa552caa106f2 0x1094028840906ba) (w 0x25fe2b882df0816 0x20ca15dc2bb1071 0x1d8c3a78ab99232 0x1794273861b0ec2)) (q (w 0x20bc595c839106e 0x17742368b531402 0x168c41482bb0b2e 0x1c143b486208577) (w 0x2d062958b3d8e06 0x25fc41283651689 0xbd24bfc5a31066 0x25fc41b4b478626))) (q (q (w 0x17744138533105e 0x135c235847116a6 0x24224bfc2bb06aa 0x20dc50088330826) (w 0x11b45a985a30bca 0x165c1e185dd104a 0x149a15dc2bb12fe 0x25fe2e18909957e)) (q (w 0x1f9c5a4c19302e1 0x101c1ae80131646 0x102c20f878100a2 0x8225a5c833103e) (w 0x254c2e14b558602 0xaea5abc41311e2 0x180a15dc82d1676 0x2cee2ee85e30526)))) (q (q (q (w 0x12642474b59905a 0x15c45a2897f06ba 0x2d1441b4b5b906e 0x2d6c4174b5d86ca) (w 0x2d6e41284130a16 0x20945ad8b5d104d 0x139c417883305be 0xf742d18b590a66)) (q (w 0xaec1ad883907c6 0x4415f4b59905a 0x9c440f4b5b857a 0x20a25aec29b0662) (w 0xf9c1ee8b5909ae 0x2d6641682bb06b6 0x139c500841312fd 0x2d8629e8b3a96bf))) (q (q (w 0xaee41682bb16b2 0xb7a5acc9a30a59 0x5d44c94b6387c6 0x132c296833101ea) (w 0x1dcc37987010c4a 0x1cd425987370f4a 0x2d7c2e1897f08f2 0x168c5b188250826)) (q (w 0x15c428582bb084e 0x20e4273882f106e 0x125400a82c08ee7 0x1e9405f898d1327) (w 0x2d7c4bf84990966 0x207c16f88250826 0x16e441c84e70ee6 0x142c2d1882d07c6))))) (q (q (q (q (w 0x20bc41988370ae2 0x170c544847e8ee7 0x2cca544c41306ca 0x120429782c5013e) (w 0x1d5437487010c22 0x2cce2e187350e6e 0x2a2441282df0816 0x11a423188271402)) (q (w 0x15c43b9835b0886 0x168c4168833106e 0x142c41782bb084e 0x4ac0a487c68ee7) (w 0x2d7e0ba830d01ea 0x14414d819300ed 0x107c5a5878104e2 0x25fc114822f0816))) (q (q (w 0x20b427385bb15ae 0x20cc2b88a89104a 0x2d2e2d1882f0a16 0x24dc49a82870bf1) (w 0x1c2c3a3835d0a76 0x1ae402886f9080e 0x107c20c834d0f02 0x2014411840b0836)) (q (w 0x2ccc419882f1056 0x15c454488251696 0x173441988371402 0x142c21385a30b12) (w 0x118c23484510746 0x209c2cb84670bbe 0x20b41ee835b0886 0x1f9a228c82f0576)))) (q (q (q (w 0x1dca2cbc78102fe 0x2c40ae445188a2 0x2a2416f88248ee7 0x20cc41b8a010ae2) (w 0xd6c28683dd07c6 0x20a42238445104e 0x109c2d1882d08a2 0x1f9a228c82f0576)) (q (w 0x1892544c821023e 0x1d6c358495592aa 0x132a358c34d0e12 0x1bb4312852d02ae) (w 0x1d8c3b6876f0dfa 0x1d1a0abc7610ebe 0xd342fc86b90df2 0x1d862b885588ddb))) (q (q (w 0x2cce37f89b30901 0x136a5a5c2db0579 0xf9c2dc85a116aa 0x14f4222835b07ba) (w 0x1ad635a834c96ab 0x15bc5b1c37d0acd 0x26ac412841312fe 0x14f428584c10892)) (q (w 0x186a5b2c83909ce 0x2d9e2e1871f8e3e 0x2d8a5b4c58716c5 0xdf42b64b638a7a) (w 0x28045b48b6303d2 0xd6c1ee83e316ca 0x14f415d85a3105a 0x159a5b1c83308a2)))))))) (q (q (q (q (q (q (q (w 0x2da62c38b6586f6 0x15b25b5c53d16c9 0x2dac0f48b6d86f6 0x15bc59c4b6996d2) (w 0x2da629e8b6896d7 0xd7439b86e908fd 0x7a42e1856d0e6a 0x104c59c856f0b0e)) (q (w 0x209c5008b69104a 0x168c4168b630886 0x114429e82bb084e 0x15b239ac50b1066) (w 0x182a4a4c5671292 0x2d542ef85e516d6 0x1b8c3b6874d0a7a 0x209c500850d08fe))) (q (q (w 0x109c39a8829088e 0x25241ae88370576 0xaee41684510a7a 0x114634c87631649) (w 0xe8c16f469985ee 0x2c843f347358816 0xcb41988a889643 0x2d560c881709513)) (q (w 0x18c42b986f9163d 0xec421a800115de 0x1b4437188f108fe 0x1bec382876d0e2e) (w 0xd9428685270e06 0x43426646e38826 0x120c4e08526963f 0xd6c1df8aa496c7)))) (q (q (q (w 0x1ae41a64b69905a 0x156437c83610d73 0x17740d685330cd2 0x17942f885f303be) (w 0x1ce448c86110b92 0x1c0c38287570e2e 0x15c44bf85270b62 0xf0426b4b6b8826)) (q (w 0x2dac27084e71052 0x209455d8b530932 0x20ac402882316d2 0x20b41ad83cb105e) (w 0x18925b4c8371066 0x14cc2ee4b6f8a2e 0xd344d4867096e3 0xd8c15381db0382))) (q (q (w 0x18942ac855b0be2 0x1dd438b89190c22 0x149c38187050eae 0x20941df82df0816) (w 0x208c50084e716d6 0x15c41e5882b100a 0x209c289882f106e 0x2cec299883306b6)) (q (w 0x2daa153cb69105a 0xb7c4128ab51402 0xf0426b84e107c2 0x208c5b482a71052) (w 0xf2c417882b100a 0x20dc419882d06b6 0x8642db42a79072 0x1dd6489860a8e07))))) (q (q (q (q (w 0x18924d4c1790a55 0x277c296492d925a 0xd3255ac04707f2 0x1c1437a4a499492) (w 0xc0417d88208deb 0x167c26f81f701ea 0x2c4159470584ae 0x2dce494883296d3)) (q (w 0x1b8e27385af0dc5 0x24625b9cb73105d 0x25fa495c8f11256 0x42c5774b758b5e) (w 0x15456b8afb0fce 0xb7c20387810746 0x149c205841f0832 0x1db43b186fb0dde))) (q (q (w 0xd741b1876b0ede 0x208c41989bb0c4a 0x209c417882b100a 0x1b8c5a246ef89ce) (w 0x20ac40288231402 0x1dae4138365106e 0x20823b7cb5d0fcd 0x1dac41949bb865a)) (q (w 0x5ba3b5c82f0b9a 0x2dde0b68b5d8016 0x2d0c2044b798232 0x3040b84b4385be) (w 0xcb440f805b16f7 0x141c0c68b791042 0x141e3b7882506aa 0x27c3c08b030f49)))) (q (q (q (w 0x14ac241841f019a 0x1cdc37d86e90a4e 0x156438787150eda 0x20bc4198571126a) (w 0x30408c8272819b 0x2c140b8816f0132 0x16c20384250326 0x11dc14880cd06ba)) (q (w 0xd54377876f0a0e 0x280427384c1054e 0x14cc2c4876b104a 0x20dc41385e10bba) (w 0xf142cd40999072 0x2094371883288ef 0x162441588051046 0x2bec5af861e8a0f))) (q (q (w 0x1bfc37887650a56 0x1d4455c46e389ce 0x1cd429346e98ea6 0x1ba427386ff0dc6) (w 0x20e45008b2b0a0e 0x2642f2847508e2 0x20bc41b82a70b9a 0x16c4ff4099904e)) (q (w 0x1dbc0668b0506ba 0x139c25e84990dde 0x209c2c4876b104a 0x114417a4475906e) (w 0x14cc23a883888a3 0x26423685dd0bc2 0x1d844194099854e 0x104c5ba4475905e)))))) (q (q (q (q (q (w 0x2a8225ec57116d6 0x24d4167881f018a 0xd7406184968a0f 0x5f459445078a0e) (w 0x209428387e70ede 0x20144118833097a 0x139c41788371056 0x2d4c24c890d0f4a)) (q (w 0x20b42ee85e10a66 0x141e04c82a706aa 0x2d4a371cb370fcd 0xa9c28386e988da) (w 0x24da04cc8390132 0xd9425e8b450c26 0x3341ae8b42897b 0xf0c27087050ede))) (q (q (w 0x208c25e8825128e 0xd5415d882b100a 0x177429985e1105e 0x26441488271402) (w 0x20e441982a7106e 0x28044958832819b 0x251c1d1882506ca 0x3342f2847109ae)) (q (w 0x20a44178837054e 0x1c4a066c8270132 0x20cc23a88f10daa 0x1dbc0be891088eb) (w 0x125c04f80c30fce 0xe8c07a847506ba 0x243426b84d90f4a 0x2d4c209849908d6)))) (q (q (q (w 0x20dc1aa882d104a 0xa9c04c8829019a 0x20cc2ee85330bc2 0x12f61e18aa488eb) (w 0x33404c882908ea 0x26615380cd0dd2 0x20a2066c50d104d 0x2aec066850b097a)) (q (w 0x24bc29640998132 0x132a066c4e716de 0xc1a153c62515a6 0xd941fb44758642) (w 0x1b561b288f08a0f 0x2ce4500856f0c15 0x1d345a986ef906e 0x209447886d10eda))) (q (q (w 0x25241ae88330746 0x20b44a4837b105a 0x1c161bb848e8de3 0x17742f2846d0de1) (w 0x26415d853d0b36 0x1d341be86ee8de3 0xd7447886d10eda 0x2094419882d1292)) (q (w 0xd6c1df85dd0bca 0x166c1d1882d0de2 0x26615d80990a7a 0x57a368c1bd0ab5) (w 0xd741fd46ef808e 0x17fe2aa85fe8de3 0x18022b1c5510ac5 0x15542c246018aaa))))) (q (q (q (q (w 0x180e2aa86028b0b 0x161a2c1c5510b05 0x154c2dd45878aa2 0x11c62388ab08b77) (w 0x17e20ffc1a103fd 0xd0c1b545f98a9a 0xeee1a283ba86d7 0xeda1dcc3450771)) (q (w 0x15242c043b7868a 0x17ee2a685fa8b03 0x9a22fbc54d0bed 0x68c13242698346) (w 0x7060cf81c084cb 0x10fa2dac54b0b69 0xd1c21d443f868e 0x10f61a3843c8877))) (q (q (w 0x70a0fec1a103f9 0xd0c1b441c3833e 0xd9e1a1836686d3 0x14da29cc1a50a71) (w 0x69429d4537834a 0x1c3e2858afa8a77 0x2982389ca7d1145 0xcc43b947159476)) (q (w 0x99e0d182668e6b 0x2b823a8c34515fd 0x1434575476b8662 0x1dbe1a28ada8edb) (w 0x2bca3b9c50f1625 0x142c594492b8a3a 0x24d61a38aee925f 0x244249bc50d16c5)))) (q (q (q (w 0x142c57e49118a22 0x33628880cc93ff 0x2157c623055d 0x18cc00046318c62) (w 0x18ae31580008c67 0x2316c62d0001 0x19840d640018c5e 0x198633181ac8c5f)) (q (w 0x6b2331c6650359 0x19a40d646658cce 0x199e3558332835b 0xd32199c6a90665) (w 0x1adc1a646698d66 0xe463618390869b 0xf5a354c6cf07ad 0x1ddc31243d78d9a))) (q (q (w 0xf5e3b183d68c4b 0x1aa21c8c7530721 0x1abc32246a98e6e 0x1936357864c8c8b) (w 0x1c22329c6af0ca5 0x1d6c35e46ab8eb6 0x19ce3ad86728d5f 0x18aa359c75d0d8d)) (q (w 0x1d74330462b8eba 0x19a63ae86688cc3 0x198a316c74b0c59 0x1d2c35a46638e96) (w 0x639680008d6b 0xd32332c72d0cc9 0x1be436f434d8e5a 0x18c637c86308d6f))))))) (q (q (q (q (q (q (w 0x19c235cc6f90d71 0x1ab433c46718d5a 0x1a0635686808cf3 0x18ca34ac6ad0d29) (w 0x1ab433346338d5a 0x14e61a485388ccf 0x14ea29bc3490a6d 0x151c29c453b8692)) (q (w 0x14de2a385368a73 0x150a29dc5470a75 0x7a42b145438a9e 0x11c62aa84708ac7) (w 0x24aa356c51b0e69 0x146c59146bd82fe 0x1b1e4e989708d87 0x1002366c6130b85))) (q (q (w 0x56c1fe46cf86ba 0x26cc36b84cf090a 0x2c943b88b3f13c2 0x1be61be84488dbf) (w 0x1b4a283c3af0a0d 0x40c5a3470993c2 0xcb4062881e8e5b 0x1cde1c4893c8e6b)) (q (w 0x1d2e2bb85791279 0xc2c18382210415 0x1d6e4aa85c68ea7 0x1202343c6310d0d) (w 0xb7a3aec60f136e 0x1a441594763877a 0x24ae2328ac48eef 0x119e2ef84670bc5)))) (q (q (q (w 0x10024b8c15f0fcd 0x1c9459f49b78792 0x28ee418883315d2 0x58453ec0ad0c65) (w 0x2ae600981709563 0x2dc2562c35f1459 0x11c1fc4ad3884e 0x2b860ea82c095b7)) (q (w 0x1782575c6330dc1 0x6f42b54aef884e 0x5ae04f816a95e7 0x20c441985a51659) (w 0x1d6e2d2875a95f7 0xeda57ec4270901 0x28ea57fc5910062 0x109c26c4b038a66))) (q (q (w 0x125a589c0f5160b 0x18ec0ae4b2386fa 0x10e43b74b29923e 0x2cb638484c89657) (w 0x120259bc9c30e21 0x12125a1c4cb13c6 0x2a43ae4b45813e 0x1cd639a829a8ebb)) (q (w 0x13242e9858b0c35 0x1cd44104b479386 0x2d7e11285ba8e6b 0x2dae2cd8b638b42) (w 0x12025b7c09f0929 0x85c49e4b718152 0x18744bc857b0afa 0x1cbc3af85c30b8e))))) (q (q (q (q (w 0x243e48785c296eb 0x183a3aec2cf0eb9 0x297c41746378c6e 0x1ae438d4b7d920e) (w 0x16d435c872a8e37 0x1a7a395c21b0b6b 0x1340b8469f8b46 0x24645048ae896ff)) (q (w 0x136a504c5e70a6a 0x135416f4b81823e 0x16c42d7893c9707 0x25564aa85c2970b) (w 0x136a5c3c5a50b85 0x2daa5c4c3a301ea 0x109c2484b6b8786 0x2e3612b83069717))) (q (q (w 0x6ea5c7c00f092d 0x292421e4b91905a 0x29261d78ad4887b 0x24b256ac1bd0ad1) (w 0x2e42484b938826 0x2e540aa87e6972b 0x109c26683f90a5a 0x29244f086d91336)) (q (w 0x2e5e1d78b25123e 0x109c2cd83a30991 0x2cc25ccc0990a7a 0x168c15d88350bce) (w 0x17240ef860c9737 0x15c429b4b9d8afa 0x9fc14285d50c1a 0x1ae43858b9d035a)))) (q (q (q (w 0x186c30f85b10b5e 0x270c31c84af0952 0x2cfc5c98a13120e 0x104c2f38771164a) (w 0x21416482b2973f 0x7043b781ad00fe 0x17242ad85b103b2 0x1c2c2b8853b0b86)) (q (w 0x19a435c882f0cda 0x12a41d28b990996 0x2a444f08639095e 0x2cfc5c98ad70d22) (w 0x104c3128771164a 0x20d404c84271736 0x20142738833173e 0x2e66418882b1046))) (q (q (w 0x2e7c5cdc5a50c35 0x2c944e184e70bce 0x208c40288371072 0x65c3d24ba19056) (w 0x123a5d1c4b30f8e 0x123a5d2c35d084e 0x14cc2ea4ba7889a 0x2eae21384ca9753)) (q (w 0x20ca5d6c5370ba9 0xdc42b34ba19742 0x15bc2b8882f0a7a 0x2e5c31c88310b86) (w 0x11da5d7c413167e 0xb243064bb18a7a 0x7640e081ad0be6 0x20bc2b8855b0b92)))))) (q (q (q (q (q (w 0x241c54888051056 0x20cc59f86390ee2 0x1ae4299853d0cda 0x16c42d784770cd2) (w 0x2e641a78baf0b46 0x208c4158b971062 0x20cc20984c107da 0x12a425784991072)) (q (w 0x1e945d088351402 0x25a25cbc8370966 0x2e5c5c94b9986fa 0x14f42cd4b979066) (w 0x2e5c27388389743 0x184414385f8972f 0xf3c1fb45f98c16 0xac3194baf87a2))) (q (q (w 0x10fa5d9c3fb07ee 0x2ed623f84830106 0x1b7404c837f0699 0x20ac23f8bb5084e) (w 0x2625dbc8351046 0x2ee6416835b088a 0x18725ddc04d02dd 0x16c45dec5c7042e)) (q (w 0x14dc2ea827d035a 0x182c2bd86b90e16 0x284c2f38acf173a 0x2c944e18771120e) (w 0x182a5dfcb3f0c72 0x242a5e0c5c30c26 0x2efc41a8bb706ba 0x2014411882b0b12)))) (q (q (q (w 0x2f0e41787711366 0x2dd414282170631 0x2dd62f38acf0c3a 0x6b45e2c97903f9) (w 0x28ec2c883b30422 0x16942e38b750a72 0x208c4158bc31062 0x270c3908927100a)) (q (w 0x20cc59f8639164a 0x19d435185710e16 0x15f42bd86b50d72 0x13cc2778bc10ade) (w 0x241c411882b09ee 0x104c59f86390ee2 0x1bdc27e43b39066 0xecc41c44fd8d6a))) (q (q (w 0x2e5c41b88271402 0x174c044843a8767 0x1c2c29b46f78baa 0x2f0e05e84969783) (w 0xfec1fb802b0775 0x2f261ef8072978f 0x243d28195121a 0x27c31984970142)) (q (w 0x57c0ae80410092 0x102c20885230d76 0x2014411882b105a 0x13dc3e384ef09e6) (w 0xd745e187a48143 0x28429783f702fa 0x1f9c5a986bd0f02 0x13641d180f50236))))) (q (q (q (q (w 0x1f1c270844709ae 0x104c41940a189ee 0x1a8c5ba85c69787 0x15ec5df86b50b4a) (w 0x182c5e188331232 0x13bc05088350bce 0x208c41584f709e6 0x2e5c4148837100a)) (q (w 0x189432f89270766 0x2c944e18771120e 0x18e448f899b0db2 0x2c82050c839167e) (w 0x2c8a590c0c3017a 0x2e644174b75818e 0x2efe24c84b30f4a 0x14d45e3835d12d1))) (q (q (w 0x1ad4364851f177e 0x12bc25488231056 0x13cc24c84b30f4a 0x247c50986d90dee) (w 0x179c4e686db0ee2 0x11e4411882b09e6 0x1c0a37bc4a9095e 0x15c42e185c907aa)) (q (w 0xf541e7858e8e07 0xecc37b883892d3 0x1bde41b80a1172e 0x20d25dfc44716a5) (w 0x28424c8bbf0dee 0x2865cb88290766 0x20ca1d9c6350e39 0x14aa37bc0a11726)))) (q (q (q (w 0x263e30f871d931e 0x20b45b083510131 0x16245cf883896c3 0x20dc40288231056) (w 0x2e7e41a88330142 0x20e45e1c5e71735 0x20d45cf88311797 0x28459289c3106e)) (q (w 0x2c842484b9f9066 0x266c2968b9f088e 0x2844198413123e 0x2e5c4148a010932) (w 0xd3c2dd40a18dee 0x2e842d082bb044a 0xe5c2b442bb8a7a 0x2ccc29546f78ada))) (q (q (w 0x2e5e2c28b5a9667 0x26a214ec29d0c05 0x47c3e387e709ee 0xf6c23b49a9823a) (w 0x125a5cfc53d1742 0xdf424a4bcd813e 0xc241478274979f 0x26740ae4bd18616)) (q (w 0x2f5613785de97a7 0x26ba5ebcb2f0c3d 0x2f6626c85e101ea 0x11fa5edc2c5127d) (w 0x8141844bdd86ca 0x16bc2e14bdf863e 0x2e2a207c40f17c3 0x109c2eb4be3813e))))))))) (q (q (q (q (q (q (q (q (w 0xe8c26d4be584ae 0x2fa629b85d297cf 0x14b25f5c3c709b5 0x46c3e34bed89ee) (w 0x5b42138b4497df 0x13fc1ad4b4589b2 0xf9c5af45018a02 0x2f3a5afc59b0b42)) (q (w 0x30c24a4bf18186 0x2fd6498852c97e7 0x209c3f38b2102d9 0x1b144e64bf782ea) (w 0x1c6c2c04bf9978e 0xe3427784f30e37 0x171c296852f03c2 0x247c31c899b0b86))) (q (q (w 0x62c5dd4bfb967e 0x2cf42964bfd8236 0x9da59ec4f70626 0x75416182c1051a) (w 0x10437842778182 0x2ffe0b986f1892a 0x822600c42709ad 0x16e62cd85a10b72)) (q (w 0x149a601c0c7179d 0x23da602c4ef0936 0x135a47bc46b07c2 0x9d41824c078896) (w 0x5f4053876c9813 0x18bc33981fc9817 0x1dc450985d2981b 0x30462b78566981f)))) (q (q (q (w 0x2f72595c42d1655 0x3d40b64bdd8866 0x27ee4fd8bdc9827 0x305613882050609) (w 0x305e20985a512fd 0x14e260cc0a502b9 0x2ec5704c1b8d62 0x307e4cd8726983b)) (q (w 0x2e1a610c3e106b5 0x1ac429d4b878826 0x309601c80709847 0x2d6a613c4490bb9) (w 0x1aac3174c2984e2 0xe8c3674c2b8a76 0x26d44d0847f0992 0x2d7c1aa8c068d9f))) (q (q (w 0x3d45a64c2d96d6 0x1204265809f02a6 0x54e0ba86eb0dea 0x60c3f38bef17ed) (w 0xddc2b34b4d82fa 0x154590817097df 0x5f40c387e70f02 0x1540b74c2f82ea)) (q (w 0x1f1c3c0811b1863 0x5f40c181870fce 0xc45404c3382ea 0x30d623189469503) (w 0x54e48f815315a1 0x25c6020805b12e1 0x82261bc43302a5 0x198433e4c39844a))))) (q (q (q (q (w 0xde44a684949877 0x273436283b8929b 0x176414185fa987b 0x128c5b845fb8ba6) (w 0x30fe028840496e3 0x310620f81850a59 0x310e20f8c3f0f01 0x25c2616c3c31859)) (q (w 0x2afc2e34c4581ea 0x136a624c52d188f 0x2c24b4c4b8a02 0x1bec4d084c9084e) (w 0x24343d28c2f0a56 0x26ac20383a3077e 0x284412882d06ee 0x2c8424a4c2f8932))) (q (q (w 0x30d62358c34989b 0x2844128c2f1299 0x125405e87a4985f 0x24b4627c4990966) (w 0xddc617840b18a3 0x20a441b80a1104a 0x2e140ed855c98a7 0x12a4627828506ba)) (q (w 0x187c306861b095e 0x208c41585e716e6 0x20cc4178571100a 0x2a44493875f0e9a) (w 0x314c41a88390ee2 0x314441b4c4f906e 0xf0c4d5840b06ee 0x31460508825189e)))) (q (q (q (w 0x31161e18c4509b5 0x280c629c3c305bd 0x15042cd85a1044a 0x209462783c318a2) (w 0x310c4964c4f8142 0x136a621c0a1104a 0x2e0e1e189471706 0x20a41e18c431065)) (q (w 0x2844128835186e 0x25c44b04c37904e 0x136c21380f508fe 0x24b24b0c3c3128e) (w 0x313c5008c370816 0xddc0068406925b 0x310e2f3861e986f 0x2522627c3ff09ad))) (q (q (w 0xe6c4a44c51873a 0x249c3af8bca98ab 0x14aa5e5c8311066 0x2f2c41b49139226) (w 0x125a496c835125a 0xe8c2648b21084e 0x24346264b218802 0x1e944168401077a)) (q (w 0x1afa5a6c479169a 0x6fc2ad4bcb8cd2 0x2c40b045798af2 0x1b3e21986ce989b) (w 0x2b5c02883a30809 0x2c841b68099084e 0x2661b6809898af 0x2b4e5748ad30991)))))) (q (q (q (q (q (w 0x17da62ccab31041 0x2a5a62dc6b90e8e 0x31546174c5d87b6 0xddc416853d1216) (w 0x2c82617c0a1104a 0x1bec37a85270816 0x20e44978927123e 0x2c86050882506ee)) (q (w 0x1bec5a6840b0a4d 0x2c84414892715a2 0x2c86050882506ee 0x209c5b0842702a5) (w 0x2b4c1da8632969b 0x106420d85e50d76 0x1bd439085270c36 0x10a421a86fb0ebe))) (q (q (w 0x54c493891f164a 0x20ac5a688310b4a 0x20e441988051046 0xf0c15d4ad3904e) (w 0x14e457f8a3a8577 0x17c44e686ab0d8a 0x149c30d84190836 0x2c9437d875f0e42)) (q (w 0xaec41885a5124e 0x155c5908ad31052 0x28441288231056 0x20dc41c88330b9a) (w 0x77c12346c5925a 0x2bec2d285c5042e 0x1aec62b86811062 0x107c20c841b0f02)))) (q (q (q (w 0x1bd429386110816 0x17c437d872f0e9a 0x24bc5b98927123e 0x28441288231056) (w 0x2b4e419882f0ae2 0x2dca25ec4470979 0x12f429f85dd0bca 0x20945698829088e)) (q (w 0x24b441b88390142 0x85c2e24ad38d8a 0x76c5c281ad0c42 0x106420d855b0d72) (w 0x177429386110a66 0x1cbc3a6875f1522 0x10a42f285f30df6 0x2dcc4938771084e))) (q (q (w 0x2014411882b02a6 0x54e419882f0ae2 0x1064200835d176d 0x1bec37585270816) (w 0x2dcc493891f0be2 0x209441483c31066 0x18d2200c5cd0142 0x1714308821703be)) (q (w 0x1d3420c841b0d76 0x25fc2f985f10e5e 0x16945b9892715f6 0x209c0a984011062) (w 0x1b14417857115a6 0x2014411882b1072 0x54e41b8833125a 0x1006144845d18b5))))) (q (q (q (q (w 0x186a362c40b1299 0x123a200c6210802 0x255c62b40998132 0x5fc5fb4ad3905a) (w 0x1b142968ad30f02 0x109c22184cb01ea 0x20a448f86f50132 0x2844128827097a)) (q (w 0x20e40a98499125a 0x108c1b784068133 0x2ee2362c051097b 0x14436284050842) (w 0x18142e14ad38786 0x55c493861b0e5e 0x20cc61788310b4a 0x25342058705084e))) (q (q (w 0x2e43f388ed1052 0x2844128377092a 0x280425987a50932 0x24c404c41579072) (w 0x2660a988370942 0x1afc0ec83670ab9 0x17cc35c8669035a 0x171430d8419042e)) (q (w 0x1cbc3af8a910b86 0x1694493877115f6 0x20ac41c80991062 0x128425788051046) (w 0x20bc2b880a10952 0x20cc496815302ae 0xefc4824099906e 0x20b4362805106b6)))) (q (q (q (w 0x55e1b689b682a7 0x1f1a1b6c28f04e5 0x17942f043bf831a 0x24161ed8aa28d8b) (w 0x1d1a342c68504c9 0x2afc297492d8d72 0x30dc20589318b86 0xddc5f7856d0ade)) (q (w 0x16445858a80936f 0x2cfc51d87210c72 0x208c4158535164a 0x20c441985a50142) (w 0x26cc1b484829503 0xac0af4aa38ee2 0x2bee0fd81090b26 0x27343578a7d1545))) (q (q (w 0x13bc28f841b0d76 0x12842974a7d89e6 0x102432f8c449547 0x102c29783790e0e) (w 0x20a42708b830786 0x284412809909ce 0x16944db882e95ff 0x2bfc41885431502)) (q (w 0x13cc27780a1104a 0x20cc41a809909ce 0x15042dc8b6a936f 0xde4204800b179e) (w 0x16e61e184db023a 0xddc24a80110ad9 0x16e42a18a81105e 0x13bc27089b70932))))))) (q (q (q (q (q (q (w 0x20a427b87c709e6 0x209404c883909ce 0x10224dbc8350142 0x28140288aff86f6) (w 0xf0c6168c070a82 0x26a45824b219706 0x1abc1b4882108fe 0x106c53e89cd15f6)) (q (w 0x2014411882b0a5e 0x20a427984ef09c2 0x1694050809909ce 0x1bac31d89270df6) (w 0x28045928721123e 0x209c59088311502 0x2844128833136e 0x20a427984ef09c2))) (q (q (w 0x20e441a809909ce 0x197c4da896086d3 0x102c29787070df6 0x209404c84e11706) (w 0x12845fd46af8142 0x249c37d841f157a 0x20ac4198a810b4a 0x12024b0c8311046)) (q (w 0x1bac02a818b02d6 0x20944b0891f0f02 0x209c414811b0142 0xf0c26c8427136e) (w 0x20a4270811b09b6 0xda43f380a1104a 0x13cc27b87c7106a 0x20e404c84e709de)))) (q (q (q (w 0x24420b5c9b71402 0x2a84005809f144e 0x3d408d87e706f2 0x2efc223849909b2) (w 0x209427b87c709c2 0x139c414816b0142 0x28ea0c5c0991072 0x155c29c82df0746)) (q (w 0x106c35880a1104a 0x249c37d852f0816 0x1abc411882b1066 0x209c2e684f309de) (w 0x139c414816b0316 0x31621b4c0991072 0x2c4558881f0212 0x16c4b8800d0fce))) (q (q (w 0xd8c20386bb0082 0x120423f809f06ba 0x1ac640288231056 0x412b802905f5) (w 0x2ed41ad86dd08ce 0x57c1ae836f0106 0x20843f3840702ba 0x3d408e811b12e2)) (q (w 0xef4358842709b2 0x1bac297840b05be 0x249c48f86fb0c76 0xda441786af0a7e) (w 0x13bc4028823105a 0x62c41385cd09e6 0x1f1c050882502d6 0x20e4273882909ee))))) (q (q (q (q (w 0x62c500809909c2 0x62e231844c82d7 0x14ba1b4cc510acd 0x1bac3a246af8eea) (w 0x1d1620589108d63 0x2af43bacabf0b91 0x12f41ad4961883e 0x20b42228051160e)) (q (w 0x5fc58787e6897b 0x2c8461a85b892e3 0x170c2b78b648b73 0x20cc2d289270e5e) (w 0x2e0c418816b0a46 0x264273882909c2 0x20ba4d4c0a1104a 0x150c4d489b79502))) (q (q (w 0x13cc27784e11706 0x209404c84e71052 0x165a4d4c8350142 0x16e426d811b02a6) (w 0x300423f41538786 0x2fbc1ae83ff104e 0x1cbc2e1856f0ace 0x169448f89270dd6)) (q (w 0x20cc0a988310a86 0x1f1c291852109c2 0x139c414816b09ee 0x26a405088250132) (w 0x20940a989b71072 0x13bc0b584e10142 0x1f1c273882909e6 0x20d404c883909ee)))) (q (q (q (w 0x14402d859682a7 0x241c5818ae68b2f 0x1dc441b83a307fe 0x5fc3c084bd09ae) (w 0x5d415d8b0f0fce 0x5ac2cb8a0d0a42 0x138427b87c702a6 0x26441c84e71052)) (q (w 0x20da15dc0a1104a 0x1dc4162890714be 0x4c1ad809701d2 0x101c1de836f0012) (w 0x14840ba882d080a 0x1f1c2cb8c330f4a 0x20e4273882909ee 0x284412816b0132))) (q (q (w 0xdbe15d8833105e 0x1aec1088681048d 0x171c58585930aea 0x2c9439787210b86) (w 0x111426b83a3124e 0x108c418835b0b4a 0x20b43c08ad30842 0x13bc29188231056)) (q (w 0x20940a9816b09e6 0x20e427388290142 0x25c20a9c09909c2 0x54c1b744bd82ea) (w 0x5ac2cb84bd1066 0x139c41484f70f8e 0x28441280991072 0x120204cc2bb105e)))))) (q (q (q (q (q (w 0x10cc23f40a18866 0x5ae2b885c882a7 0xaee2f384330eb9 0x1f1a1b7c6910569) (w 0x13dc5a044bd8332 0x16e648485c88b2f 0x1a0620f8c471579 0x175421882a504c9)) (q (w 0x1c3434185370ba6 0x9965c286350c5e 0x5c2218c5e70c6d 0xeb40fe468380aa) (w 0x2f9418343ad8b22 0x5b23aec11d09b2 0x17c45c249718182 0xf7c01e49a98be6))) (q (q (w 0x15f42bd8264936f 0x246418b83150626 0x2f0c30d860f0c16 0x1bec50c85e70c3e) (w 0x1bfc48386fd1386 0x1aac13e8bac84cb 0x15ec2d289cd170a 0x246430e84ef09e6)) (q (w 0x179c30f860f0c16 0x1bf44e186fb1432 0x184251dc6ff120e 0x172253ec57d05a6) (w 0x132a540c41b0af6 0x14f44a44ad38206 0x8f40e9853e9293 0x15ac4244ae7840e)))) (q (q (q (w 0x18e42e4856f0ae2 0x21444df852f0e02 0x212a57dc8410a1a 0x2c0e2d185a50b3e) (w 0x213a582c059103d 0x81c4254b078bc2 0x2d0614281ac9643 0x21425a6c2070615)) (q (w 0x12cc4974b658966 0x1f2408d884296e7 0x2ede008823c975b 0x2f961208bb9903e) (w 0x20fa5fbc24f0479 0x2fdc40f4bfb8812 0x30063c18011160a 0x2fee1d183af17f5))) (q (q (w 0x1022617c3130c41 0x30ce550837909aa 0xde424a846312a1 0x2c845814c359542) (w 0x30045a44b038b4a 0x2eb2590cb050f06 0x2e125a4c4f709ce 0x1e9a5d6c57b0afa)) (q (w 0x6b40c88631011a 0x17245f2824502e2 0xcc230828b175a 0x4bc096861f043a) (w 0x20ec3e48313167a 0x201c41e811f0236 0x214407a8b05108a 0x1c0431c87070ca6))))) (q (q (q (q (w 0x2d2429686fd1386 0x2c84426841f10a6 0xa042e782668067 0xbe4096861f0112) (w 0x545fd421d8626 0x87441d82071096 0x207c11e823b03ee 0x21141208243048a)) (q (w 0x1c1c31e8653160a 0x132c26686fd1386 0x268407a80331086 0x213420f852d0df6) (w 0x8764298b491642 0xc54427842d1759 0x26a4424861f1742 0x17242d1857b0ae2))) (q (q (w 0x2114403883d0b8e 0x17242be8a8f1096 0x1c0431c8851043a 0x13341d186fd1386) (w 0x3d401988430996 0x107c29686fb1342 0x214c5a48b21109a 0x440098afa8067)) (q (w 0x6340b88be50186 0x107c58280330f92 0x30d2019cb21109a 0x291c28688410186) (w 0xce58288470066 0x5c40c380b50f4d 0x2c14590803302ea 0x17942f38b068067)))) (q (q (q (w 0x5cc19f8bb8843b 0xce582803302de 0xeac01a85b307ad 0xd34332843f09d6) (w 0x191c32486db0c4e 0x116403e85e70126 0x120430783870516 0x241c56c80d301a2)) (q (w 0x1bf437f864d136a 0x14bc3b687070df6 0x18ca01ac4a30a1a 0x8fa03ec1050212) (w 0x24e0e9856d0b32 0x99e083810b0c61 0xc2a140c11f09bd 0xc22145c309051e))) (q (q (w 0x13a44ff428f823a 0xd362998c1085f3 0xeae23684630bb9 0xc2222cc04f0479) (w 0x179c3054461840e 0x16ce231844889d7 0x8fa323c02b0ea1 0x290411f4649802a)) (q (w 0x7242b44a41847a 0x2bee01987e895b3 0x2892582c05f080d 0x11449a4b07936a) (w 0x14ac4d184c89643 0x2d261378304967b 0x16842ce83dd0789 0x17e649685f89773)))))))) (q (q (q (q (q (q (q (w 0x61c29783910dfd 0x211c0dd401b8036 0x24b6127881e8723 0x2f9619483270721) (w 0x2d8e5d0853d16c5 0x12525fdc6050c35 0x30460b88c01801e 0xe4261bc1c90471)) (q (w 0x28ea622c31f063a 0x95c182830d173a 0x14f442785e70baa 0x2114403883d0a66) (w 0x1bfc48386fb1432 0x1fa239cc99b0e72 0xf0c08f883f15b6 0x188c07a870f1086))) (q (q (w 0x2b6e4d089dd0746 0x13dc421811d0f91 0x2b6c37d852d09ce 0x3411c4adb8c46) (w 0x90440f8c518476 0x524115803c98ab 0xb8c1c84c57828e 0x8fc5394c5985c2)) (q (w 0x27c005868b03ee 0x135407a8a951542 0x24345368801059e 0x27b44b78a61077a) (w 0x2662345c51113ee 0x200c51a84f7144e 0x2a8400581831002 0x1fac08e87c306f2)))) (q (q (q (w 0x243453684d50d16 0x27b44b78a61077a 0x1dda345c51113ee 0x28cc5508759013e) (w 0x178c2ee82570bca 0x155c29f868b0ffe 0xb3c26a8a630c46 0xef44868a6d1002)) (q (w 0x27dc4f6896f14c2 0x18fc2f0468b8a22 0x150c2b7846d0c22 0x2c2b6856b12a2) (w 0x2be41bb809f152a 0x29b4167868b0ff2 0xef426a890d1002 0x27b44fb862314c6))) (q (q (w 0x1264288896f14c2 0x1a2e51084088c7f 0x1a2a3bbc1850f85 0x1a2e53089ed06f2) (w 0x288624b8a99189d 0x135c513c46b16a5 0x27b44b7835b0882 0x31c53744d793ee)) (q (w 0x123c47b84d90c7e 0x298451084d707fe 0x27b44fb835b0882 0x2984210842312de) (w 0x108e028840687ff 0x31c4f644d786f2 0x125c31f8a6f1443 0x27b231fc9ed091e))))) (q (q (q (q (w 0x27b2539ca6106f2 0xffe53083ff09ae 0x27b2505c41f1415 0x1ff254cca61154a) (w 0x288453782cf1416 0x29d440183ff0efa 0x29b440084970932 0x27dc4f6848f121a)) (q (w 0x123c1de8a98891f 0x2a12247c96f14c2 0x123a4ebc41f13ae 0x123e53089ed06f2) (w 0x170a505c2610ba9 0x28d42b885d31446 0x13dc4eb4a999002 0x107c2d28a98989f))) (q (q (w 0x111c3ff89f30ffa 0x27b453a848f084e 0x200c1ff877d12de 0x29cc5018ac887ff) (w 0x15042cd85a1044a 0x25bc53089ed088e 0xffc5318aa514c6 0xffe2ab8a6113da)) (q (w 0xda2247c5a30b8d 0xddc4fb8a630a86 0x111c53083ff0ff2 0x12524f9c96f13da) (w 0xb3c1b74a038022 0x28843058a6f0eb2 0x200451a8a6d013e 0x12644f9890d15f2)))) (q (q (q (w 0x15b42b781bd1406 0x188c3ff85430ace 0xffc3fc837713ee 0x25bc1de8a6313da) (w 0x2c4a8436f94c2 0x2be431f84d908d6 0x27dc1b7844711da 0xffc3fc837712de)) (q (w 0x144434589ed14c2 0xd6c23584d886df 0x125c2488395153e 0x18fe19f823c87ff) (w 0x1a6c34687150561 0xcfc11d81f7149e 0xcfc11d468b84c2 0x1c5606181728d37))) (q (q (w 0xdba3acc18b0929 0x1194610496f8186 0xe4c4f6c4df09b6 0x2aac4b58a4093e7) (w 0xdbc06180130022 0x1774149827292d7 0x285420349f78bc6 0x101a510caab142b)) (q (w 0x2a8455589899312 0x16b430e4a4f86f2 0x298e061817094c3 0xdbc02c8a5906de) (w 0x29b622385e294b3 0x111c2ee82930bc5 0x29bc13985e294df 0x1a2c5224a6f888e)))))) (q (q (q (q (q (w 0x18fc0de8a95088e 0x215c07a8a590c46 0x22040618173023e 0xdbc52680590a1a) (w 0x107c446468b8a1e 0x15962b2853e948b 0x18fa526c4b314b9 0x29641b78167039e)) (q (w 0x25d252cc68b148e 0x1a2c5238a5900b2 0x1434287888106de 0x25d60e882c08d17) (w 0x5bc0b980110c7d 0x291e345836f00be 0x9cc2f1869d1141 0x21040fb820d036a))) (q (q (w 0x135429f869b113a 0x2aac44d83a30786 0x18fc0e7801503a6 0x5c407a850d13a6) (w 0x17c523811f12d6 0x2aaa34dc36f0d16 0x1a6c1bc8aa109aa 0x17c523811f12d6)) (q (w 0x293a34dc36f0d16 0x180a34ec05f0186 0x1a7444a496b88da 0x142c345869b1152) (w 0x20a4345c36f0a1a 0x274e29985948d37 0x291e2d08c390b35 0x293e287868b1049)))) (q (q (q (w 0x15b252cc05b06dd 0x29645274a5d86ee 0x14343458826949f 0x10244f9840494b3) (w 0x29ce1b8835a93e7 0xdbc52c8a4f14c5 0x2a3c55f853094eb 0x1a6e285869a8a63)) (q (w 0x1a6a54cc2610bad 0x29d41b781651866 0x1a6e1678a4c82cb 0x29361a18bcb06cd) (w 0xac253ac73f0bad 0x25bc0b94aa584c2 0x22e20b2c16506de 0xdbe2a7855117de))) (q (q (w 0xddc549898915f1 0x118c243895092df 0x2a4e1bb856a9313 0xe5e1ce83970929) (w 0x2aea388c7210e21 0x17620b2c68b02ca 0x16ea345c5951422 0x3c2b64a11845a)) (q (w 0xe5c2c14abb801a 0x5965278164872f 0x55a2c1c41f11c1 0x29620abc34f12f6) (w 0x4c2b6416582ca 0x296606082c0949f 0x2832515ca2b0c39 0xc041614bcb80b6))))) (q (q (q (q (w 0x2340964c21847e 0x14d42ea412d81fe 0x16741ee85a09867 0x30e61b283fa87bb) (w 0x172262dc4130f11 0x104c4984c5f882e 0x318605884809263 0x1f3a631c03b00f5)) (q (w 0x319642b87ef01f6 0x1daa633c4f70a55 0x104c1fc476b8162 0x1674508830898d3) (w 0x2d642664a1187ba 0x19da5acc62309d2 0x1e620fec1fd0c62 0x23140dd4c6b849e))) (q (q (w 0x271612589c498db 0x5c2637c85f0375 0x1fa2638c0b500b2 0x1c241fc499f933e) (w 0x2e42384c623099a 0xcbc41d4c73863e 0x2d844874c758662 0x167c21382750b46)) (q (w 0x18e410284cb060a 0x1bec38088311342 0x1c2429683a3075e 0x104c3c084ed030a) (w 0x10402688290f8e 0x3d408f8119104a 0x20cc0b68a5302e2 0x2d45c888371072)))) (q (q (q (w 0x26ea2cfc62318e2 0x167e019859f18e2 0x3142384cc75133d 0x1fdc0dd890f8402) (w 0xcc44878c5896c3 0x167c371870916c2 0xb8c19d8335067a 0x11322cfc2dd05c2)) (q (w 0x6ea63bc4d308ca 0x254c1fc4c798fee 0x254e20b83af151e 0x27c451a8a370c19) (w 0x200412b82710ffe 0x28ae515860c946f 0x179451a85df0ffd 0x28dc182830d1456))) (q (q (w 0x15c43fd88030b4a 0x188c4a94a2b9002 0x177c233858492a7 0xebc20a8b588b0b) (w 0x244e489860e946f 0x15a263dc53d0ad9 0xa541824c7d8a7a 0x7ac0f38238852b)) (q (w 0x63e0c78b7e83d7 0x112263fc8fd0ab5 0x840754c8188ca 0x320e02c81728043) (w 0x32161008a770611 0x291214ac28d0529 0x13a43f14a45882a 0x2c742964c8789ce))))))) (q (q (q (q (q (q (w 0x132c4d086fb031e 0x316c2974b1d8c46 0x1e9262dc623157a 0x1f2a644c7c70306) (w 0xbe2645c7a90306 0x12cc3cf4c8d8966 0x12cc3d84c8f8fc2 0x32343d24c919166)) (q (w 0x323641b88290f8e 0x2bda649c4b310d1 0x176c2b64c95883e 0x7545ba837d0586) (w 0x325264bc0c504ee 0x20bc4198c99830e 0x326e41b87a50f02 0x1342cf82c50c46))) (q (q (w 0x325c19e817100b2 0xcb41c84c97818a 0x13a43e54c9d98de 0x325c1968032993f) (w 0x2e841d688629943 0xc6401b86a90746 0xf2c27985bb0c42 0x19d435586b90a72)) (q (w 0x198c31781ad0d4a 0x2eb434082430cca 0x179c2f8857b10ce 0x28cc3088a7d0be6) (w 0x1bfc50389c3120e 0x218437d87010dfa 0x21ac64a841f12ce 0xb1431184b310ca)))) (q (q (q (w 0x202442e8855141e 0x20ec434859f0f52 0x14e21d6cc971942 0xfda332c6350e1a) (w 0x61c1d646a5875e 0xeb6650859f0f52 0x64c651c05314c5 0x20ec4dd83ad0f0a)) (q (w 0x1a2a1d6cc971942 0x1762345ca071432 0xe8c21385950e82 0x14b427084db09b2) (w 0x188c29a868b0df6 0x1d060618c828d17 0x179c4cc4c97823e 0x329651b87d69943))) (q (q (w 0xcf4653c05914c5 0x32ae08f83089953 0x2cb63118b2d07f9 0x321c3e984f71169) (w 0x237451b879a995b 0x223a657c8910fc2 0x179c3cc4cb19506 0x188c4894cb38f3a)) (q (w 0x32366448c8c996b 0x32a42cf8497084e 0x47c07a8171001e 0xcf4061816d0232) (w 0x13b421843ad875a 0x1f1c41c8837106a 0x129c31182ba8863 0x2d0e3118b428577))))) (q (q (q (q (w 0x109c21985e11069 0x3d46468829104e 0xa64514811f0232 0x32de1d6859f051a) (w 0x14ac2b58b7d0dfd 0x20dc5008c8903e2 0x20e4276883305ca 0x1f1c2cf82c50c46)) (q (w 0x2d7408c80130022 0x2d725beccb7075a 0x2df65be8829023e 0x28265bc365107d) (w 0xcf45be46e78dce 0x32e629a884896fb 0xe8c3b78a871049 0x120c266838706ba))) (q (q (w 0x19344da89a101a6 0x10d421487070df6 0x128c6448b430a56 0x201441582c50c46) (w 0x209c2cf87a50152 0x20a408c80f5075a 0xe1e371881f1512 0x1f1c1c384ed1071)) (q (w 0x1b8c54481191052 0x2df40b64387903e 0x2cca1c3c3870dc6 0xc7463944298c46) (w 0x2d740b686e2950f 0x28e40744a898dc6 0x2d400f8a3981e2 0x18dc362843096bb)))) (q (q (q (w 0x1e9421382cf0966 0x20e441b8b5d191a 0xc745438033190e 0x3d41c3830d05fa) (w 0x2a2408f88290232 0x2f2c41244318dc6 0x20bc31bc40b0826 0x29f44d485710b8e)) (q (w 0x18e44838a810c22 0x32d429587010dfe 0x188c0c182cf0966 0x2014411882b0dc6) (w 0x20d414f85e08d8b 0x109c132809d13ea 0x2c74296849908de 0x61420f80f101d2))) (q (q (w 0x294c3c08003104a 0x1e9405a818f02e2 0x1f1c41c88370d8a 0x321c4158823100a) (w 0xd0412080331066 0x46408f88290862 0x1b8c1c38a8901ea 0x1694340429f8c46)) (q (w 0x128412087b9030a 0x1eec3df87c10ef2 0x2fdc3d7823d040e 0x1e7c0618011047e) (w 0x1643118c7102e2 0xe9449a4387853e 0xa4418244318762 0x1b16003823101d2)))))) (q (q (w 0x71c11e800b1471 0xc746228a39803e 0x1ce2544c29f0682 0x81c2ce88490952) (w 0x212c2b88bad0b46 0x18e454785c90b8e 0x9ec20f852d0e02 0x90412789c50f06)) (q (w 0x214c0bc84f71512 0x1fa42cf884d10a2 0x201c42287c90f4e 0xa7c3118847107a) (w 0x739870e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(13,257519941175107326044566396945),(16,7969898751338826875028),(25,12215115830),(26,11419330872859593896752090315554429635891317358609),(62,15089733922307694649371),(73,8671010157771131052174),(76,11677712446),(80,103367400751576146292432918),(102,4612095889978104741919),(150,703177750965524787600633831443),(160,14832607381),(169,103367400751576146292432966),(171,8634058129426230091926),(178,95),(181,13577348635934461657136),(197,133055538471123),(199,87421443293329),(214,14905419600110310195234),(224,161631833489447),(225,161635054714919),(245,101716571013289),(254,19949416044135957076787210),(255,1342130966025822218),(270,63475320946320323218677814),(306,3936251688831021646868733900778557884997058589),(307,14942272563556993196059),(308,11289920815357093109778),(315,1089998115900416159),(320,986403780672577695),(325,102816485294234),(327,986391685037899933),(330,102816753819818),(333,102266259619903),(334,16443408573),(335,842273197554663487),(339,3468402267056396288026),(343,874016801191291753827765051447),(349,309521584070549423609587621913),(367,13960339658),(380,3357703783264471457818),(381,3468267141473241481242),(409,1801474489457229854),(422,127006881423459),(435,1468220762757857351),(436,1040456873416532166),(437,1468229559387750471),(438,103916332564659),(439,125908511481958),(451,56523997402490106217488408),(456,819754099772031030),(459,128108541436054),(469,133605831155925),(470,118209916428351),(473,13318999609771288756258),(475,12175256455500821782538),(476,12175328513094859710474),(477,12175328519691929477130),(479,95668317446172),(491,126034501605920164077453324),(494,129207784546474),(511,8412701704141543784598),(512,517249969341432039186687935647780430217282),(519,13577366650333038239821),(529,114363102445713),(532,27808540869951695685419030),(536,247615514129579598823826194466),(541,12470404365078758055954),(542,2312442308819152052944432278290450),(543,12470512453668838203410),(552,3468267142023601340442),(556,96768768655505),(560,1058449279075868826),(563,133605831123122),(568,16443482301),(570,102816283861146),(571,8707921672962785788108),(583,1657454962584191024),(606,95668317331484),(619,118211460325521),(629,13872514559911175979096),(638,2515266406971510306941989988876316),(640,1026942225773822109),(642,14832844956),(643,826976288808761382545797021775),(664,309519165923766793322409361440),(667,194620672491619),(668,194621209362531),(669,194621209395299),(671,15705358563),(672,16242229475),(673,16242262243),(689,15637995687),(690,128658095792295),(700,13208413748962376736809),(704,13282196222757367775272),(705,133048558034961),(706,133605830893746),(707,15638003880),(715,37782916783063830483959837),(719,12416393279),(729,119861331804371),(730,2271899778577775247328590166507564),(731,2515288693821595292415957181939756),(732,34155991750269554186125360),(733,15906472108),(763,13724918087124272185396),(764,511805285337479959051515661745160391819330),(765,921139219441970303187357958226),(767,16443654356),(768,16443654324),(769,16443408564),(786,28991799358),(787,1751936541212688394),(788,1860046026913366058),(789,1769950939722170378),(790,1787965338231652362),(791,14315123789751604543522),(792,1823994135250616330),(793,1842008533760098314),(794,15089887040847405711394),(795,1040427182105436241),(796,3481969),(797,3514655),(798,3547451),(799,96218408820878),(802,3547409),(803,32039412254177977467813903),(804,109413152407694),(806,3547417),(809,3547421),(810,3383583),(813,2744607),(814,11548112178695171801122),(815,3547423),(816,14499591230488700059682),(817,14647165183078376472610),(818,282281160255261575416230772770),(819,1842006886103564318),(820,14499591248083033849922),(821,16309330098),(824,3350823),(825,3186987),(828,3350827),(832,34156139324219942154534929),(833,932333094467453073),(834,14757656497436332810258),(835,1382641371768307722),(836,113813011087511),(837,36390740160449585979688762501423775776),(838,3449143),(840,3547447),(842,3350841),(843,3121467),(844,3468267142023601274906),(845,299615645461909780388376682513),(846,1026938926433427615),(847,1058470171944542317),(850,100949253964441708053258310),(852,128452353245149422426865676),(853,3187043),(854,10551929453568162258970),(855,36574286156393677350109216),(856,3039575),(857,3219787),(858,14647165200672710262850),(859,3318099),(860,14942313105852063088706),(861,15052993570294320398402),(862,3246982775430384402449),(865,396364600662482975),(866,31240651167158050756901871033542451350),(867,7896044177063005339680),(870,111225787617547597250273360),(871,8377150211930636942867534420050007),(872,1612380482799722594),(874,12322934004626561294410),(875,3481935),(876,3514703),(877,3187027),(879,1906771834127569157532403368443935),(881,100067236364351),(883,284754622187009192525402734614),(884,134704604553426),(885,3514711),(886,2515308503280075497729613917339700),(887,708130115142863265445177409553),(888,827009236169668783868652159055),(890,3514715),(891,127008761258150),(892,1040451374918820039),(897,4103505916690493054526937070523963172245274690),(898,1040450275608510671),(900,102266796490815),(903,1558314196654440474),(904,2974055),(905,7895931630504640978999),(906,118208171557006),(909,2434149150677748508063339809095720),(910,1715923141249400864),(911,1661896989761962076),(912,3416427),(914,3481963),(916,1058448728514674830),(917,2271899778577775247328590166507581),(918,94905288935628472513347613),(922,968376186144219199),(923,16617155289764583561958767352223170594),(924,56523997402488450708848664),(926,3121523),(927,3416435),(928,118209245339802),(930,63169620981062118423085078),(933,20106703344301110340738612848971055138),(936,32039412254177977467813898),(937,1053945129088696474),(940,8929206034605851328662),(941,37783101309054662612598832),(942,916142128071780891859564265587),(944,13208413754460270772294),(945,120410483581133),(949,232759023588511171590498803726),(950,3247018814125625311254),(951,247615514018881117783834509330),(952,28186492990),(953,3246987288378746650656),(954,1589832797848731696),(955,711654505246343185),(1142,1094495120471548102),(1143,1504246261309063238),(1144,1504264403250921542),(1145,196819561537603),(1146,196819561537571),(1147,125359158403281),(1148,113813010628689),(1149,113813011112078),(1150,3383655),(1151,126454038577241),(1152,8486186887577791701081),(1153,10201464921),(1154,1026942225236975816),(1155,3449209),(1156,1661879945720954960),(1157,1094503917638443206),(1158,1026940026482163865),(1159,102816149790893),(1160,26599319789814406535397398),(1161,36574286111356581564579872),(1162,36573843389496612975214624),(1163,36574286111354382004453408),(1164,13872496542763753201752),(1165,8486484160886587252763),(1166,2892063),(1167,28723363902),(1168,23287545918),(1169,19261014078),(1170,3468267126628559273998),(1171,27716730942),(1172,36574286196931022201487422),(1173,133605831188693),(1174,100067437584438),(1175,562999987106463776),(1176,34156139369259239647862816),(1177,423386748853665824),(1178,247615514129579597174357114890),(1179,3394597274163891191830),(1180,126453501706321),(1181,86871082934302),(1182,2028448957264014187371642338213922),(1183,4464634535077439062072),(1184,3481959),(1185,1914086473058533414),(1186,3088695),(1187,1058466873409683663),(1188,8966176092744169619654),(1189,1094495670428688586),(1190,118761685909711),(1191,1026940026280878283),(1192,8412692695292820635790),(1193,2535581007247460636867287574519822),(1194,4169450606599028211774),(1195,1026937277300465809),(1196,1544801200426909752),(1197,101167352111254),(1198,1094478076094898346),(1199,119857237327965),(1200,34155991750267352478122001),(1201,544999332425220152),(1202,1058439931279917086),(1203,12987016786332369494033),(1204,1630361895557636173),(1205,16443449524),(1206,708130115585585138057680773134),(1207,8523422700980246069390),(1208,100616052662426),(1209,127558852591791),(1210,1040432681274695830),(1211,1094498968695120022),(1212,14020088512500382261301),(1213,118211527385238),(1214,69519064159294926082064414),(1215,34156139369259239916372048),(1216,309521583996834513706021339174),(1217,309521583996834513706558095408),(1218,102266998014131),(1219,101715497107598),(1220,8412692696942356586638),(1221,1044962122311065775),(1222,125356742115481),(1223,37783211930971210739318816),(1224,968361891486441614),(1225,972895729361543318),(1226,932341340871843994),(1227,7969714099905478328377),(1228,36574286102342783025283097),(1229,3514721),(1230,1292584776276508704),(1231,837769596852756510),(1232,3383643),(1233,2892123),(1234,3416379),(1235,3121499),(1236,20771641895413477735266988153133924386),(1237,1040449725382910154),(1238,117661569892447),(1239,11585361456711785209882),(1240,2810167),(1241,3449175),(1242,3383639),(1243,111611974123661),(1244,2547999),(1245,102266258841655),(1246,2810191),(1247,117659958714422),(1248,2892119),(1249,3416445),(1250,125356406612143),(1251,12081045628),(1252,932341891634380959),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,986391133402873998),(1257,1630427866859126826),(1258,1062978718233223343),(1259,309519165923766793321067053073),(1260,1094504467595583658),(1261,1585317652208418848),(1262,3383631),(1263,2892111),(1264,3416411),(1265,2842967),(1266,1044962120432017583),(1267,1040432130981970062),(1268,8929260079443331440723),(1269,13208413754460270542886),(1270,8412701700842472407194),(1271,8633787858466026315806),(1272,8929278060856559296542),(1273,8412701699742960402574),(1274,116560246309013),(1275,1094498968359354550),(1276,16309330130),(1277,284757342343890301735884415038),(1278,102816619602090),(1279,3394610785512663023642),(1280,14362722393),(1281,118761685827751),(1282,14295900304),(1283,3383659),(1284,309521584070648513799190675530),(1285,13651113095330338922551),(1286,127007553347726),(1287,101717040799896),(1288,1058470169796755610),(1289,3449203),(1290,8634058125027915120782),(1291,34156139382762341008801834),(1292,3383667),(1293,716158662750707862),(1294,968361341596418201),(1295,1053962723422486682),(1296,70730204160225930347012238),(1297,3039601),(1298,1855549573910167608),(1299,121510465020114),(1300,102816753819802),(1301,38884503164324103881536376620697714718),(1302,247613398103517356855681761290),(1303,247607957051759260403119570954),(1304,6862832853051513225232),(1305,1693419988129865753),(1306,86869271273502),(1307,264946674384336919658903060497),(1308,455616342612944736275762741401),(1309,480499473734255572127530975720889014091810),(1310,114363102060686),(1311,13651153631026661179442),(1312,1053944579131490446),(1313,121510196510876),(1314,13825089553),(1315,1058470170803519662),(1316,32342234076958386819817534),(1317,990912328639144095),(1318,30226318708691662164000839),(1319,127008760971415),(1320,87421510336535),(1321,113810192195734),(1322,1711436585663037469),(1323,1058466322848465038),(1324,101167352037535),(1325,1589837195895308344),(1326,1040455773166624934),(1327,13872496541113814548536),(1328,14020088509751536091181),(1329,118208238706830),(1330,96218408665131),(1331,96216797241383),(1332,1058448728581857422),(1333,1657386792259026961),(1334,1094498968963571890),(1335,8966135553749580988598),(1336,13651108582383788974135),(1337,8523422700980582056135),(1338,1878064824006098994),(1339,103915594293390),(1340,96218677321870),(1341,94904919870141509616984090),(1342,13872496541112807530521),(1343,6235720152578331345032),(1344,1657391190909722672),(1345,927808051544481870),(1346,14020088508102268911676),(1347,103916399607976),(1349,113810661957786),(1350,1094495120404332698),(1351,13577366650333239574576),(1352,3449191),(1353,1044962121573064870),(1354,14430126247),(1355,1026942225639637192),(1356,13651113095329265180727),(1357,936862535503962271),(1358,981886984019689614),(1359,120410617782426),(1360,118211594543254),(1361,12987052815129321799712),(1362,93695994050526330485137446),(1363,13872496542762007986201),(1364,1914089222441615402),(1365,932356186829086879),(1366,3122240455364105195389349438561857214248787978),(1367,2028404386284037923462673126932490),(1368,556749474090266561228193417926154848944138),(1369,1094477526070509718),(1370,232760535631337505000222089233),(1371,102815948423322),(1372,109412145684622),(1373,15503999119),(1374,12987016786332369551377),(1375,3023201),(1376,1094495120471548054),(1377,1026938926232289433),(1378,16617114724944771795730637837180223498),(1379,1094498968963555482),(1380,1058466322915647686),(1381,232760535926408825896098283542),(1382,86441406115155582617075737),(1383,37783396492988639521259576),(1384,423388948413792288),(1385,104575551798932480008347677),(1386,127558852821031),(1387,562999986703908926),(1388,1044962122311000233),(1389,319899157859336450803496869196132342038545),(1390,127007620407462),(1391,8634067138824709456076),(1392,127005942538390),(1393,986391685037965471),(1394,7505387856700126030729720984199195),(1395,8375664079363223412878),(1396,13356005721448725102666),(1397,1526756559844163594),(1398,28413114347620815381717014),(1399,134156727500883),(1400,1657386792527921231),(1401,127558852591655),(1402,36573843389492213317894169),(1403,299615645461918801333137440793),(1404,1040449725517127830),(1405,12214255646),(1406,12618523257621661278230),(1407,127007486197902),(1408,716156463458951310),(1409,500184299868763656465291255862),(1410,936862535235526815),(1411,1544801199621603384),(1412,1099011914909311159),(1413,1657386792527913033),(1414,842261101920100494),(1415,986376289995956366),(1416,986375740105826446),(1417,120960976576539),(1418,133604757151925),(1419,10588710352276196573206),(1420,12986931214640310984736),(1421,12987052815129656950809),(1423,104575551798932479471476767),(1424,16617195862012035674647215643683856399),(1425,127008023134358),(1426,27918057534),(1427,4612109405175033364509),(1428,3468267126628559306774),(1429,284756435538809092576119423010),(1430,227808473316528056540720521230),(1431,25569247294),(1432,4612208495364099768382),(1433,28413151358217949630693398),(1434,1855551773738893372),(1435,3121511),(1436,15571149026),(1437,1094500068944937170),(1438,28413151371729298268962848),(1439,28454928446),(1440,122105197404643204859756578),(1441,227808473537925018619830550550),(1442,6937128844260749150472459382349894),(1443,567652471836953652352421959925243681923154),(1444,1094478076094881962),(1445,100617260703910),(1446,1058448728716075162),(1447,3468267139824309649430),(1448,36573474310481806752948246),(1449,14497276114),(1450,87421443293326),(1451,4169450606598021529670),(1452,27506014208585616442236954),(1453,12349530290),(1455,129207784677578),(1456,56523923687580202316316702),(1457,1094503917571113162),(1458,100061531258905),(1459,37783212016548400826384464),(1460,93694961032856553415655455),(1461,1058470171944542412),(1462,127008761307302),(1463,118761685827607),(1464,12617996332616565317657),(1465,4612231004014239809561),(1466,127008023134391),(1467,10738720922),(1468,102815075917981),(1469,100616052662414),(1471,87971601760401),(1472,990912328102273183),(1473,1058466873409667279),(1474,20771479616325677961960456857401491490),(1475,13577366650333239771215),(1476,120960976511003),(1477,118761685434451),(1478,103366643630131),(1479,118211594076303),(1480,98967724851368),(1481,4169387549606772596798),(1482,972895731106177177),(1483,134704402981042),(1484,127008090284185),(1485,14020088509751939129436),(1486,113652604392412726822567977),(1487,73450951463264434129682638),(1488,1094504467595583690),(1489,783714853969403932),(1490,118761684885575),(1491,8929206035155875692742),(1492,1666456664482406450),(1493,12766097210211606159386),(1494,20771641885508748347590385332159676450),(1495,12322848430735546228806),(1496,73450951463264433928257740),(1497,8296332500252484433236495423520786),(1498,6937420966373282454330931436748870),(1499,96768768532622),(1500,1058470171877425322),(1501,87971601793169),(1502,940945655644502052921225642029),(1503,133605361385687),(1504,222108463186019),(1505,114852565094406983399596124),(1506,7708053499434445309184694555074570),(1507,6775141880085588885621298107613254),(1508,62871706699349633019265160),(1510,118211594469399),(1511,127008090284182),(1512,1089973926376063130),(1513,232760535631260920716745457686),(1514,1099011914909311157),(1515,4612208487667383910460),(1516,6369280803736156874078513518837819),(1517,6825840306605429293118),(1518,846785747288966696202599587919),(1519,129205167038618),(1520,13577366650333038248013),(1521,118761684885527),(1522,851280396406726710),(1523,120960977158219),(1524,111838699131638170830815314),(1525,8634067138824441004186),(1526,12987070829527361126429),(1527,1044962122311327951),(1528,127008090284191),(1529,118761685827743),(1530,423388947876921376),(1531,96218408689806),(1532,3724368744495445259213762556098501381221564482),(1533,114852565094403134571905113),(1534,120407194837137),(1535,6774859662702258768415708425093199),(1536,118761685434511),(1537,127008090284215),(1538,12987070829527831322704),(1539,8929215044004330766538),(1540,8929070911221921120426),(1541,3247018814125625303065),(1542,247605539200120032794440384522),(1543,4280162592940142247998),(1544,972895727750733974),(1545,87971601760283),(1546,8966176069101918019757),(1547,309519165923820839817278324815),(1548,708130114515642441741661061145),(1549,282281160255261593010564563010),(1550,127005942538393),(1551,2974049),(1552,56524034363536096271450254),(1553,282282369181081207639739269186),(1554,53199119357155448965939336),(1555,9003105606939157643476),(1556,133603213639863),(1557,282282369181081190045405478946),(1558,8929282601847367581903),(1559,14020088505352482938909),(1560,932333094467485841),(1561,13651113095330943262770),(1562,1026938926433222798),(1563,1040428282691272873),(1564,100949106390486919353589774),(1565,11252964273515818975266),(1566,2150183031385254387290908018622474),(1567,114363102478481),(1568,12987016786332637962257),(1569,14020088512500852293692),(1570,851283146125410358),(1571,1589832798117167152),(1572,34156139324222143325405216),(1573,8412701696994047139994),(1574,708130115438011183268981104654),(1575,309519165923748763527515709457),(1576,11812593834),(1577,129207314809039),(1578,100066967076913),(1579,66498447071048940483936400),(1580,833265998165647414),(1581,106393072833226210363826208),(1582,1026942225639629000),(1583,13577312602188029493265),(1584,103366625961301253300871199),(1585,62871706577752443885592712),(1586,7600896314770914394139),(1587,12987070829527897997341),(1588,12322933999678222057486),(1589,1089968428347703312),(1590,1089970077414260850),(1591,837768498281513018),(1592,96218006151321),(1594,102266795712543),(1595,133055739748507),(1596,810742502202261534),(1597,1094503917571063974),(1598,1094503917638443174),(1599,1860043827621675046),(1600,121510666354899),(1601,96217939001494),(1602,842269349196808334),(1604,95667981844513),(1605,837755302798901281),(1607,85772108242972),(1608,119856968712281),(1609,102260554547225),(1610,299615645461918788137387237393),(1611,986406528444915871),(1612,36574175471425633317494801),(1613,8486285983814104367160),(1614,6863008549519725232191),(1615,837755298839748666),(1616,309521584070553923360387235865),(1617,968370137890807953),(1618,4645058068870612903661441959280657),(1619,118209245347999),(1620,118209916559519),(1621,986391685037899935),(1622,14631010397),(1623,4746593925704096623622668696158234),(1624,1089984367642452046),(1625,1089950282781990928),(1626,36574286102347181608861728),(1627,7600878270131204579382),(1628,8486321992267675230262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457765,get4 s2457765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c4b9800f047d 0x15bc2b889650ff2 0x18e454785c90ff6 0x61420f852d0e02) (w 0x1df4400880309ee 0xb9c120824f0ffa 0xc7451c8c789513 0x167c5448341063e)) (q (w 0x1ce419887c30f42 0xe1e14f8623070e 0x5ba39cc56f0ad1 0x1e8451cc11900b2) (w 0xe1c14f87a70662 0x2c7602c829e9513 0x2d7663c83310721 0x2c00180e90522))) (q (q (w 0x8cc124824b060a 0xa7c58e83210682 0x2df6544859f070e 0x1c7a362c0110d89) (w 0xa842d28a8f0bca 0x8fc4b283010ff6 0x107c27380950d8a 0x200c3be8c790fe6)) (q (w 0x47412082e70ffa 0x18e4547884a8e3f 0x14b411f8701040e 0x5fc20f84e70d8a) (w 0x210c42688530722 0x47438f83310f06 0x93c1208b7d0c46 0xc841a0824b0492)))) (q (q (q (w 0xa7c544859f070e 0x5241f4803c8d8b 0x25412786c5028a 0xd04124824b16ba) (w 0x2a2414f859f0642 0xe1c5be8b0d070e 0x1b1651c829e870f 0x14c238fc2071771)) (q (w 0x13dc2508183082a 0x28e658e816e8a63 0x1ca4544c01102e1 0x16411f4b0d80b2) (w 0x2bbe2f28aee963b 0xaec4cc89ff11b6 0x237446f84a709ee 0x1e5446c8181082e))) (q (q (w 0x288411e888b049e 0x4444e8b1d0602 0x1640b880c30026 0x2c343ed884b115a) (w 0x3d43628387053e 0xa82586ca39023e 0x19342f280d10116 0x14ac1678707196a)) (q (w 0x128c0c184e9195e 0xb3c01a408b8c46 0x1f843f18417030e 0x1f543e7877b0fba) (w 0xd604587c50f9a 0x1f443c58183146d 0xd62c480351102 0x22d444a85311105))))) (q (q (q (q (w 0x1f4c3c688af1166 0x288458e8301006a 0x27c06180130022 0xe1c019833b02e2) (w 0x28e408f80f50d8a 0x90402c8b0d0b12 0xa7c4e2831d049e 0xebc20b8a16806b)) (q (w 0x14c6054876c8117 0x10946528a9b110d 0x6043c8835706a6 0x1f5c3c888a90792) (w 0xe1c127803506ae 0x28e408f80f50d8a 0xd614f8b0d0b12 0xbfc00889870681))) (q (q (w 0x28e401a8c51047a 0x24da01ac29f00b2 0x168c4ea41818946 0x213419887fc8d8b) (w 0x170c2998738930f 0x212450386390b22 0x107c64a86fb0e02 0x15c259878312ce)) (q (w 0x20fc42988510b4a 0x188c198817d1096 0x1b1636287fa8e73 0xc2250bc5a50ff5) (w 0x212c10389d515b6 0x107c34085a30b4a 0x214c3c1817d0966 0x904127898710a2)))) (q (q (q (w 0xe1c14f86230682 0xcec51bc331006a 0x27fc4214a39863a 0x32d410e842709a6) (w 0x316a10ec0f509c2 0x17402787271336 0x7dc2998ae70b22 0x1f243ae884289a7)) (q (w 0x1d3427b84e71432 0x213c2f3860f196a 0x169410e84d30bbe 0x81c0be84b31096) (w 0xc1c628898710a6 0xa3414c88511472 0xa7c18e8a37058a 0x8761988035070e))) (q (q (w 0x104c2b58af71091 0x7dc1038739001e 0x7c40f5817d047a 0x261c172885103ce) (w 0xb1419880cb0c46 0x87401a8387053e 0x28de1038c508e73 0x270c5428a399096)) (q (w 0x12cc27b852b0dfa 0x261c42887c902fa 0x1ce41a0830d0642 0xd41c3829f0c46) (w 0x1ce619888530662 0x1ce4124824b16b9 0x87601a829f043a 0x1ce625981870d01)))))) (q (q (q (q (q (w 0x2a043078a7d1351 0x1c0437f8639120e 0xb3c259873912ce 0x1df44c388031002) (w 0xa7c3118241049e 0x1fb43f287e9070e 0x2c3601a821d0fea 0x2aec58ec1d30479)) (q (w 0x325426987f916fb 0x1fec2598623030e 0x1c442c844d3840e 0x1fe44f885710ab6) (w 0x2b9c0de81d30bbe 0x134c3be804f047a 0x7dc10387fb0b4a 0xd041468299052a))) (q (q (w 0x1c464018801063a 0x31e45dcc1c708b1 0x13c11d4bcb8402 0x134c0f54bcb9796) (w 0x1884186834116c2 0x90c0d686b909e6 0x17cc2bd8bad0e72 0x183c53e86110be2)) (q (w 0x1bf437f89c3120e 0x1c445e5877d12ce 0x200440182cf0966 0xe1c14f8623130e) (w 0x1fd43f687e50fd2 0xd65868035043a 0x9340e3804f046d 0x2a3c36285c6853f)))) (q (q (q (w 0x134e0058bb6870f 0x8a40d781b516c1 0xc141138c508d8b 0xf4439b471184e2) (w 0x170c10b81df050a 0x1cde2e2861d0c36 0x307c586c4130a59 0x8340f54bb795d2)) (q (w 0x15c42e24bcb835e 0x247c36c83f8983f 0x133262dc515075e 0x47426c4c73875e) (w 0x323610187e6990f 0x161a4aac5a512a9 0x139c3f94c95873a 0xe741ca890a994b))) (q (q (w 0x32be0f882c0873b 0xf141aa86f91675 0xf1629e837b0fee 0x9cc6578c8d18f1) (w 0xd6c22285dd0bfa 0x4c59c83c50782 0x14f43fb8375002a 0xf141738964878b)) (q (w 0xd6c1e08448878b 0x178c233837d06ea 0xf1629e87f7078a 0x16ec59c81af0b0d) (w 0xf141ee83750b3a 0xd545b143c58a7a 0x14f42248b3a8bfb 0xf143fb837d0bfa))))) (q (q (q (q (w 0x1be61aa85ba8bfb 0x1b2424e84a50d69 0x27744da8bc708fe 0x1df420b85c30e5e) (w 0x2cec0f6842700ea 0xfac1f187fd0b0e 0x2437c835b0796 0x26b459c856f1576)) (q (w 0x1fd43f687f70fe2 0xdec3f7835d0b12 0x2e8411285a31002 0x130429e83c50b42) (w 0x8961ba837d0bfa 0x14f42b681d30fcd 0x15c2024225844a 0x14d44a18b3e86eb))) (q (q (w 0x17f62cf80ec878b 0x1ad643484a70f51 0x1c221cdc39b0b0d 0x1be619682e70066) (w 0x250e25084a30f7d 0x228c4d6c4b30f5d 0xebc46f4b399286 0x2f1e39785c296c7)) (q (w 0x156a646c73d0c39 0x128c3dc4b37966e 0x32ee25187bc995f 0x2002654cca91671) (w 0x256a65ec7a10966 0x32f46548b39018a 0x20da654c6f9065e 0x32a665487a50966)))) (q (q (q (w 0x32fe0b8800d0581 0x167c40f8191016e 0xcc05b895a9983 0xcb46548cc10b3e) (w 0x1f0c20f8bec9983 0x5d40cd81970efa 0x2714194834097db 0x11a414889f518f2)) (q (w 0x1c5c4cd8bed0bfa 0x7443fc85710aba 0xb041ae81bd038a 0x2fc24882bf092a) (w 0x20043fe84a10fe2 0x267c14d87f71006 0xcbc654859f1982 0x157617384990c46))) (q (q (w 0x17f6194832718f1 0x8f238bc2250ffd 0x30624cfc1ed03d2 0x7240dd417782ee) (w 0x1c6a4fac54f0a7e 0x1c6e2a4834306be 0x16f44d482cd0c21 0x149c30f86210836)) (q (w 0x2134209883e9833 0x33061ef814a9953 0xe4612882530721 0x12fa661c09501e5) (w 0x31d2237c46f012a 0xb7462c421d843a 0x26b625089ac98b3 0x318258fc517163d))))))) (q (q (q (q (q (q (w 0x144c0504c618a36 0x63e05a818e8143 0x141a63ac0590e11 0x147437745078a2a) (w 0x30162868c048ddf 0x2f724b6c51712d9 0x146c6264bdd8a2a 0x24c62878930989b)) (q (w 0x10f259dc9f91675 0x128c605443d868e 0x30f61a28c3c9817 0x1a6a4fdc51513f5) (w 0x6840fe469b830e 0x1c6e1b2871a83fb 0x2e1260bc50f182d 0x15245d64b858a96))) (q (q (w 0x26a62a589a8975b 0x1d2a00dc41d0035 0x59464d441d8a92 0x2ac628d8ab08e97) (w 0x2dc236fc51d0dbd 0xcbc4b64b718a1a 0x54e289815292db 0x31a2626c3311899)) (q (w 0x143c5864c698a1e 0x2e4e2878b92961b 0x2882524c5151491 0x12c400d4a2180be) (w 0x2ede2878bb68037 0x1b3a5f6c19117d9 0x66c06445138a26 0x190c02546cf8326)))) (q (q (q (w 0x5e43f14c9b8c5a 0x119c30185de998b 0x2e3e0058b8e998f 0x25660a985e712b1) (w 0x1362664c43305f1 0x14d42ad4ccb89c2 0x27ce1e189f2999b 0x1e722cbc6230b2d)) (q (w 0x1f3a667c893082a 0x165a668c77b082a 0x6ea669c55d0626 0x8f266ac2db05b2) (w 0x14ea66bc041037a 0x154c23b4cd98e1a 0x2e4223bc54f06ae 0x235a66dc2db05b2))) (q (q (w 0xb0266ec89306ca 0x270c5424cdf8016 0x15a437b858699c3 0x1d5c4cd896699c7) (w 0x20043d0856f0c22 0x1644f2877d0ffa 0xb142cf800f009e 0x157419786230582)) (q (w 0x8f4005823d0df2 0x339e66f823c99cb 0x20043d08c990ff1 0x13c02c877d0ffa) (w 0x167c162832f0c46 0x1be4672823d19ce 0x15c4583848299cb 0xb52674c62306ca))))) (q (q (q (q (w 0x30aa675c6610d26 0x241c48c8a3b050e 0x15c44754a3b8dfe 0x73c6724ced91ae) (w 0x15c2034ce58df2 0x1bec51d8c7e99df 0x334c29585a50b62 0x1574311831309ee)) (q (w 0x1545bd4c7f8ae2 0x104c20f88250f02 0x14ac293817519e3 0xa6c37c855d0c46) (w 0x33ce672883305ce 0x139c3e38bfd1051 0x2dc0b64bfd89ee 0x20a43a5818d0236))) (q (q (w 0x13dc2738bfd0f8e 0x18443ab899b19e6 0x1be42ae85570ae2 0x20dc41982e70536) (w 0x46c4b84cf599ca 0x139c3e38829031a 0x6341a0497189ee 0x15a42ef87c70572)) (q (w 0x188429e830d0626 0x17942f389a9106a 0x183c2b7857d0af6 0x1bfc4e189070c22) (w 0x20cc2ae8cf30dfa 0x20bc41b8823100a 0xb9c14d897119ea 0x199267bc6f919ca)))) (q (q (q (w 0x281c483859114fa 0x1da67cc6fb0dfe 0x104c01c882500aa 0x259c29387810816) (w 0x167c66d87a519f2 0xc3417583110682 0x188c5e18a8512f2 0x20ac40286f90aba)) (q (w 0x63441985a5106e 0xbae1738ce50536 0x1da44cd86370a4d 0x20cc2ae862305d6) (w 0xb9c14d8971105e 0x1e02175c6f919ca 0x334c0c28c89031e 0x20c42d282eb0f8e))) (q (q (w 0x20cc173829b19ee 0x4c2175cce519ea 0x20e2031c0d500c6 0x702098cce505d6) (w 0x31fc33082eb8cda 0x334c16982d10b62 0x6340c887c70f4a 0x20ac402832d02ea)) (q (w 0xa6c09888391046 0x3394419883705ce 0x1984175855a98ff 0x2014196855d1476) (w 0x20dc2b888231056 0xa1c37d88fd0b62 0x33cc37e89c30c3e 0xd0418688330b4a)))))) (q (q (q (q (q (w 0xb144b8882f18fe 0x3394173829b1072 0x308a175c1310df2 0x76c0ef855b1502) (w 0x310c30f85f105d6 0x1bf447e86391386 0x169467986fb0e02 0x25c4411882b0b5e)) (q (w 0x1be4173829b1072 0xc3441988370ae2 0x33944178c7f0682 0xfa175c131058a) (w 0x1dc1ef81390456 0x1e0402a840502de 0x102c209841f104a 0x31fc1a082eb12fe))) (q (q (w 0x1574311882f0ae2 0xb144b888371066 0xb9c14d88390262 0x6a01fc6f919ca) (w 0x252412382d506ba 0x20d41bf867d0d26 0xa1c2f389a90cc2 0x20c42e4860b03be)) (q (w 0xcb44bf85a50b62 0x208c4158805105a 0x241c3808639106e 0xfc31b85270dfe) (w 0x1be441c89711066 0xb9c14d81310c46 0xd0200dc55d19ca 0x187c1868313077e)))) (q (q (q (w 0x1bf44e1801b0c0e 0x25c401f86370a4e 0x20dc09882c51072 0x188c672829b1066) (w 0x6e37c855d05ce 0x20d44ec821f0411 0x18bc35585370baa 0x187c41882e9050a)) (q (w 0x20141738a8f0b62 0x171c2d185571056 0x181c41c801b0482 0x1bf44e186fb1432) (w 0x188c29387010c72 0x20e201fc57d0aba 0x15ec01f860f1352 0x241c41188050afa))) (q (q (w 0x1c0431c85c70dfe 0x9042ae86230a4e 0xecc2c0403f8036 0xfe01f88368263) (w 0x15aa104cbfd1071 0x1e940c3876d06ba 0x27c39a80b7104e 0x336c12a81e50582)) (q (w 0xb9c14d86370aba 0x2de3c086f90036 0x2dc0da8971138d 0x1be431b803f0412) (w 0x15bc173829b0036 0x18dc2e4403f9066 0xb9c14d801b0482 0x25c431b8909007e))))) (q (q (q (q (w 0x157431188391066 0xfe173829b0df2 0x9042ae86230b71 0xa6c41c89710036) (w 0x20dc2b886f905ce 0x33c4419803f105e 0xb9c14d833f1066 0x2dea01fc01b0df2)) (q (w 0xcfc3be878900be 0x73c52c40b7849e 0x1be419780b683cb 0x107c209803f0036) (w 0xfc02e8a3c816f 0x6f40e8897c8413 0xb6405b82410582 0xfc125824918f2))) (q (q (w 0x8ae37c832f0036 0x174104840706ba 0x27943fc4209807e 0x8aa12ac35d06ca) (w 0xb644ba87f906ca 0xfc125824918f2 0x8ae37c832f0036 0x61c14dc0bb0f41)) (q (w 0x1df437c855d0eda 0xcbc00d803f049e 0x28d42ea42e9813e 0x95c1368a190ffe) (w 0x172415e85330e5e 0x1fe42b781d10ada 0xba41ae836504aa 0xb6405b82410456)))) (q (q (q (w 0xfc125824918f2 0x8ae37c832f0036 0x256a12ac5711001 0x92c1248c7905b2) (w 0x1be4197801b007e 0x8ac3f880c705d3 0x8243f786f9065e 0x259c14d4209865e)) (q (w 0x1be43be855d0c46 0xfc00d824f065e 0x1fe400989e48457 0x1c0431c85c90ae2) (w 0x1be405b82410456 0x6c125839b1002 0xba4197803f0412 0x16741ee85ba816f))) (q (q (w 0x234c2b888e68413 0x233c2b888dc8457 0xba646481ba8537 0xcfc160823502e1) (w 0xfc00d86f90676 0x26a431042eb816e 0x179c452432d8c3e 0x30417543b39142)) (q (w 0x271205bc6f9016e 0xbae46081e505b2 0x1be21dfc3af0b29 0x2dc01f801b05d6) (w 0xfe19f81708037 0xcbc05b801b0ff9 0x2de2598cb48037 0xbae311841515e9)))))))) (q (q (q (q (q (q (q (w 0xcbe18f831d0375 0xf760da820b13f9 0xafa169c2d31279 0x9c42c243df817e) (w 0x331c0e6853e8abb 0x16e647b84d88b0b 0x32d2349c1990f85 0x187237cc4b309ee)) (q (w 0x1cd62d28535166e 0x3352484c3170359 0x179c466497d8a9e 0x6ec4e3c8c9118a) (w 0x29662a781ba9477 0x2382540c26b0375 0x171257ac8e50bce 0x14d42b885d51446))) (q (q (w 0x2cde1098c0c9447 0x1a8e33186a30631 0x2dee3e183310f91 0x188c3be8cbd0d01) (w 0x65c0cc898702ea 0x21425fec709006a 0xcc43c187a70e72 0x2dec0cc819717fa)) (q (w 0x188c10b85b1062e 0x30364c38709006a 0x111c18c827b04e9 0x47464386a7060e) (w 0x13cc42088430d72 0x12c425584e109ce 0x188c4b3852d0946 0xc3401a81750036)))) (q (q (q (w 0x31fe20f8845107a 0x2f0c1bf85ef0261 0x1384280868b0bae 0x137c26d884f084e) (w 0x170c1d18245151a 0x212c2d28593151e 0xc1c0fb820704ae 0xd40ba811d0612)) (q (w 0x107c4238845100e 0x91414486a28263 0x6c2d28a8f0c36 0x315424789d48bdf) (w 0x212c103830915b6 0x210c273848f8bde 0xc340ba86e30262 0x281c20f8845100e))) (q (q (w 0x1c0431c86fb1432 0x1e9c63f86fd1386 0xd40cc8783032e 0x1c244c38c0d16f6) (w 0xe8c2c9884a8d17 0xc2426e81f7040e 0x139c30c8843023a 0x109c247830d09c2)) (q (w 0x210425180a70902 0x281c31c89c30d16 0x1bec38086fd136a 0x1e0c3d3841f18fe) (w 0x188c3f48807108a 0xc344c381750dc6 0x2dec0cb8199181a 0x1332247c709006a))))) (q (q (q (q (w 0x4741c387f30746 0x28dc184824101ea 0x270c2f787fb040e 0x1c0437e89a10c72) (w 0x1b8c311852d0df6 0x1f94606830d02ea 0xcc43be841f0fea 0xd45bd8199091e)) (q (w 0x8f21c3c9870e12 0x71c1e385ef80ba 0xa4404d8c7906aa 0x90426d89b7029a) (w 0xc1c103820117fa 0x18643f9811d0612 0xcc41c384e109ce 0x2dec0cc8197091e))) (q (q (w 0xc3438480350dc6 0x1fcc1988842829b 0x123e27b814c870f 0x213c345c5e710a1) (w 0x2b6e51a87fe8d47 0xc22351c6a30662 0xcc43f74bfd8246 0x15c43064c55907e)) (q (w 0x2bfe02e8afe98ff 0x242c35c83a71095 0x1a8c2f88849035a 0x303442885710afa) (w 0x201c41e814d062a 0x270c30d835d108a 0x2bc41c2856f0dfa 0x1b8c63483a31606)))) (q (q (q (w 0x188c1fd87010c72 0x5d458686fb13ba 0x104c2478709006a 0xcc43c18047130e) (w 0x78461d82469607 0x104c57885c71877 0x32242d28a389913 0x21145818061049e)) (q (w 0x30343718331100e 0x1c0431c814d062a 0x1c2401a8175161a 0x1ffa51cc987091e) (w 0x14cc4e285d504de 0xc142ce8a3704ae 0x169430a87fb040e 0x286418686e30b46))) (q (q (w 0xd40ba8b0d0df6 0x1fdc4c3848f0e12 0xe9c35c4b039472 0x1fec2f8857b176e) (w 0x28dc4008a350a72 0x6b431a870d04aa 0x171c30d824103c2 0x1f943fa8b0315e2)) (q (w 0x18e44e18a390fda 0x104c58687010dfa 0x1c2401a81750dc6 0x53418a8c0d130e) (w 0x2f545ae4255891e 0x8f45738201038e 0x1b8c384805d0476 0x95462a85e50d46)))))) (q (q (q (q (q (w 0x2fb451987a08d47 0x1da43b2899b120e 0x188c40086a30c36 0x123c4c38709006a) (w 0x107c62346a38fd2 0x93c0ce877d17da 0x1b8c31186a30482 0x4a44c38709006a)) (q (w 0x107c624419d829a 0x188c120824f0f06 0x21241bd89728d47 0x170c2b788510ae2) (w 0x6741988783083e 0x95462a86e3130e 0x170a51cc7010c72 0xe8c47c85c71876))) (q (q (w 0x7dc103884b0b26 0x28e403080570476 0x1bec3808a070c72 0x201c0a68315181a) (w 0x67419886a3108a 0xd40ba8987091e 0x95462a87090dc6 0x66c5b287a68d47)) (q (w 0x14ac296841f0f06 0x188c0ce83310d46 0x261c384803502ea 0xcc4425419d891e) (w 0xf0c5fe448f8ff6 0x1694247820713aa 0x95462a819d0b46 0x1c24186814d0252)))) (q (q (q (w 0x8e20a6c9870dc6 0xcfc628419d838e 0x123c351c20704ab 0x1c2401a86e30b4a) (w 0xcfc01a48f9930e 0xce401a4a398e12 0x28e462886e28673 0x2c0e10881fc9473)) (q (w 0x45e08b80010ca1 0x18ca328c4470bb9 0x1e0a07bc0f901ee 0x3154205841f06ea) (w 0x164c586852d0746 0x1d7c3b48a071336 0xd40ba8623150a 0x7dc47c814d130e))) (q (q (w 0x1c2451c8207091e 0x2f9c2c940f98dc6 0x2bf23b4c75f140e 0xe8c42084dd014e) (w 0x286431c85930262 0x1c0412189b5140e 0x2d9429786810df6 0x1e0c3d3841f0ed2)) (q (w 0xc840cc8197023a 0x13dc2738b7b070e 0x5d431180f909c2 0x7dc47c8987006a) (w 0x1c2451c8207091e 0x136a07cc7e90dc6 0x188c5f64131823a 0xcc44c38709006a))))) (q (q (q (q (w 0xdd462a476981f2 0x188c2968b0d0816 0x1c2401a81750dc6 0x107c2964375930e) (w 0x164c1d183750efa 0x188c542875f140e 0x5344c3803502ea 0x81c24781f711f2)) (q (w 0xcc437187091472 0x32f455e437581f2 0x5d431181990efa 0xcc43848987006a) (w 0xdd257ec0cb01f2 0xdd657e8b7b09ee 0x13dc1c3813116f5 0x2a141d184e109ce))) (q (q (w 0x1bf450389c30b26 0x5344c383750df6 0x81c24781f711f2 0xdd637187091472) (w 0x2dec37e84f719c1 0xdd43d081970ed2 0x81c24780f90662 0xd44c3814d1472)) (q (w 0x310207cc7090dc6 0x13c11f414d8c46 0x9441298a8086eb 0x1da6132852a891f) (w 0x440e58a81057d 0x25d400589e691f3 0x1b142ce87110a82 0x1c4600d87eb040e)))) (q (q (q (w 0x18342e984530e6d 0x284c397875f0c16 0x16443918a07120e 0x1f943f689f10ae2) (w 0x1ffc3fd85a50fea 0x338c51587f88ba7 0x25743fe82c50a86 0x31e418f83050572)) (q (w 0x1cde00d87eb05b2 0x1f9a4f3c4390c4d 0x1754299859d0d8a 0x32f4307874d1432) (w 0xc1412b8737146a 0x1ffc400859f058a 0xb6463c831f12ba 0x1f9a362c01b0fd6))) (q (q (w 0xb6463c86c50402 0x2c6a362c01b0fd6 0xe5454b47378c46 0x282515c491092e) (w 0xb6c3624a39894e 0x14fc1be856a8d8b 0x12cc20f891695fb 0x1b1419e803496cb)) (q (w 0x2d92362c01b0fd6 0x3e44014b658c46 0x2f560068cde976f 0x2f9e3628b5b176d) (w 0x1fdc5fec9c50471 0x6c3f58bb704d6 0x16945114c0d97ce 0x156c2b887fc9877))))))) (q (q (q (q (q (q (w 0x27c42ea87431282 0x74454087f90e22 0x28d460681bd038a 0x95c40086c50fee) (w 0x2edc5f382710ffe 0x1c463f3801b0fd6 0x1cd62f385710e69 0x8a610482290b39)) (q (w 0x1f9a4f8c3a309bd 0x71618e8c79038a 0x338a606c4271995 0x174c3fc8c4183aa) (w 0x150c4018a351002 0x7dc3fb8a8117be 0x1ffc38883010ffa 0x1fac5db8be704e2))) (q (q (w 0x271467345d38036 0x72c13586c50fee 0x1fac5db8be70ba6 0x2a020e5c7e70036) (w 0x174e15f82c1039a 0x310a362c73d1885 0x2bbc30f4711965e 0x1bd43af8aef8996)) (q (w 0x712597c91f124e 0x31e416d82bd063e 0x20020e2c31f063a 0x1ffc0b284f70e22) (w 0xc340e581c504e2 0x71640183210f86 0x1fba5f3c24b186d 0x1d7c60c4c3786ca)))) (q (q (q (w 0x1fb449386fb0e9a 0x30660e587f50fca 0x12bc493875f0659 0x75c3f287ed1832) (w 0x1ff418f831d18f2 0x1f0c27b88010fd2 0x72c18688030642 0x1fea0e2c165038a)) (q (w 0x2f9a112c7ff044a 0x984159432d840e 0x311e64685d49833 0x7ae14a81eb14b1) (w 0x15b40f880130ba5 0xff2624c1cd0ad2 0x1ea262ac91f0db2 0x6ea644c01b006a))) (q (q (w 0x22f40dd4c8d8f6a 0xb6c52c8cc6996b 0x334e44381ba9997 0x337e04c801b1041) (w 0x8e2670c5351155 0x14a2672c1bd03ee 0x2a425180a11382 0x2c405287ae8a53)) (q (w 0x1ea42598ad099cf 0x60c3bc4cf182ca 0xf40a74cf3830a 0x2a9600d8aa499eb) (w 0x33de081810d0f85 0x1ea43f580a710b1 0x1e9c053884099f7 0x12cc2934ce799ce))))) (q (q (q (q (w 0x33fe45c81ba99fb 0xffa680c3a30b25 0xe6447643ff888e 0x6c59f43938726) (w 0x341605882b49a07 0x332a228c01b08a1 0x341e19a82d9182a 0x3142684c00b02d9)) (q (w 0x342e1038305066e 0x187247cc8f90581 0x1c342f286350b62 0x3436299853b0bbe) (w 0xbcc17a802d03fd 0xfac2dd4d0f8036 0x76c14381ac8b77 0xec28142878a9a))) (q (q (w 0x2a62688c149028a 0xae411c4a998866 0xd442b42b9860a 0x71c11e4d138036) (w 0x162c2cd889c9a2b 0x162e1d185330b46 0x104c440876316d5 0x30aa3b1c89f0816)) (q (w 0x864615c5e70be6 0x1ae268bc61f0c42 0x17c421e4d1989de 0x209a68dc7110c3e) (w 0x2ce40cd8341049e 0x18543068929058a 0x1c3c0438d1b061a 0x22543c584e715ae)))) (q (q (q (w 0x10643b1841f0b16 0x225c2e485c50836 0x228c2b8889d0a66 0x1bd459f8639114a) (w 0x241c59289c3123e 0x162e44f81650ee2 0x308a5f0c41917c1 0x183425484af0bce)) (q (w 0xbcc42c4c238c22 0x2e141a0827d0642 0x7dc59c84af032e 0x168c309859d1252) (w 0x22543e887630b86 0x345c27384f709de 0x18f444e8533101a 0x90459289c30c4a))) (q (q (w 0x2f8461181df058a 0x1dc44838b3f0c72 0x227c2b888a502ca 0x162c43788971146) (w 0x12a425786b88ec7 0x85c0d68c2b1252 0x308c0ef8763050a 0x18e4483858b17c2)) (q (w 0x225c4378b3f0ee2 0x228c44f8571101a 0x31422c5c8a502ca 0xeca3b1c2070452) (w 0x209a615c5e51612 0x6c42c8d178ec6 0x162e299889d0b16 0xb740ec82b11081)))))) (q (q (q (q (q (w 0x85c12b8341035a 0x1ae454285df061a 0x147c2f285f30336 0x18443068b390952) (w 0x228c406889710de 0x107c3c584190836 0x346e120816512aa 0x1014680c1f71a01)) (q (w 0x209c68ec0570476 0x22043c585c50482 0x104c20f86390e4a 0x5944aa8b3f0816) (w 0x15c42c588a50b4a 0xd268fc89f1146 0x30ac59c80f90322 0x216430689831857))) (q (q (w 0x171439989070036 0x22942d288a30ae2 0x1c4c01a4983913e 0xb14614884101f2) (w 0x3486452801b10b2 0x228c3068c2b0c21 0x30ae452801b10b2 0x348e4408d1d0f15)) (q (w 0x170c578840b083e 0x1d343aa8a070c72 0x34844c182411856 0x227c2d288270ae2) (w 0x14d44508d1f114a 0x162e29988a30b16 0x1d5627984ef0d75 0xbcc10781f70411)))) (q (q (q (w 0x157461449839a1e 0x2c662578b189857 0x8f268cc4f31a31 0x14cc0e8856d001e) (w 0x249a68fc58b1136 0x179c60d4d2182ca 0x17141c583d108be 0x16945478a850c3a)) (q (w 0x179c2f986649837 0x2db60e98b6c8ccb 0x74467181af1891 0x136c68083089893) (w 0x92c68f4d01823a 0x226c29981d119c6 0x10642e54d1f8b16 0x5fc3f84d259846))) (q (q (w 0x349e02b805f0f16 0x34a62b4899f19c5 0x349669285af1845 0x18d25fdcbfb0a4d) (w 0x9644508d0d0622 0x6f41588aa504ae 0x1c342b7857d0ad2 0x14cc40685371a4a)) (q (w 0x1d7c31286911136 0x228c690872f0e9a 0x21bc44b858b113e 0x3472692c165114a) (w 0x22043c58d1d849e 0x102c2098d2b883e 0x210469285a5151e 0x1cbc68187251a3e))))) (q (q (q (q (w 0x22940b2889f1a42 0x106c2e54d1f904e 0x188430e8d190c0e 0x18d22e5c3110b62) (w 0x25d2692c2cd0592 0x209c696c1d1149e 0x1c342e58d251082 0x225c43785370e16)) (q (w 0x162c44d8533101a 0x1cbc451889f114a 0x347c1628d210ebe 0x6b468c8b308b97) (w 0x106c188857d0c0e 0x2a3c60d89790b8a 0x1d7c68f85cb0b4a 0x225c4378d210e5e))) (q (q (w 0x22940b2858b101a 0x22722e5c8a3113e 0x306e42c85331a2e 0x347441345cb8b96) (w 0x104c20f88810f16 0x1cbc3928a8f0816 0x5942d28927167e 0x172e2e5889f114a)) (q (w 0x2cc2611cbe11845 0x170468c85270c0a 0x1c2c611857b0b7e 0x162c44b886f0a6e) (w 0x228c44f88a502ca 0x1d3439786fb0b96 0xecc3064c239a42 0x228c44f88a51a36)))) (q (q (q (w 0x15bc0e985689a2f 0x59431286911a2e 0x34843a6875f1846 0x162c44d85330b96) (w 0x34341d94c23904e 0x260c30e825704c2 0xb2469282170b62 0x216431288410c7a)) (q (w 0x203444b87631a5a 0x22940b2889b0a66 0x34843af88a3113e 0x172c61181df058a) (w 0x14dc3868679113a 0x34aa4c1c8270b16 0x16944aa8b870816 0x229459f8725113e))) (q (q (w 0x85c5a04d0d82ca 0x181c598861d1a32 0x209a5a0c1df0af6 0x260c2d28b411a1a) (w 0x594406889710de 0x1cbc451889f114a 0x172c6118d210ebe 0x172c00d8c1a8b97)) (q (w 0x306e62488269307 0x64c3d787390f15 0x188c07c80350322 0x226460d801b10b2) (w 0x21642c5889b0a66 0x169445185cb0036 0x199239cc8a51306 0x1e2c5b282450486))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c0c881930f5e 0x210407c803502ea 0x6c42c880d112e 0x226439c8c1b1146) (w 0x21642c5889b0a66 0x227c45285cb0036 0x338c007899e8b17 0x172e4c581d10ada)) (q (w 0x1e2a39cc6150b89 0x102c20f840700ae 0x22841d98a0a9307 0x282e08e87d09317) (w 0x156a60dc0511419 0x16da0e0c5710382 0x13a45fa45b787aa 0x18a6314874c9847))) (q (q (w 0xd02624c1d108b1 0x1c942c84d17861a 0xd744c188809a37 0x25042e487610826) (w 0x2cfc2b8858b0c72 0x14b24c1c8a302ca 0x2df444d4d1f89ce 0x1d6c44e4b7d9306)) (q (w 0x1e2c118841f0452 0x2df4125824f19c6 0x22940b289831136 0x2f6e2548bda96fb) (w 0x1cfc4c58c491081 0x162c4518165164a 0x28dc42c8b7d0a7a 0x7445ed82bc9893)))) (q (q (q (w 0x210412b825d170a 0x2e744c585d50af6 0x1cfc48385c90b8e 0x2cfc59287710c72) (w 0x2164624878b083e 0x14f445083b3146e 0x5942c5880d10de 0x2df65be88a3114a)) (q (w 0x104c20f87251a45 0x16943ad8b3f0816 0x22940b28b7d113a 0x12a4277852696fb) (w 0x266c2e485c7175a 0x21bc59f891f0c72 0x228c4528165101a 0x9ec127878b083e))) (q (q (w 0x2df412582491396 0x2df44c1889a96fb 0x2df655d8d289307 0x80c66a4bdb83a6) (w 0x95c0e882bd0472 0x1cfc4c585d51082 0x14f445083b3164a 0x226451b885917b6)) (q (w 0x90445181650b16 0x18cc3aa498b9306 0x225c4378d2717ea 0x1b041b54c49901a) (w 0x312444083fb0c66 0x210415882b50102 0x8ec0de81d10082 0x15ec01881f70472))))) (q (q (q (q (w 0x2ba42c885c11682 0x1b5c39289c31a1a 0x2cfc59286910c72 0x262c44e85a50c4a) (w 0x162c406889710de 0x90445188a502ca 0x17ba1b5c5571306 0x2cfc4a0855b037a)) (q (w 0x162c451857102ca 0x260c120836b1136 0xb2433881c08b83 0x18342548b850d76) (w 0x2bc41b089a91252 0x156c0ec85c11102 0x25044838be10ec2 0x21bc59f87710c72))) (q (q (w 0x5942c5880d112e 0x226c2b88983114a 0x183a0e0c8a306d6 0xaf416282dd135a) (w 0x17061d18c6886d7 0xc8454284f70fa1 0x282c44a4881861a 0x209a4c1c4e709ee)) (q (w 0x17452041c18382 0x2f540e7823c9317 0x7060e0889e9417 0x29625a0c2711a15) (w 0x150451b832d0492 0x95401a89fd1682 0x209c5a0c2070ec6 0x31260e0801b10b2)))) (q (q (q (w 0x1e2c3e889ad189d 0x5d40c9818d0322 0x6c42c80f9006a 0xc7c4fa8238989f) (w 0x27f44ae8cc7066e 0x260c183433784e2 0x281c3af88810c42 0x9c419b81f70b22)) (q (w 0x169400d88590b16 0x228c624889d189e 0xdaa19bc1c1113e 0x95c39a8907037a) (w 0x1874623889b0eca 0x22842a183b30b96 0x313c2d2858b066e 0x227c4518c49113a))) (q (q (w 0x60c2cb43378382 0xcde19b882686d7 0xc5464c85e719f1 0x16944b38b65062e) (w 0x1f443d789ad03ee 0x227444f88a30f16 0x6340c8871304aa 0xd45a081750326)) (q (w 0x225c420882701f2 0x6c42c8623101a 0x95645283370382 0x3354389c1cf0579) (w 0x216444c83050402 0xcdc18681c10036 0x346a19bc255114a 0x1754628874303ee)))))) (q (q (q (q (q (w 0x9ac45083b3138a 0x169419b825704e2 0x2d0444f88a3113a 0x6c42c858b1132) (w 0x209c12a88a50382 0x95608486268383 0xcde2d28d1b1a05 0xece2f184670891)) (q (w 0x119e310858d0999 0x162e4e189e115dd 0x347a2c6cd190359 0x27845d54735883e) (w 0x1d9600d89268e87 0x171a3c5c4e915a5 0x6c53d47af883e 0x210649186ee901b))) (q (q (w 0x28ba440c01b1845 0x95244bc0ab059a 0x2ac3134255820a 0x248e25785269133) (w 0x17524b3c9a10e1d 0x1c2c0d685370bd6 0x260e67387f08bd7 0x26bc273810d0b15)) (q (w 0x2c7a2c5c01b021a 0x10441fb49ad875e 0x1b2c35d83bb06c2 0xfde269897486c3) (w 0x16524d7c3a30805 0x27f629a8b250e42 0x1f8a06ec0dd00e5 0x9a2517c7df0bce)))) (q (q (q (w 0x139c45942698d0e 0x1054448468791d6 0x29ee295852d0942 0x456316864f0229) (w 0x1040de823d0131 0x2141344aef8482 0x17458e42698346 0x2c458b86ac96cb)) (q (w 0x2eae273861e962f 0x1db21bac20706e9 0x308e1af849f0822 0x1e6a623c05d047d) (w 0x29ee53d852b0942 0x31263f08cd11545 0x13dc4758ccf1545 0x1e5a53dca7b1892))) (q (q (w 0x291652287890826 0x3e45db833110a5 0x2b2e07e8aca9547 0x2ede27b82650299) (w 0x220a624c0471249 0x14bc2738c4f882a 0x139c5eb4cd58a56 0x339c05487a097af)) (q (w 0x11ec2654d0b88f2 0x2b4448f8b290dea 0x2b2e2748aca88f7 0x20ba4fcc9f91189) (w 0x20a4412883517ba 0x2c3455f8af09a1b 0x104c3ba8b0c9a3f 0x348e27388ae8eeb))))) (q (q (q (q (w 0x349e3ce84e70f19 0x22ba652cca51005 0x1aea694c7dd01fa 0x21da278c4f509e2) (w 0x13d61a388711492 0x114223dc10d08f5 0x15243054d2b84ae 0x2c44214d2d8a9a)) (q (w 0xf4c3954d2f912a 0x1332395c61b0c3e 0x2c945fa89e1079a 0xe40a54d3189ca) (w 0x34d601180709a67 0x20ea69bc92f10a5 0x2540744d39821a 0x2ce32580b29a77))) (q (q (w 0x44a228c26108a1 0x21c089c62d0c9e 0x193e1f480728c97 0x132a491c4111245) (w 0x157a595c4cd1656 0x9bc183455f86ca 0x224425084ea9a7b 0xc8c63c44eb911e)) (q (w 0x16944464d3f864a 0x21c449e4d419116 0x24f26a1c8a7101e 0x24f640b88bf10f2) (w 0x351646f84e71159 0x137216bc65d05ad 0x34945a744dd89c2 0x10ac516465d84ae)))) (q (q (q (w 0x42c1da84ce9a8f 0x352e0bc87ca9a93 0x21844328c7f10d1 0x5e40bf877a9a9b) (w 0x331666288029a9f 0x1dde6a787770ef9 0x1b8c0c8803519bd 0x1de41288c8c9a9f)) (q (w 0x1e7a6a8c17f02fa 0x1f0a6a9c17d02f2 0x354e6a987a10306 0x23426aac8c10375) (w 0x12cc4484d5786ca 0x4344344d598f5a 0x22a40dd4d5b9166 0x1e6c25987789abb))) (q (q (w 0x14ac2968d59082a 0x35863c881ba9abf 0x33cc3cf81870ef5 0x1f0425988ea99e7) (w 0x324e64987a89ac7 0x224a6b2c4f70fc1 0x333a6b3c7cf09ee 0x35a6297852b09ce)) (q (w 0x35ae47284f70fb9 0x35b66af84e71ac5 0x35be3e084a31149 0x23aa6b8c2511aa9) (w 0x35b46b44d659aca 0x356420989029ad3 0x1e826b6c52b0a5a 0x1de26b9c17f030e))))))) (q (q (q (q (q (q (w 0x35d66b9877d02fa 0x2e4a6bbcd411125 0x60c3e74d7989ce 0x139c3e04d7b8f5a) (w 0x35f669381870f62 0x35fe3dd81830fb9 0x203c45782651161 0x21c445987d3116a)) (q (w 0x223464c88889b03 0x360e3d688910f12 0x36164498d410c41 0x5140a584730135) (w 0x66412883409b0f 0x362e1938c6c9b13 0x182a523c3c3148d 0x1dc44838b310b7a))) (q (q (w 0xca41938d5c9b1b 0x117e22f85f89b1f 0x2d6a2fcc53d1855 0xeac59d4b5b891e) (w 0x364620989328757 0x349c45a8c9119a9 0x362266acd5f1ad2 0x43445a4d5f8652)) (q (w 0xda424a4d6990d6 0xddc1b785db1b13 0x30d26c9c55715f2 0x139c42d4d9580a2) (w 0x16145a54d9790d6 0xb6466545858362 0x239456788e09697 0xddc1b78d889997)))) (q (q (q (w 0x36661cd84069b13 0x36226cdc01119c5 0x15442b34d898aae 0x332e66588e29b3b) (w 0x367e19081990681 0x28926d0c3770929 0x368e2b88a25924e 0x21844328c990f09)) (q (w 0x327c42d4da590d2 0x249c3098bc6993f 0x104c2b889291726 0x266c6c68526978f) (w 0x106c22f4d8d923e 0x2b44494874d0832 0x117e2b889271266 0x157660a853f0ab9))) (q (q (w 0x307a60ac2410681 0x1e743ca87970b4a 0x236457a8c329b4f 0x16945984da991c2) (w 0x174c00882bc9b57 0xc841a08d5f091e 0x36b66d38792891f 0x301a6d7c7d70375)) (q (w 0x301e1aa83c116be 0x36c619081970681 0x238a6d9c939151d 0x33423d7c79b0f5e) (w 0x227a667cccf09ee 0x1f726dac7bb0946 0x22ba6dbc77b083e 0x101c5224db9950a))))) (q (q (q (q (w 0x32bc44e4dbb8816 0x1ea42518858995f 0x1e7c25187d09b7b 0x35fc5c98d7a9b7f) (w 0x36943d44d7b95a2 0x33c667888689b4b 0x21a43e585e70df1 0x6c3d4886b10ce)) (q (w 0x16ea645c01b1916 0x67c143422f845e 0x16ee1518d0a850f 0xbd2685c2531ae1) (w 0x6c17b42f58036 0xbce00d82f285ef 0x199a199c01b0665 0x6c39646678036))) (q (q (w 0x35c645c89c48e5b 0x1a9228cc5191871 0x142c3c546a58a2a 0x145e28b8d488f17) (w 0x2c620bbc33102ed 0x142c39a4b198a1e 0x2cde0d08b368e6b 0xbaa37cc1830df1)) (q (w 0x152c2da42eb830e 0x19960d286648b6b 0x341a28dc51b0ed5 0x152c2db476b84e2) (w 0x2c5e1988b168b6f 0x2f4a17dc01b05f5 0x143429445118a22 0x2abe0d18aae8a53)))) (q (q (q (w 0x1a62565c50b1595 0x142c37346998036 0x2f4e28a8c548dcf 0x29ea28ec51d1081) (w 0x6c5ec450d8a1a 0x29ee4538d809083 0x17722c5c50b0b15 0x6444c84bd98a7a)) (q (w 0x31560c68b0e9873 0x3412311c6231a9d 0x6c60c4d058662 0x248e28789229833) (w 0x31ca5b4c33116d1 0x15343324c738a2a 0x142e2858bd68ccb 0x2caa565c1791595))) (q (q (w 0x143c1b045158a2a 0x13ae275889286c3 0x2342287c41507f1 0x2faa595c8e31b52) (w 0x287c225846506aa 0x2fae08f8b7697af 0x1d665c7800f0eb1 0x1ea2683c57112c1)) (q (w 0x82a6a4c785030e 0x31465f4d4f843e 0x278439f8b46818b 0x30de61b87f8968f) (w 0x33b2289c40b0a25 0xba265fca25159e 0x31b26c0c31f063a 0xa3a6d4c31f063a)))))) (q (q (q (q (q (w 0xc9c1a04dc18642 0x2841b288aa9b87 0x28e44144dc58906 0x30ec45c4a39936a) (w 0x271c46688c51182 0x2a0445e82571502 0x30ee0e88ce2919b 0x21944308d070f09)) (q (w 0x128442c4d078036 0x169429a86289b8f 0x1a1600086848c53 0x32fe5128cbf0455) (w 0x216c1b28c2d10ad 0x1d344da80a10906 0x33ec25385e71232 0x21ac433886510c2))) (q (q (w 0x150443487a910b2 0xc7c103820890b3 0x2a1e5438cde99f7 0x229265fccbf1995) (w 0x1b4415e48a58942 0x1b46397825711fa 0x76c0188285166d 0x163c2c8861d0c1a)) (q (w 0x281c4e189070ab6 0x1cbc398873311fa 0x169429a85e70b8a 0x20bc41a88310ae2) (w 0x20cc41588371072 0x14fc1ee8cc68e63 0x15c467f473384e2 0x332e6aa8a3b0c1a)))) (q (q (q (w 0x307a5b7c35d16dd 0x15c42d28a230da2 0x218c43085e70a6a 0x6c435886710ca) (w 0xe1436083668da3 0xf14624807d0ab6 0x23443cb88650a6a 0x2a44470887911b2)) (q (w 0x349a360cb290ee2 0x7a46cd4a23883e 0x7a65f78a5d1b12 0x312616d824b07ed) (w 0x20043fc81cb1251 0x7dc1794d898ffa 0x83411c4d9b861a 0x272c25082e8841b))) (q (q (w 0x238c250889e9b93 0x371e6e388689b97 0x341e120824f1a0d 0x13a458689a318e5) (w 0x6f45204dcd8206 0x1e0463384bc9b9f 0x1abc3ab841f1336 0x20d42b885e70c16)) (q (w 0x280441b882f1066 0x2e8a25ec1751072 0x5d45b386af09ee 0x12cc13287369747) (w 0x66c3e387a509ee 0x2e8c20f87810332 0x20c42b885e70b4a 0x208c4178833106a))))) (q (q (q (q (w 0x20dc04c882b100a 0x23e26e8c1751072 0x1e942ce80bf040a 0x1abc5d184b30b46) (w 0x20cc416833d02ea 0x209426b8780840b 0x8142058413083e 0x20cc41a85710bce)) (q (w 0x12f46e88837105e 0x276a102c8390a82 0x25c431b87c704ca 0x20144158175031a) (w 0x1da225ec8331046 0x7542b5476989ee 0x1abc605856f06ba 0x65c3c087a5083e))) (q (q (w 0x1f9c3b487c70332 0x20cc41a85e7097a 0x26441588051046 0x20e40e08a01106e) (w 0x2b8225ec20502ea 0x12f419e88f9818e 0x81619e8c29040a 0x149c68685131051)) (q (w 0x26d441a897117d6 0x144e0bf8abc897b 0x2cda3b4c1790ed1 0x1644018827f03b2) (w 0x282430e85d50ab6 0x1cc441885a50a6a 0x281c47e85711056 0x1d3c4e1874d1432)))) (q (q (q (w 0x20d42f3882f1232 0x20a2398c833106e 0x138427388251706 0x1abc295840b0826) (w 0xb745ad8db08e9f 0x1d3c47ec17d0f4a 0x1e043b487c70e62 0x266c25e87e70a26)) (q (w 0x15c448c874d0eae 0x70410282e7105e 0x2014416882b1402 0x179c04c88331046) (w 0x12f641c8837106a 0x10cc50c8b4717d1 0x20a438686fb0dfa 0x18dc5f586670a4e))) (q (q (w 0x20e4151815112e2 0x26441a88330382 0xb1460a46378aae 0x5fc20f89170d02) (w 0x123c16d8c408ccf 0x20c42d286670f02 0xc842f3882d0a86 0x20cc41a87690f8e)) (q (w 0x26441588051046 0x10ac5d64919906e 0x10ae05382d10902 0x26d42158c1d0f49) (w 0x245c35786fb058a 0x5fc20f85130cce 0x179c4198823100a 0x29c08e8a388857)))))))) (q (q (q (q (q (q (w 0x183c3d28bdf0e9a 0x123c16282dd19b6 0xc8448c842b0f02 0x18dc3f387690f8e) (w 0x20cc41a85e7097a 0x20ac41688051046 0x70450088370132 0x312053c2051072)) (q (w 0x23f43c0442b875a 0x1f1c4cd85130e9e 0x182c39887690eae 0x2014416882b05ce) (w 0x20d42f380991046 0x20dc419882f0ae2 0x2fc16e8992891f 0x123c24c84b30f4a))) (q (q (w 0x20dc04c842b0fce 0x2fe05382051072 0x1384273875d1051 0x1d340be80b71432) (w 0xb1416e860f0f4a 0x1da43e3832111f2 0x20cc41188051056 0x1f9c41c88350bce)) (q (w 0x300a05bc0990856 0x2fc41b80b70932 0x30a2053c205014e 0x2fea05bc7330ed6) (w 0x6b468c86b90832 0x18442f885f30af6 0x1d7c3d28a7d0c1e 0xb1416e89071336)))) (q (q (q (w 0xd043918727140e 0x83c0fb821f0b22 0x2e442d2895d0a66 0xf744188a87198e) (w 0x20cc05b85f90b0a 0x20dc41588051046 0x9c410288391402 0x2dc05340bf814e)) (q (w 0x31c0ea8ab2816f 0x29c05f80b703ab 0x2de1298340814f 0x337a05fc35d0ec1) (w 0x12846c440a7814e 0x81640087ff146a 0x83e19f833d1415 0xaf454088cd1191))) (q (q (w 0x73c12082490496 0x8a41a0421f89a6 0x83c10f8cfb040e 0x29c4ad80a70a82) (w 0x273c3148cca841f 0xba46aa8cb519fe 0xae40fb820118da 0xcec16d8335146e)) (q (w 0x29c10782c505b2 0xcd42ae8b4a841f 0x83e10782711852 0xaf41fb826b1389) (w 0x80415c421f83a2 0x87c19d833512fa 0x29c10785cb0a9e 0x6c3688868841f))))) (q (q (q (q (w 0x12842898dac843f 0x23742d287ae84d7 0x79410242b991d6 0x18e459582b904d6) (w 0x2c9459f899b0e7e 0x93c120821f123e 0x7960e0820f014e 0xb660be8d730ef1)) (q (w 0x2ce46dd801b1266 0x81405d801310b2 0x79411482330182 0x150410780a7049e) (w 0xae20f2c2570382 0x1cfc31c8b2b04d6 0x247c5928b3f1336 0x5c41048205043e))) (q (q (w 0x90416082350462 0x29c1278249067e 0x95c0f28541041e 0x36ec49941e58382) (w 0x120c3cb835d02fe 0x266c37584a104d6 0x9ae59f8639123e 0x81215cc2b911c5)) (q (w 0x18e415c826b0182 0x8c4104821f167e 0xafc15e809f046a 0x92412081c103ca) (w 0x150410780a7049e 0x32f456d8d8883cb 0x15c45358da6840b 0x235c6d988ce84d7)))) (q (q (q (w 0xae615c833584d6 0x2cfc39f86391656 0xb0219ec21f164a 0xcf41148231018e) (w 0xb062a0824104ae 0x68c31c82b90d81 0x82410f833d167e 0x81416c81bd0462)) (q (w 0xafc1ef82bd013e 0x79423c80c50582 0xcfc120820f0a82 0x316053824f0492) (w 0x340c3c8863914d5 0xba46aa81bb0ae2 0x9041368c6f1ae2 0x1c4c125824f0492))) (q (q (w 0x282c06280a7041e 0x317c57a40c5814e 0x1c0431c86af1966 0x25843cd41e58a5e) (w 0x241c27581e511c6 0x15bc1cd84050dfe 0x27940498dbb0a5e 0x4c6ba8b390382)) (q (w 0x9dc60e8bd5018e 0x93c1208c49041e 0x153c4e2826d0a86 0x172c15e83f712ea) (w 0x31606280a703a2 0x24ca063c4130a31 0x79600d8d751672 0x79424a84991265)))))) (q (q (q (q (q (w 0x1646ba800f09a6 0x369400d805d148a 0xcec0e7823d009e 0xb74162820f014e) (w 0x2ce448a41e5818a 0x27942ed856f16ea 0x3c1618d75148a 0x134c027805900ba)) (q (w 0x150c11e82dd058a 0x74411c897d0406 0x29c0f28c3b0676 0x2372102c0c505b6) (w 0x23ac4718869066e 0x25f40fb8203040a 0x74461d82390a66 0xcec10780a703ca))) (q (q (w 0x8f2062c0c505b6 0x1d20f2c4d31802 0x2e1203ac0790276 0x2e1209dc81510ee) (w 0x14c5804205850a 0x139c38e8baa841f 0x172420d89a8843f 0x23cc47a8929183e)) (q (w 0x2a44493872f0ae2 0x104c35242318ee2 0xae627486e684ef 0x136c21384e11665) (w 0x12440e042bd89be 0x51215fc4990942 0x6942ec42c1832a 0x8a411d42c38346)))) (q (q (q (w 0xb6e627878c85b3 0x140a16ec535077d 0xf3420e433d9256 0x17cc2f885270e1e) (w 0x24fc51286fb13c2 0xf762738927164a 0x262a1efc4371a8d 0x36741b443f7839e)) (q (w 0x10762138a3e86d3 0x3062215c5bb1305 0x24145af448f928a 0x4ea25ec92b1676) (w 0x30c5bf413b8b4a 0x1576006856a89d7 0x294a253c4a70f59 0x29cc4764585816a))) (q (q (w 0x34604780d08b77 0x164a2e5c37917e5 0x30c60845f98b4a 0x18de02d81728c53) (w 0xa5c04e46678186 0x22d204ec0eb01e2 0x1abe46f889318e6 0x1252360cdb91159)) (q (w 0x132a368c00f0016 0x1e72373c165021a 0xbbc5424713808e 0x1bd43af859318e6) (w 0x340c48f89270e4a 0x1c760b285a50036 0x1c8e45789ad0ff9 0x59400d8d2b165d))))) (q (q (q (w 0x1c844e989f68e63 0x140a399cb25084e 0x2b5a3a7c34f06a2 0x594173801b0e66) (w 0x14f41f3833c8e67 0x2674377433d973e 0xbea3aec165082a 0x1aec044867903fe)) (q (w 0x24843734679887a 0x12a421e86e68ed3 0x34c44f080ab0712 0x2c9457680cd125e) (w 0x1dae0b2810d0036 0x1cc238ec3af0e39 0x18a23c8c3130206 0x26141a04629831a))) (q (q (w 0x5d40bf8789049e 0xb9c23c883f0ed6 0x7445fe476b910a 0x337c0fb876b04da) (w 0x1784299853f066e 0x1fbc37384270bba 0x2cc418685e50c52 0x223444588911b0a)) (w 0xb9c2e688871a82 0x6c59289c313c2 0x1d182ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(13,516155),(16,7969898751338826875028),(25,12215115830),(26,102816552321087),(31,97317450596494),(49,3167086949730206889318536343312767618132377617),(58,62871116281940435107168392),(62,15089733922307694649371),(69,279807093823638639888784769041),(73,8671010157771131052174),(76,11677712446),(78,65289816399338940839149704),(80,12618090910408166268950),(83,12282347614),(89,14462634693044667080722),(91,846777896358117521),(95,13208765039629923311714),(98,1499230),(99,12322934004626561294350),(102,4612095889978104741919),(104,693273020434118520415205924886),(110,537328847096122237376208683148),(123,15089733908563597959195),(124,100066162352191),(137,163425615864568328805763137546),(138,222849156487367541195838472202),(139,222849156487367542295350099978),(150,703177750965524787600633831443),(152,990912328102273181),(157,579393721486876025016562384936),(160,14832607381),(166,12987016785231180177425),(169,12618090910408166268998),(171,8634058129426230091926),(178,95),(181,13577348635934461657136),(187,86441664338046867269173273),(192,3394592766715301666838),(197,133055538471123),(199,10671562897),(206,96768768688297),(214,14905419600110310195234),(224,1753174),(225,161635054714919),(226,103916399476766),(229,10603716638),(232,330793344947561746146808630664089163120699),(234,1094501717473976503),(242,972895728824606886),(244,127008761372879),(245,8375664084311025746090),(254,2435231450700189941770),(255,1342130966025822218),(258,20771479616320841815933116225465679906),(260,129207784276138),(262,8633913992795529773222),(263,788217356233130129),(270,100066296061983),(271,37783211930970660983504928),(274,1040418382992457758),(276,129207784317098),(277,1089997561312190569),(279,1941645),(280,2535600816101920721799137997488168),(298,14351864159359312584731),(306,3936251688831021646868733900778557884997058589),(307,14942272563556993196059),(308,34456821090472030252523530),(309,111229809129357254522101808),(315,12322934006825852985414),(320,986403780672577695),(323,1819518574713471015),(325,102816485294234),(327,986391685037899933),(330,102816753819818),(333,1053968764226060393),(334,16443408573),(335,96218677321873),(339,3468402267056396288026),(343,874016801191291753827765051447),(348,34759975017706602023329814),(349,309521584070549423609587621913),(350,542278793642907660631004151830),(351,115458788237401),(352,56825306493165181198278796),(353,203417369329699),(361,164713282643592123120496281013406914592793),(363,297135834677144667480610062360),(364,1058470168991449230),(365,981897978128842833),(366,109412029908202684592807978),(367,13960339658),(372,98967590600824),(373,36573843321928873058443281),(377,1414163272303001642),(378,1414163272303001626),(379,1414163272302936090),(380,3357703783264471457818),(381,423370803921633306),(406,1058472918575866025),(407,125357010673832),(409,219906553856030),(410,111229809516679467396636720),(411,37783101309056862575353898),(412,103916399673407),(414,8966176092743700005070),(422,127006881423459),(432,555396320233986056471557229193251877568522),(435,1468220762757857351),(436,127008761389254),(437,37782916756028488824365081),(438,103916332564659),(439,125908511481958),(442,1058448728514674833),(451,981884784928833599),(456,819754100107386934),(457,1094495120404390089),(459,128108541436054),(461,15638077608),(462,1094503917571219657),(469,133605831155922),(470,118209916428351),(473,1094498968896454834),(475,12175256455500821782538),(476,12175328513094859710474),(477,12175328519691929477130),(479,13355924648408021327914),(482,34760565381074805980643366),(491,126034501605920164077453324),(494,1393961288689470898127519739227090081989017626),(495,2332724718724998253256492586385418),(507,1053956124741918895),(511,8966144560948835467414),(512,517249969341432039186687935647780430217282),(519,13577366650333038239821),(526,13651540942794041221170),(529,114363102445713),(532,27808540869951695685419030),(533,7896026205551489114135),(536,247615514129579598823826194466),(541,12470404365078758055954),(542,282280555275775397087943393298),(543,12470512453668838203410),(552,4243174508307478405146),(556,96768768655505),(559,168800160878696225129110026918248694923296),(560,1058449279075868826),(563,63145347823023719496319548222385512474),(567,977391082450165909),(568,16443482301),(570,102816283861146),(571,129207985979598),(573,232760536037201896823593369631),(583,13909362977973501091862),(595,7600743172038122463310),(606,8966176091094768132296),(617,11812593815),(619,118211460325521),(622,986403780672307293),(629,118208238706833),(632,15052993575241854238749),(634,8634058061797673951294),(638,2515266406971510306941989988876316),(640,1026942225773822109),(642,14832844956),(643,100949254004974105169363023),(645,563013731203137596),(646,12987435655186334015520),(647,12322848423038628798478),(648,27808245609429035710103574),(649,12987016786332369543185),(650,7017998479299053705295269300813850),(651,12765628834200420605963),(652,12322888959833724805134),(653,26296202859679909463449614),(654,2914864804417272758289),(660,284754017687187878264692801561),(664,26599578125317124093378585),(667,194620672491619),(668,194621209362531),(669,194621209395299),(671,15705358563),(672,16242229475),(673,16242262243),(686,127558852591759),(687,13208332681419566997542),(689,15637995687),(690,128658095792295),(700,13208413748962376736809),(704,13282196222757367775272),(705,133048558034961),(706,113810192195737),(707,15638003880),(709,1032536902406527517464153514015),(710,2535548816574497813501294384840738),(715,37782916756028488824389661),(719,12416393279),(729,119861331804371),(730,277331515939597768003812868140),(731,307042076882487431396084695084),(732,8412701705241055862938),(733,601708682971479263127449272524),(736,1504313883555913742),(741,118761685901471),(745,69823878640316744065187990),(757,549957784193497929607120731413282958934050),(759,113811266068646),(763,13724918087124272185396),(764,13356005721448724906026),(765,921139219441970303187357958226),(766,851272699154243614),(767,16443654356),(768,16443654324),(769,16443408564),(785,100067236323391),(786,28991799358),(787,1751936541212688394),(789,1769950939722170378),(790,1787965338231652362),(791,14315123789751604543522),(792,1823994135250616330),(793,1842008533760098314),(794,15089887040847405711394),(795,113810125045910),(796,3481969),(797,3514655),(798,3547451),(799,96218408820878),(802,3547409),(803,32039412254177977467813903),(804,109413152407694),(805,205517995937372218446829543434),(806,3547417),(807,66800826302568819349110920),(808,1099011914909573335),(809,3547421),(810,3383583),(813,2744607),(814,67960412135434593772032554043584036886),(815,3547423),(816,14499591230488700059682),(817,14647165183078376472610),(818,37783396502000237560561704),(819,118211392823450),(820,14499591248083033849922),(821,16309330098),(824,3350823),(825,3186987),(828,85314611131242679148944088282620037756852794191724554),(832,34156139324219942154534929),(833,932333094467453073),(834,163425616602537183590800834570),(835,14630715485),(836,113813011087511),(837,819723859510845494),(838,3449143),(840,3547447),(841,725166411156275228),(842,3350841),(843,3121467),(844,423371354281426970),(845,36574175471424533738758161),(846,1026938926433427615),(847,1058470171944542317),(849,129205167055009),(850,12322906976431257542726),(852,128452353245149422426865676),(853,3187043),(854,10551929453568162258970),(855,104580717454789896468922394),(856,3039575),(857,3219787),(858,837753099548024890),(859,3318099),(860,14942313105852063088706),(861,15052993570294320398402),(862,3246982775430384402449),(864,114856586921469712085499964),(865,396364600662482975),(866,13688047119174080364604),(867,7896044177063005339680),(870,111225787617547597250273360),(871,963870386621178001),(872,14497276047),(874,12322934004626561294410),(875,3481935),(876,3514703),(877,3187027),(879,225331384312137681361747558431),(881,100067236364351),(883,12765561280206010277919),(884,134704604553426),(885,3514711),(886,2515308503280075497729613917339700),(887,86441110967250403264249873),(888,827009236169668783868652159055),(890,3514715),(891,127008761258150),(892,37783396497475194570645529),(897,4103505916690493054526937070523963172245274690),(898,1040450275608510671),(900,102266796490815),(903,1558314196654440474),(904,37783396492988639789695036),(905,648586521364127759),(906,118208171557006),(907,1058472916629209118),(909,297137346941367964621597106216),(910,37783101309053563839307835),(911,8670987648019868377263),(912,3416427),(913,856720399472327736800746004539),(914,3481963),(916,1058448728514674830),(917,517249969260297448407461202620828797698114),(918,11585118278274758623261),(920,73446855641988347275468826),(921,601693869829655232848685654058),(922,12987070839973459787793),(923,12987052814028199165977),(924,111225787617547597250011184),(926,3121523),(927,3416435),(928,118209245339802),(929,15385534868678362488858),(930,63169620981062118423085078),(933,1035923582008557624),(935,14832845001),(936,32039412254177977467813898),(937,1053945129088696474),(938,15053106169082238533698),(940,1089990971020722319),(941,37783101309054662612598832),(942,27808208715940888291000337),(944,13208413754460270772294),(945,129207784399023),(946,27716730939),(948,28413151371725998391779359),(950,3247018814125625311254),(951,247615514018881117783834509330),(952,28186492990),(953,3246987288378746650656),(954,4169432585602442068000),(955,86871888756769),(965,1558295504352665629),(968,8965680620359905665053),(1030,11585073225236054728730),(1056,777500098112323837167787278395),(1088,3468397757407911215133),(1099,164713282278461703394822068178980731805706),(1100,117570471175457090184601610),(1106,117656066662489),(1142,1094495120471548102),(1143,1504246261309063238),(1144,1504264403250921542),(1146,196819561537571),(1147,125359158403281),(1149,113813011112078),(1151,126454038577241),(1152,8486186887577791701081),(1153,10201464921),(1155,3449209),(1156,1000293334364073782189368819741),(1157,1094503917638443206),(1158,1026940026482163865),(1159,102816149790893),(1160,26599319789814406535397398),(1161,36574286111356581564579872),(1163,36574286111354382004453408),(1165,8486484160886587252763),(1166,2892063),(1167,28723363902),(1169,1585333595462557769),(1170,3468267126628559273998),(1171,27716730942),(1172,36574286196931022201487422),(1173,133605831188693),(1174,100067437584438),(1175,562999987106463776),(1176,4169450606598625550368),(1177,423386748853665824),(1178,247615514129579597174357114890),(1179,3394597274163891191830),(1180,126453501706321),(1181,86871082934302),(1182,33853022344527157685223464),(1183,4464634535077439062072),(1184,3481959),(1185,10201276503),(1187,1058466873409683663),(1188,8966176092744169619654),(1189,1094495670428688586),(1190,118761685909711),(1191,1026940026280878283),(1192,8412692695292820635790),(1193,2535581007247460636867287574519822),(1194,37783101309060161110409278),(1195,1026937277300465809),(1196,309521584070549424160954171448),(1199,119857237327965),(1201,544999332425220152),(1202,1058439931279917086),(1203,1860055371688263706),(1204,1630361895557636173),(1205,16443449524),(1206,10551947470165694996494),(1207,8523422700980246069390),(1209,127558852591791),(1211,1094498968695120022),(1212,14020088512500382261301),(1213,118211527385238),(1215,34156139369259239916372048),(1216,309521583996834513706021339174),(1218,102266998014131),(1219,100066162245695),(1220,8412692696942356586638),(1222,125356742115481),(1223,37783211930971210739318816),(1224,968361891486441614),(1226,932341340871843994),(1227,7969714099905478328377),(1228,36574286102342783025283097),(1229,3514721),(1231,128104850071694),(1232,3383643),(1233,2892123),(1234,3416379),(1235,3121499),(1236,2535600817311215543840439949131810),(1237,1040449725382910154),(1239,936862535235256395),(1240,2810167),(1241,3449175),(1242,3383639),(1243,111611974123661),(1244,2547999),(1245,102266258841655),(1246,2810191),(1247,117659958714422),(1248,2892119),(1249,3416445),(1250,125356406612143),(1251,16242221173),(1252,932341891634380959),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,986391133402873998),(1258,1062978718233223343),(1259,309519165923766793321067053073),(1260,1094504467595583658),(1262,3383631),(1263,2892111),(1264,3416411),(1265,2842967),(1267,117572279118532840689778698),(1268,8929260079443331440723),(1269,13208413754460270542886),(1270,8412701700842472407194),(1271,8633787858466026315806),(1272,120410617364555),(1273,8670996655768945770638),(1274,8634098642579275219111),(1275,1094498968359354550),(1276,15369650290),(1277,34760417753075723381891134),(1278,34760565381074806249078826),(1279,3394610785512663023642),(1281,118761685827751),(1282,14295900304),(1283,3383659),(1286,127007553347726),(1287,101717040799896),(1288,1058470169796755610),(1289,3449203),(1290,8634058125027915120782),(1291,8633787863964255625246),(1292,3383667),(1293,716158662750707862),(1294,968361341596418201),(1295,1053962723422486682),(1296,8634058125027579388063),(1297,981863891188031569),(1298,4464580491881910616120),(1299,121510465020114),(1300,102816753819802),(1301,8412710711340798935190),(1302,247613398103517356855681761290),(1303,1089956879851757596),(1304,6862832853051513225232),(1305,1693419988129865753),(1306,86869271273502),(1307,129205167063215),(1309,1089970077414260853),(1310,114363102060686),(1311,13651153631026661179442),(1312,1053944579131490446),(1313,121510196510876),(1314,13825605713),(1315,8670987648569691291822),(1316,3948017612972844769342),(1317,990912328639144095),(1318,30226318708691662164000839),(1319,127008760971415),(1320,87421510336535),(1321,113810192195734),(1322,1711436585663037469),(1323,1058466322848465038),(1324,124806650757288),(1325,1589837195895308344),(1326,1040455773166624934),(1327,13872496541113814548536),(1328,14020088509751536091181),(1329,118208238706830),(1330,96218408665131),(1331,96216797241383),(1332,1058448728581857422),(1334,1094498968963571890),(1335,8966135553749580988598),(1336,13651108582383788974135),(1338,1878064824006098994),(1339,103915594293390),(1340,96218677321870),(1341,874058815791048187406661124159),(1342,13872496541112807530521),(1343,6235720152578331345032),(1345,927808051544481870),(1346,14020088508102268911676),(1348,91819959640206),(1349,113810661957786),(1350,1094495120404332698),(1351,13577366650333239574576),(1352,3449191),(1353,1044962121573064870),(1354,14430126247),(1355,1026942225639637192),(1356,111829918476942290041921591),(1357,936862535503962271),(1358,981886984019689614),(1359,120410617782426),(1360,118211594543254),(1361,12215107647),(1362,11437499272096421175334),(1363,13872496542762007986201),(1364,1914089222441615402),(1365,932356186829086879),(1366,3122240455364105195389349438561857214248787978),(1367,247607957310063223078939590666),(1368,67962582269071984779177599206112215050),(1370,232760535631337505000222089233),(1371,102815948423322),(1372,109412145684622),(1373,15503999119),(1374,12987016786332369551377),(1375,3023201),(1376,1094495120471548054),(1377,1026938926232289433),(1378,16617114724944771795730637837180223498),(1379,1094498968963555482),(1380,1058466322915647686),(1381,3357703772269288071190),(1382,86441406115155582617075737),(1383,37783396492988639521259576),(1384,423388948413792288),(1385,104575551798932480008347677),(1386,127558852821031),(1387,562999986703908926),(1388,1044962122311000233),(1390,127007620407462),(1391,8634067138824709456076),(1393,986391685037965471),(1394,7505387856700126030729720984199195),(1395,8375664079363223412878),(1396,13356005721448725102666),(1397,1526756559844163594),(1398,28413114347620815381717014),(1399,423372453121941519),(1400,1657386792527921231),(1401,127558852591655),(1402,133049028092016),(1403,299615645461918801333137440793),(1404,1040449725517127830),(1405,12214255646),(1406,1053969871388991654),(1407,127007486197935),(1409,2435231453448969011210),(1410,936862535235526815),(1411,1544801199621603384),(1412,1099011914909311159),(1413,1657386792527913033),(1414,1585329197416046624),(1415,986376289995956366),(1416,986375740105826446),(1417,120960976576539),(1418,133604757151925),(1419,26296202859679909463449626),(1420,1585333594590093344),(1421,12987052815129656950809),(1422,127005405601934),(1423,12765561280205473407007),(1424,16617195862012035674647215643683856399),(1425,127008023134358),(1426,27918057534),(1427,4612109405175033364509),(1428,3468267126628559306774),(1429,13651680614313188261938),(1430,227808473316528056540720521230),(1432,4612208495364099768382),(1434,1855551773738893372),(1435,30225396254380090508771338),(1436,14362542169),(1437,133605831114962),(1438,28413151371729298268962848),(1439,28454928446),(1440,129205167054911),(1441,227808473537925018619830550550),(1442,6937128844260749150472459382349894),(1444,1094478076094881962),(1446,1058448728716075162),(1447,3468267139824309649430),(1448,36573474310481806752948246),(1449,14497276114),(1450,87421443293326),(1451,4169450606598021529670),(1452,27506014208585616442236954),(1454,6715425585332479049791),(1455,129207784677578),(1456,56523923687580202316316702),(1457,1053910488633172043),(1458,127007485984943),(1459,37783212016548400826384464),(1460,11437373169657520209951),(1461,1058470171944542412),(1462,127008761307311),(1463,118761684787223),(1464,1540278906819895321),(1465,4612231004014239809561),(1467,10738720922),(1468,102815075917981),(1469,819742004069523484),(1470,127008761045158),(1471,87971601760401),(1472,990912328102273183),(1474,2535581007851665260734022372622370),(1475,13577366650333239771215),(1476,120960976511003),(1477,118761685434451),(1478,103366643630131),(1479,14430126223),(1480,98967724851368),(1481,508957341333971006),(1482,972895731106177177),(1483,134704402981042),(1484,127008090284185),(1485,14020088509751939129436),(1486,113652604392412726822567977),(1488,1094504467595583690),(1490,118761684885575),(1491,8929206035155875692742),(1492,1666456664482406450),(1493,1711436585662898236),(1494,2535600816102142132265419658395682),(1495,12322848430735546228806),(1496,73450951463264433928257740),(1497,8296332500252484433236495423520786),(1498,6937420966373282454330931436748870),(1499,170161290366662387679477983088646499311633),(1500,96768768680081),(1501,87971601793169),(1502,940945655644502052921225642029),(1503,133605361385687),(1504,222108463186019),(1505,114852565094406983399596124),(1506,7708053499434445309184694555074570),(1507,309521583996816494360246476862),(1508,62871706699349633019265160),(1509,1053944579802652841),(1510,118211594469399),(1511,127008090284182),(1512,1089973926376063130),(1513,3357663246472329019406),(1515,8929278094399113904282),(1516,1099011915513651410),(1517,15503999151),(1518,103367400792108542938767439),(1520,1657393389933232205),(1521,118761684885527),(1522,851280396406726710),(1523,127005338452137),(1525,120409073909919),(1526,106391412666798571898257438),(1527,1044962122311327951),(1528,127008090284191),(1529,118761685827743),(1530,423388947876921376),(1531,96218408689806),(1532,3724368744495445259213762556098501381221564482),(1533,7708187196958688130282974318657616),(1535,6774859662702258768415708425093199),(1538,1585335794150318160),(1539,8929282601847367581901),(1540,8929070911221921120426),(1542,120406858768467),(1543,4280162592940142247998),(1545,87971601760283),(1547,37783101309060160976257103),(1548,11437499272096421175318),(1549,127007553347729),(1551,13577348635934797389872),(1552,56524034363536096271450254),(1553,391856603189739542),(1554,53199119357155448965939336),(1555,9003105606939157643476),(1557,133605830910135),(1558,8929282601847367581903),(1559,14020088505352482938909),(1560,932333094467485841),(1561,13651113095330943262770),(1562,1026938926433222798),(1563,8486430102296889712670),(1564,118208171548814),(1566,262473514573395310948597170186),(1567,114363102478481),(1569,14020088512500852293692),(1570,851283146125410358),(1571,113811198918822),(1573,8412701696994047139994),(1574,10551929453568162258958),(1576,11812593834),(1577,129207314809039),(1578,120407194837134),(1579,66498447071048940483936400),(1580,101716369547318),(1581,3948013103325701980174),(1582,1026942225639629000),(1583,13577312602188029493265),(1584,12617969311018801094687),(1585,62871706577752443885592712),(1586,7600896314770914394139),(1587,12987070829527897997341),(1588,1504264403250921486),(1589,1089968428347703312),(1590,1089970077414260850),(1591,837768498281513018),(1592,96218006151321),(1593,12765628834750780792858),(1594,837769597994262591),(1595,133055739748507),(1596,810742502202261534),(1597,1094503917571063974),(1598,1094503917638443174),(1599,13872496542763753201720),(1600,121510666354899),(1601,96217939001494),(1602,842269349196808334),(1603,990912328639144093),(1604,819743103312715800),(1605,8929061886978221924408),(1606,810742502202212376),(1607,85772108242972),(1608,119856968712281),(1609,102264782659642),(1610,15638143144),(1611,986406528444915871),(1612,36574175471425633317494801),(1613,23576488605835282576695306),(1614,6863008549519725232191),(1615,981886983817895994),(1616,309521584070553923360387235865),(1617,968370137890807953),(1618,119857371389982),(1619,118209245347999),(1620,113261912137782),(1621,986391685037899935),(1622,14631010397),(1623,1053959970750283865),(1624,1089984367642452046),(1626,1053941280395296874),(1627,7600878270131204579382),(1628,8486321992267675230262),(1629,1089954680358510679),(1630,86871619870750),(1631,73148498133946209327890488),(1632,66498484158208914712928410),(1633,65288783476248604570755208),(1634,86871888592929),(1635,133605830852786),(1636,34759975017706602023329818),(1638,13208386729564038815782),(1639,927827294809727057),(1640,927827294809628700),(1641,927840490828922958),(1642,106393515834328600525127712),(1643,96768767614991),(1644,224308023345251),(1646,1035941172315086919),(1647,12483674206),(1648,8486484121854260568154),(1649,127008760987814),(1650,96768767647783),(1651,963870386016215063),(1652,2454451367623817491130021256298518),(1653,247605237042488134778759692312),(1654,126452159619177),(1655,936862535235526801),(1656,6862873393145009618976),(1657,85772108693537),(1658,544755279439118145865691332752),(1659,711654509138894875),(1660,264157013802066686670622294039328351100254361189892121),(1662,12987052815129657344025),(1664,896335087443214807461178212459),(1665,28454928443),(1666,11437373169657520111647),(1667,4665414776035922782330507458240544),(1668,87971601793167),(1669,98967925956720),(1671,94911671576630870917136428),(1672,539805937133561809179447034001),(1673,927841589534507071),(1674,96768768680078),(1675,101166882226237),(1676,14942425704639981224002),(1677,1914089222441812010),(1678,109415461452999943349174379),(1679,4169450606598893985824),(1680,3383358),(1681,119855156953181),(1682,123617129618052973334986786),(1683,119856431865872),(1684,981870488190181403),(1686,206716307021912),(1687,8043744286519219970071),(1688,3468397755758845100058),(1689,66497856833787026402918545),(1690,53198971783200660266270860),(1691,6715024718779040317472),(1692,6863008500583537827867),(1693,55617266144289887205113992),(1694,1094478076094881946),(1695,6973711525362110013470),(1696,1053955570891857998),(1697,539769061058762446553242501160),(1698,128657491050589),(1700,837753103238774817),(1701,837755296490463263),(1702,13872987473606244515896),(1703,128654740144299),(1704,6641625096038660710431),(1705,86871888822305),(1707,1035889492785487943),(1708,113259898937422),(1709,981886981401468955),(1710,981883686357368922),(1711,101166680875153),(1712,810742502202146832),(1713,10201563225),(1714,10469965917),(1715,113260167405646),(1716,981886981669904411),(1717,10469900381),(1718,12987435652983955357728),(1719,117657945735257),(1720,1035926882221416550),(1722,86871620321313),(1723,128656685768782),(1724,4612194975218966061118),(1725,62265435778903226459029566),(1726,981868291314917409),(1727,85772108431393),(1728,103916399558776),(1729,69520835371025860387258424),(1731,56826155070416369027842188),(1733,8929075406574271570034),(1734,309521584107541994799046000702),(1735,981888633891168346),(1736,4169387547407145222176),(1737,8966158069548157657238),(1738,1026938926433222801),(1739,119859250438202),(1740,1049452525919731854),(1741,1414234198319259698),(1743,842274297200484497),(1744,1040450275608486038),(1745,36574175471425635465281592),(1747,111229809129357253850562576),(1748,1089975026223218802),(1749,37783212016547850399481918),(1751,810742502202245148),(1752,842274297200484505),(1754,117657945636953),(1755,85771571306524),(1758,963872585039945786),(1759,963856092365529116),(1760,120409073991837),(1761,828761849050955933),(1762,6937153602757642903437406078885910),(1763,117660227149882),(1764,963869287847886937),(1765,14362214489),(1766,34156102417216048789192733),(1767,1053944579131293735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc43dd809f16a1 0x109c3998b950922 0x292463988e3109a 0x2c944f083af0e3a) (w 0x1bc2136c1650036 0x33f43dc8c390172 0x9b446c88dd0826 0x247c4cd86d9018a)) (q (w 0x1c8a136c1650036 0xc4433c45dd8e3a 0x162c25483b1074a 0x248c0868b1f0dce) (w 0x236446e87fb1726 0x13d413685dd1176 0x18f44f0899b03a2 0x11e43128b25123e))) (q (q (w 0x14140b2801b0b9a 0x18144aa41d189c2 0x5942098b931b56 0x22bc45988ad04db) (w 0x6c27081d11106 0x3d40c68b7683a3 0x27845a984270996 0x13d60b2801b164a)) (q (w 0x2f1c49184a90edd 0x1fd43fc87ef0fca 0x132408784f50ffa 0x2d4c21386e70996) (w 0x2c944f0850509c2 0x74419e891f1336 0x35b227ac1650036 0x5943f787ad02fa)))) (q (q (q (w 0x12ac258876e8c53 0x43c5ff80b90f7e 0x132c264880101ea 0x206c5a984270dce) (w 0x2e4c0b28891118e 0x13d444888e30826 0x2c9448f89e10db2 0x13d60b2801b09c2)) (q (w 0x2e1430f82850c19 0x14ec2ad81d91352 0x172425489cd0d56 0x104c5e38af11246) (w 0x1cbc3a68a91081e 0x249c3b889c31336 0x17342708b25123e 0x229c43885890036))) (q (q (w 0x22ac2b88883101e 0x22cc45781d1067a 0xd320e8c16509ea 0x1a942c78b8706ba) (w 0x1d9c4ee8a070c72 0x2a142d284130ebe 0x269c63941d9875e 0x26942c5434d950a)) (q (w 0x19e650b87fc89eb 0x132c07a86d102dd 0x13840c68b2513c2 0x200a378c1650036) (w 0x2d4c21386f10ed2 0x22d400d84e10a0a 0x2e3a0e8c16503a2 0x1bc60b28b250e86))))) (q (q (q (q (w 0x266c3c684150a4d 0x1bc4441891f009a 0x30e405c816d01ea 0x1c760b281970de3) (w 0x1aec2f088990cb9 0xed4213841b139a 0x1b9c29385e50be2 0x266c1888d8d163e)) (q (w 0x247c398888d13c2 0x1fbc41f810d164a 0x21b440588911116 0x31428183cb110a) (w 0x1d3c23584bf0e3a 0x6c0e884990a0a 0x236232ec16509c2 0x2c945c989e10bba))) (q (q (w 0x1c7432e81650036 0x14143a7846b097e 0x138400d81d10932 0x220c5c988ae8bbb) (w 0x6c27085dd0cbb 0x22ba2eec1d10932 0x1bc2373c8830826 0x8c444646f182ca)) (q (w 0xb1416683410482 0x1cc4186831107ba 0x434405886d0036 0x1fbc444883f02ca) (w 0x225c0b142319122 0xc441d883f107ba 0x4342c58b1f061e 0x205c43c88d1109a)))) (q (q (q (w 0x2e4c3fe88e3117e 0x2c944f089a50462 0x247c4cd85270c76 0x1bc432e81650036) (w 0x6c25f80c5032e 0x177419e81650932 0x74423585050e9e 0xebc574423189c2)) (q (w 0x13845c988e487bb 0x8c444984990036 0xdcc56141d183a2 0x237458d87b88463) (w 0x59448f8a491336 0x1fbc20987fc8b17 0x9cc4c28cc28bbb 0x2c241388b968cbb))) (q (q (w 0x1bc60b28cde84e3 0x1c7613782010375 0x192a391c4151569 0xfe42648c73004e) (w 0x14b437d89dd1342 0x192e0b283af082a 0xc1a391c1650e45 0x116238ec3090e3a)) (q (w 0x12a421e445983a6 0x1cce08c8a1c8e63 0x2e1a3a1c18d16f1 0x266c397875f17f6) (w 0x104c2d28727140e 0xdf44b9472782ca 0x222c6a085908ecf 0x74c2b647699126)))))) (q (q (q (q (q (w 0x2623d7c37d0ed7 0x14cc3d747e782ca 0xebc3938ae910b3 0x218c435886510d2) (w 0x2e3a44bc4e110ae 0xd0409983070bb6 0x161c125899f03e2 0xdf40e987af0ad6)) (q (w 0x262099c8970642 0x225e3a180998dc6 0x59437881d50131 0x1d3c09986f10e86) (w 0x3142099c1d10a0a 0x161c2c8824b03ee 0x74c3d78afd0a66 0x16943a787271052))) (q (q (w 0x22d445688af1166 0x4ce27081331106 0x2e1a0eac17f0e45 0x15c426486f30c72) (w 0x21944348861075e 0x138442b886310d6 0x4643a046f382ca 0x23361718db08e47)) (q (w 0x361c31481750b15 0x1c7413789c5119a 0x1bec26580f5060e 0x2a8c592892713c2) (w 0x594190853f1856 0x162c13880988b17 0x140c1ab83e90e86 0x14140e884e10de6)))) (q (q (q (w 0x14fc4958b3b084e 0xe1a04cc1650266 0x32442f287331612 0x9b42098c1716ce) (w 0x22cc45585a50ae2 0x22d442d88ad115e 0x74427080991106 0x266099853f0a0a)) (q (w 0x1e1434d8c710f51 0x4ce432818d1946 0x19a42d8867d048d 0x103c2e185c90af2) (w 0x1cbc54884a9095e 0x249c3b88b9302fe 0x4cc3f580f9019a 0x21ac42a885d1076))) (q (q (w 0x59443285710826 0x12f44308533018a 0x1414270874f067a 0x21a442b885f0132) (w 0x59466f816503a2 0xf9c1ed89d481f3 0x9c62328a268267 0x3e404c81330a06)) (q (w 0x3e444b8504867b 0xcf40538165067a 0x4cc41440f982ca 0x216c04c82710a06) (w 0x24f204cc0f903a2 0x5946c140f98952 0x7460b282a68267 0x310a138ccb11121))))) (q (q (q (q (w 0x244a153c2f50d2e 0x5940ae433d82ca 0x5860b2816082bb 0x14ba1c3c16508fd) (w 0x59429543e782ca 0x57e0b2815e87d3 0x13320b1c16502c5 0x594265440f82ca)) (q (w 0x12f60b284c888ff 0x149a264c1650a59 0x59424144cb82ca 0x12160b284848907) (w 0x133a240c1650901 0x5941fc44cd82ca 0xfee0b283fa87f3 0x24921fec16507f9))) (q (q (w 0x59456844cf82ca 0x14160b28abc8a07 0x2bda293c165159d 0x5945a7452b82ca) (w 0x14be0b2897e8a5b 0x18922c5c165127d 0x5943b8462582ca 0x1a5e0b28b248c53)) (q (w 0x2cfa379c165123d 0x5945d9474f82ca 0xbee0b282fa8ee3 0x2ca244bc1651769) (w 0x5945d748f382ca 0x23f60b28b4491f3 0x1d92482c16517f1 0x594340476582ca)))) (q (q (q (w 0x244e0b289328d03 0x255248ac16515a5 0x5941e2491982ca 0x247e0b28c0e878b) (w 0x326248bc165122d 0x5945fa492182ca 0x249e0b28928924b 0x2fb20bbc16502ed)) (q (w 0x594598492982ca 0x1c460b287109267 0x340a49fc16519f9 0x59419b494582ca) (w 0x119e0b28466866f 0x2fea3adc1650eb5 0x594440495582ca 0x256e0b289fc9103))) (q (q (w 0x2bba23dc16508f5 0x594698495d82ca 0x1a660b2869892c3 0x11424b8c1651ad9) (w 0x59422f445182ca 0x25d60b28cbe88bf 0x36aa4bec1651b45 0x5945e3497f82ca)) (q (w 0x262e0b28dc49307 0x319a287c1650a1d 0x59466a499382ca 0x269e0b28a24933b) (w 0x35ea4d6c165164d 0x59406249d382ca 0x87e0b2821e818b 0x36424c7c165131d))))))) (q (q (q (q (q (q (w 0x59405349db82ca 0x27960b28aec814f 0x144a15ec1650579 0x59459e451382ca) (w 0x5960b28d0693fb 0x120a500c6f50de5 0x10ac3f44a098dd6 0xd94242442b99ce)) (q (w 0x285e1d184bc9417 0x1d6250ec04702c1 0x2dbc1fd47598016 0x12ac25886ba944b) (w 0x63453144ab80fa 0x1f7c58888b08963 0x20d2513c4f709ce 0x13942644a3980b2))) (q (q (w 0xbc3194a6b881a 0x29ce26483f90eaa 0x2a0622a80871459 0x132a543c9df0991) (w 0x2ad63798ab39336 0x289c4744abd8942 0x289e3de81870f32 0x24fc1d189670df5)) (q (w 0x234c60d840b0812 0x2e4c44782cf12fa 0x1ef447088e911ce 0x2c3c42780f51162) (w 0x6c25888a11976 0x12c60b7811910ce 0xc9c09c8a7f18d9 0x93c41a493f8652)))) (q (q (q (w 0x4c51384b092cf 0x1e640ba804d0182 0x12c605a87bd030e 0x1f7c0c180b50f79) (w 0x94c63644b18962 0x36404a80711abe 0xb8463640d781ae 0x94412980f3144f)) (q (w 0x1cc038814f11ee 0x223a53fc8c501ae 0x101c4748ac39af2 0xa8423685fe959f) (w 0x2b3c458811d04f2 0x31b417080f30932 0x874129806b11c2 0x4d401c893f0ffe))) (q (q (w 0xb8c51342798fbe 0xe413c83410543 0x14009893f14fe 0x1e643de800b0176) (w 0x85455742798fbe 0xbdc20786210056 0x26844e1816305ea 0x1bec37e865f0c7a)) (q (w 0x43427384cb0e0e 0x12ec23184d91162 0x102c07984990732 0x2f4427821d00f2) (w 0x21ec46180bb000a 0x31b447481d7013e 0xc34193813d0286 0xa846cf834110ce))))) (q (q (q (q (w 0x1f7c3ff89670072 0x31b41298d348177 0x35c0a28329064e 0x1bca05dc7df0176) (w 0x11b60b180d78c76 0x1e6413c800b0175 0x5f40bf81790f7a 0x2ee0ba84b10ffe)) (q (w 0xd6c4bd8abd1141 0x239c03d840b07c2 0x167c270847301c2 0xca46af814b028a) (w 0x9e646282510072 0x23842108ac31161 0x253c474835b13da 0x1ec00d84990732))) (q (q (w 0x2334011886701e2 0x25c04a8c6d04a6 0x12c613c82a1118a 0x3a40a280231b15) (w 0x12c613c82a10962 0x4f405bc0b718d9 0x31b225dc2a1012a 0x3a401180691b86)) (q (w 0x9e415084b10976 0x5fc0bc87990fbe 0x2ec0ba816d0ffe 0xd0403480e884f3) (w 0x2e4a034c139026a 0x1014053888f043a 0x19c03684e118ba 0xc9c1a0814f049e)))) (q (q (q (w 0x8c012849918da 0x238446280e901da 0x25405b40258542 0xa840348025026e) (w 0x1c40278834804b 0x23dc03d406781c2 0x102c55e406981d6 0x15c41a406d91ce)) (q (w 0x2e4c447806d00ee 0x39c24888a10942 0x53c2708c7700d2 0x167c47088e700ce) (w 0x94401c83291abe 0x120a012c8c5004a 0x943ef406786ba 0x5d40bf81790f32))) (q (q (w 0x5c2012c2790176 0x5d401287ff1472 0x2dfc3cc40258176 0x1ef40be81870ffe) (w 0x960ba80bb004a 0x1a5a036c06b029d 0x38c03d40779386 0x81c53c40a7828e)) (q (w 0xf9c4ef83fa816f 0x6440b640bb8826 0xe641ca8ac8826b 0x8764d1840e828f) (w 0x1d3421389b50901 0xa8650a840884f3 0x12c618a81e1166d 0x105426489df0a1d)))))) (q (q (q (q (q (w 0x14644de8bdc8977 0x231621984cc8bff 0x302249fc05f0fcd 0x242034967852a) (w 0x86c10a82f692f7 0xfe432d86ee937b 0x277e50986288cb7 0x13b43c84a158baa)) (q (w 0x289e05888f28f23 0x165251cca750d2d 0x121253ac1a1034a 0x29fe266816307ea) (w 0xfa2554caa90e9d 0x2c0754aaf89ce 0x7561d781d49587 0x3142564c3210611))) (q (q (w 0x1d3a567c2010492 0x348459a4ad18e4a 0x107c2644ad38b4a 0x2b8620983e695b7) (w 0x311a576c4e9081d 0x1b643794aef83a6 0x2aa61d78aa895ef 0x264a07bc0f702bd)) (q (w 0x139c4924a5b94b6 0x6c01a883a95fb 0x114c0158a2c9603 0x258448a8b1f0106) (w 0x1bcc31d815f0dea 0x140c1c480fb11e6 0xf341db4389924a 0x126c24f86ba876f)))) (q (q (q (w 0x196e023865a922b 0x9d2283caf70a0d 0x443944b09888e 0x27040504b11903e) (w 0x249258dc4a307ce 0x40c5764b2589ee 0x282650486f295db 0x6c4894b2786ca)) (q (w 0x24ce2f389329653 0x1014203839518b9 0xc5418b862e872b 0x29141d7865a880b) (w 0x196e3cb88d9111a 0x1652597c6eb0de5 0x34bc3f94ad195a2 0x21920a9c1530906))) (q (q (w 0x1f9a598c8af021a 0x31419c4b33969a 0x2cd62f385d48673 0x1e6a59ec26105f5) (w 0x306259fc779059e 0x21da4d8c4831362 0x2d161a283490b1e 0x120c2428453087d)) (q (w 0x2d2e19881ca968f 0x2f225a6c67703fd 0x27041f34b4f87b2 0xf0c47d4b518902) (w 0x3b41cf8a9691f7 0x104c29540ed81d2 0x247648e815c873f 0x1ea036c06f00d9))))) (q (q (q (q (w 0x31a4449406f8336 0x136c52184de952f 0x2d6e209875a9487 0x2d9e3fc817d0f6d) (w 0x1fbc3fe8b871005 0x30342404b6f8ff6 0x2dd631489b30a06 0x13225bcc2070b39)) (q (w 0x35c4b64b7f957e 0x284c19a8b2a81af 0xcd63a786290c72 0xfea23dc4e708f5) (w 0xe142e14b83882e 0x2d2c2364b958702 0x36f4298446d82a2 0x294c0ba81910f52))) (q (q (w 0x6c1bc80130382 0xf84521453186ba 0x2aac2988b81023e 0x17c62a8a9b0816) (w 0x2aac02f8ab88a63 0x128c0548482972f 0x2e7c1bc81c0973f 0x1ea426486fb136a)) (q (w 0x5d40c68191193e 0x2aac1ae801b172e 0x72c2988a9b0816 0x2e5e00a863e8a63) (w 0x14c401a8aab00be 0x134a298c1cb0546 0x2aae1518035067e 0x2e5e1518b970069)))) (q (q (q (w 0x47c5cb86a30541 0xa8c01a8aab02e6 0x6345294aab80be 0xf0c5458011024a) (w 0x352404981649517 0x31c40098a411b7a 0x21a40b880110d3a 0x6c42f805f067e)) (q (w 0x16944324093849e 0x132437d8a070b26 0x102c3e5886b09ee 0x294c5828175031a) (w 0x2a2c4318011002a 0x7dc11e83a30036 0x2aac02f80930476 0x2a3a049c1cb0a62))) (q (q (w 0x5964498d6716fe 0x59e0b381d30e51 0x2b3c669831d08c2 0x118600d8857065a) (w 0x90c62881f719f1 0x16945db85f30482 0x21b4442889302ca 0x24841f387cf1016)) (q (w 0x1eb41678917111a 0xa8c68981751122 0x4cc230888b1ab2 0x6345228891059e) (w 0x6443d681930f12 0x72c04982a31a26 0x20a41e18b808127 0x31f2099c4e109d2)))))))) (q (q (q (q (q (q (q (w 0x20d42b7890b002a 0x12cc1328a5b0e96 0x2b6c41c8837059e 0x208c40288330266) (w 0x5d431187a51056 0x6343e381930f02 0xa8c00d8821006a 0x2cdc0188ae88267)) (q (w 0x15f418b8cf90cca 0x6c2d2869b13ae 0x17cc2f384b314b6 0x1bec50382cf0df2) (w 0x201441984f70e6e 0x5d431187a51056 0x6343e381930f02 0xa8c00d8821006a))) (q (q (w 0x20dc41c81331062 0x24e0e58093104a 0x4ce04980c5103d 0x31404980330395) (w 0x5960628aa28127 0x2a8a049c09302a2 0xf64203446182a2 0x24c3f345318812)) (q (w 0x1be625083e88d37 0x1f9a39bc4a107cd 0x9e4553474b80ba 0x9e62ef85e50bc6) (w 0x208612982e30681 0x2082099c1330fcd 0x2cb404948218336 0xbae1758092904b)))) (q (q (q (w 0x24a118c34f0461 0x22c04944bb8976 0x254e4a980928117 0x27924ebcce90125) (w 0x5fc3ae49e58036 0x296e1a38a808ebb 0x54a07bc33101ed 0xd1c1ef415388f2)) (q (w 0xe2600d838887bf 0x2842118c3530461 0x139c0ec4353840e 0x7560ea864a83b3) (w 0x3452325c6ad0381 0x128446e4a1180ba 0x320a545c9931503 0x11c42f04aa7816a))) (q (q (w 0x286e08d8a1a88e3 0x2d940f6805d1b31 0x282a0f6c37b12e6 0xdf41b4437b8162) (w 0xc44530436997e2 0x13342e883be9417 0x1c4e389880294c3 0x244c6b78b251b7d)) (q (w 0x244c66785029557 0x35bc27387b0960b 0x11e41f384c90946 0x200c5b98800965b) (w 0x210a59bc7a10fe6 0x162a5b2c7b1014a 0x43442b4b73859e 0x31425bfc7ef1106))))) (q (q (q (q (w 0x32944924b818406 0x2d8c45a4b979546 0x2a5e44988e5152e 0x220c3c4817f0199) (w 0x9f413447898fde 0x162c480860c84d3 0x200213ec629120e 0xe22480c7f918fe)) (q (w 0x266c379438989d2 0x139c4494b6392e2 0x2ebe167839e9747 0x49c0a44bb39166) (w 0x2e8e5d18882976b 0x52a5dbc365070d 0x104c6bb4bc78076 0x1d425e4c5c90b8a))) (q (q (w 0x2041e6802f07de 0x120425e847f147e 0x10cc4da89a11432 0x24221e6c4a109ce) (w 0xb441694285850a 0x2eaa169c4ad096a 0x81625484af040a 0x1fe2256cd571119)) (q (w 0x60225ac8490162 0x2a43db41818152 0x1d465db84811092 0x12d2484c41310c9) (w 0x12041c38c61196e 0x212460f885097ab 0x2f5461b4bdf909a 0x10443aa4387870e)))) (q (q (q (w 0x20825eac3e907ce 0xc846a94be9838a 0x1ff44be880097db 0x5d41a08cbd058a) (w 0x11643fc8bed0396 0xb845b04bed849e 0xc7c63c4bf18682 0x93c5f48bf1063a)) (q (w 0x1de03b8a8497d3 0x2fb25f8c1d3047d 0x30925f4c17517d2 0x2fd60278bed803a) (w 0xfe25fccb790fcd 0x14d43b04bfb875e 0xa5c0754bfd86ca 0x34e44214bff81e2))) (q (q (w 0x1f8449387d89803 0xfb434d4c038fba 0x22545fe88aa8d37 0x156244ac8b3115a) (w 0x3143e44a4d949a 0x2a3404c4bfd859e 0x334427482da9817 0x334216dc5031226)) (q (w 0x1e7a607c18d0326 0x3fc5814bfd97fa 0x31cc2c98a8f0202 0x1c044d08a070c72) (w 0x29142d28b0d0df6 0x13dc1f687870f2e 0x1e1e3cb8dcd075e 0x4ac3c34b0382ea)))))) (q (q (q (q (q (w 0x1e1c54287968f0f 0x1bd44e18c7309da 0xd427686f30d2e 0x1e5a3c3c0c51606) (w 0x1e141898103069a 0x12421a6c4ed0f0e 0x1bda3c3c443096e 0x14f41b8839d1406)) (q (w 0x218c29a886086e3 0x1bde65c884a873b 0xa82581c4a11225 0x17c11f8c11802a) (w 0xff636c83fc982b 0x2e3a60ecb2f0909 0xc7469e4c29888e 0x2d2618e8b489857))) (q (q (w 0x2af254cc5e71531 0x34245874c3b89ce 0x28d44804c418236 0x226c39b88d49893) (w 0x26dc117859a9137 0xf841ed82de845f 0xfb4049874a85bf 0x1d2e0058a3c87b7)) (q (w 0x1f3a51ec0570d35 0x135c3e74c4f880e 0x1f7420584131b6e 0x36dc60d87ce98cf) (w 0x31de3ee840b0826 0x320e27084db1959 0x324627784a91725 0x2d4a64ccb530381)))) (q (q (q (w 0x2f6c3e343ab8756 0x1e7c5aa87c2993f 0x12842418b9f0162 0x2d5606287c90fc2) (w 0x2e4c0ba809d191d 0x111c3e78cad124a 0xeac61a8977090e 0x2cbc5aa81c118ce)) (q (w 0x4c1ae87dd0fae 0x18fc3e3409d801e 0x3c04e816502e2 0x18fa04ec0150026) (w 0x1f2c3e3803500b2 0x121e062801b02ca 0x2ff43cf8d530a55 0x1f743f08c67017a))) (q (q (w 0x102c2098c4e8a57 0x295c59387ce92ef 0x1f6c2508c3b0fa6 0x15c43f189771232) (w 0x30c2954b558fc2 0x5c04f8b550382 0x32b455a452b8fba 0x319c24a8c290932)) (q (w 0x274243852b0016 0x1b3255acc9f0fb2 0x1d3c55e8c030c72 0x12843ee87d90ae2) (w 0x1443e74b558fc2 0x1f445aa84131b6e 0x1f74243852b156a 0x27464f87d90fc6))))) (q (q (q (q (w 0x26045a087da8a57 0x24c3e583650f8e 0x1f743f08b550036 0x166a4c0c7d90fc6) (w 0x1bec2d189a1142e 0x305c265852f0fb6 0x1f3c24c87d3195a 0x30d424a8427088e)) (q (w 0x25dc4c081c10756 0x14ac0de800d0022 0x327c3ec8571013a 0x1f8c3ee87e10fae) (w 0x1f3c24c8982801b 0x2d540e08c35092a 0x25dc2b684870fb2 0x240018007000a))) (q (q (w 0x1f5c3ee87e3001a 0x7cc2c3400d8fc2 0x12844d3409d8742 0x7b43e341f38ae2) (w 0x17ba1d0c5890a7e 0x348439785c90482 0x36dc02b89768a57 0xd740de87c70a56)) (q (w 0x18a454887610ab6 0x1f643f085710a66 0x1f3c1d087db0a7a 0x349463f43a1801a) (w 0x15e435d89a90b62 0x2a442578be10b86 0x260c648872f0e9a 0x1f642b88d210c52)))) (q (q (q (w 0x1f343e287d50a7a 0x1f2400685330fc2 0x14ae1d08413018a 0x18d43e885f312c5) (w 0xe8c108894b1a4a 0x32b43aa8ae90b22 0x7842bd872509c2 0x1d6c48c874f04da)) (q (w 0x104c29587db0b4a 0x1f5406287c90742 0x14cc3f087cd0f8a 0x2dea006c7e3001a) (w 0xe8606280350322 0x6c3e587e117fa 0x6c1d087ca8a57 0x121c0e987d88743))) (q (q (w 0xd40ba87c7073e 0x14ac1d0879f018a 0x1f8400d80930f96 0x128464c400d801a) (w 0x343ee439f8932 0x1b642798904801b 0x1f0c06686f3124a 0xe8461c87e31232)) (q (w 0x15c420987cd0faa 0x1f643ee87cf0fc2 0xd743688bcf06f2 0x12bc0e080bd092a) (w 0x1f842508c8f0952 0x109c51c44878932 0x9fc5ce8b848a57 0x24cc51c872f0e9a))))))) (q (q (q (q (q (q (w 0x12442138d210e22 0x149429081c1017a 0x1f7425084a9095e 0x1f1464787e3145e) (w 0x1f8400687df0f9a 0x323a13fc4870932 0xd213fc27f0742 0x6c3e58175018a)) (q (w 0x73c6108172890f 0x303c48b41cf80b2 0x31401a8b7b145e 0x9fc3f0800d17fa) (w 0x24c1f6801b0f96 0x34921d0c3a1090e 0x32443aa8bad177a 0x1cbc16484131726))) (q (q (w 0x1d34305857b0ebe 0x16f449944879a42 0x14be69086fb0996 0x187410b8c770b8d) (w 0x13bc3aa8bad1a4a 0x1d7c305857b0a5e 0x3484164872f0e9a 0x28bc3ee8c030a4e)) (q (w 0xe8406287c90fc6 0x1f8400687df04fe 0x363e687c50faa 0x1ff213fc9e308fd) (w 0x11c21d0c8031232 0x2e409a447186da 0x30d22dec0f5026b 0x268c25e47d18022)))) (q (q (q (w 0x258e02c8a408fa7 0x15d435d85f50359 0x80c63745738ae6 0x17d64e08bdc8407) (w 0x25de01a89bb1601 0x207c4198baf106d 0x24c31187a5018a 0x2606062897702ea)) (q (w 0x2fec07a80410e29 0x26844ee883118e6 0x1e0420a84c90df6 0x63465680930326) (w 0x5944bb81750982 0xda238ac0c50382 0x12cc13288350a7a 0x20bc38a8833106e))) (q (q (w 0x105426481c11302 0x32b404981930f02 0x208c41581750982 0x1f1c31187a5100a) (w 0x5940628977031a 0x16ac5d8883084cb 0xf2c01b86a90b46 0x10c45ac8101126a)) (q (w 0xd941af8835105e 0x9945cf8b710a52 0x20ac40287a50f8e 0x1bec38089b5103e) (w 0x32b43c084150992 0x25dc0ba818d0326 0xfb40b284c10c46 0x2762132c0c50126))))) (q (q (q (q (w 0x168c0e48b790406 0xa4c1ae861b18f6 0x2f642f18b9f0bca 0x1bf421389b51386) (w 0x2a41f484290df6 0x14f400d81830946 0x2d409281688407 0x6c3d4819100b2)) (q (w 0xfb438f41258982 0x4920b4c53d0126 0x13040b4883b0406 0x99406281650036) (w 0x10a2092c12909ce 0x80e0c184a30152 0x4ac4e18c4310d1 0x28415c8b430dca))) (q (q (w 0x4ae00d84e70866 0x1e140c28c131991 0x994095809f041e 0x10cc10187a90322) (w 0x6c27380c51076 0x6c4338dc702ca 0x59c184412b88f2 0x81c1968477065e)) (q (w 0x1304092812b006a 0x31404983ed02ca 0x104534412584ca 0x2d242188d710976) (w 0x2a41018c2313d2 0x64c0c887930f6e 0x22dc01a820702ea 0x1304092884910c2)))) (q (q (q (w 0x3140b280930036 0x992092c4e704ca 0x26643d4412b9682 0x31441d81750322) (w 0x32241678c8a82cf 0xa4e00d88691076 0xa4c15ccc751871 0x21942f3841302ce)) (q (w 0x4a4062809310d2 0x99400d886702ca 0x14f43d7429389ce 0x70409588610526) (w 0x496132801b024a 0x6c092812b1011 0x5a429487de824b 0x303c3ec87c90f3e))) (q (q (w 0xd40ba818d0322 0x24c1f681650982 0x1ac451f4169818a 0x10cc15482a50142) (w 0x1d5c1e68ab28527 0xa4c30789590e9a 0x139c4348dc70bce 0x31441d88090382)) (q (w 0xa4e00d88670036 0x2184149853d17b5 0x162400d81c102d2 0x5a609284e704ca) (w 0x1f2c0c68c7514c5 0x6c09281690256 0x49613280c502ca 0x31d4095c0c31539)))))) (q (q (q (q (q (w 0x9940b284c1018a 0x126c24f876e82d3 0xd9441285ff0527 0x1dba152c4330126) (w 0x278437d84bd180a 0xaa627386d313ba 0x1dbc48a85f51809 0xd9415488ef074a)) (q (w 0x132a154c4330126 0xaa424f8bdd1382 0x105415280450c66 0x1c32152c4e70126) (w 0x1bec29d89dd0ee2 0x24c1b284cb055e 0x371c49b80af054a 0x20242738589082a))) (q (q (w 0x6c41d885510ba 0x4940b481c106ca 0x5c2057c0c50126 0x93c0c9816989a6) (w 0x6c63a80af0f0a 0x2be13280c502ca 0x271416c8b490a81 0x164152c20714d2)) (q (w 0x4942ab80af08ee 0x24c1f681650982 0xd745f940af84ca 0x305c5ab84991b8e) (w 0x24c1d7816509ce 0x6c05788630b4a 0xd043328166824b 0x164c0ec830d0426)))) (q (q (q (w 0x1c9c209886115d2 0x4942b8857d09ce 0x21a404983af02ca 0x6c05788630b4a) (w 0xcfc544823e824b 0x254c045804103ee 0x494120824f0f0a 0x218c13281650b4a)) (q (w 0x6c432801b015e 0x139c39383dc8117 0x219c43182790a66 0x2f2c172828d0576) (w 0x36f4162809310ca 0x70441d87a90152 0x6c4348165075a 0x3142cf8265015e))) (q (q (w 0x244516408b8116 0x34c06a80450146 0x152400c857f00ca 0x24625988dc80cb) (w 0xa404384b10225 0x2d142c985c70c42 0x2fec63984bd14ea 0x268450386391386)) (q (w 0x1bec38086fd13ba 0x32b405781510036 0x64c52284c1031a 0x314045803507da) (w 0x24c1d7854902ca 0x49658681138b4a 0x5d405780930122 0x22c01a818d195a))))) (q (q (q (q (w 0x59e2608165018a 0x32b40ba85a51a3d 0xd404984c1031a 0x7660b280c50116) (w 0x59e0b380af0122 0x1ee4264811303b1 0x32b40c88175015e 0x64c52284c1031a)) (q (w 0x22c01a809307da 0x24a089c165018a 0x6346568175024a 0x594062808b006a) (w 0x40431341258982 0x9965ac89fd010e 0x1aec2bd89e70bed 0x9e63a4854908ae))) (q (q (w 0x9e417c80ff0c4d 0x18d413283a50762 0xc5c18a81e10c5e 0x5d42cb86810c36) (w 0x59c04983ed148a 0x21dc40a85490226 0x1f6c0a686fd1386 0x2bc09281930f2a)) (q (w 0x22c01a818d195a 0x9962608165018a 0x15cc2f9838f0b01 0xb1c047821f01aa) (w 0x18cc38c862f080a 0x152431586270c62 0x10bc1c78b8481ab 0x28c23f8315019e)))) (q (q (q (w 0x5d407f812d011a 0x2054425811302ce 0x1c1c329864d10ee 0x1f6c0a686fb1342) (w 0x2bc09281930f2a 0x22c01a818d195a 0x9942608165018a 0xec40808b58811b)) (q (w 0x23406a40cf8126 0x21dc40a884b02ce 0x9942d785b10c9a 0x1304656814d0e0e) (w 0x1f6c06781130f2a 0x2914057818d024a 0x59404983ed0326 0x314045803502ea))) (q (q (w 0x2341658064811b 0x193413285af0b7e 0x1e540a687070c8a 0x212c40a88770fb6) (w 0x32b40ba80af024a 0x64c52284c1031a 0x22c01a809307da 0x44c0b38165018a)) (q (w 0x1014047806280cb 0x2ab405186270c5e 0x18c16788dc80c7 0x16bc122864d0ca6) (w 0x33c3ba87070b62 0x1f6c3ca814d1262 0x212c40a88771176 0x44c0b3806503b2))))))))) (q (q (q (q (q (q (q (q (w 0x2bc04983ed148a 0x634656819302ea 0x594062808b006a 0xb1c06840638982) (w 0xdac2d6862f14a2 0x3fc31388bf080a 0x2fec639804101ea 0x2bc04980cf11b2)) (q (w 0x13040b2818d195a 0x2774383864d00c6 0x5d455786fb1342 0x196062808b006a) (w 0x2bc049834d0f29 0x31404580350326 0x194426408d82ca 0x24c046841500c6))) (q (q (w 0x2e9425e4065818a 0x70404883af0d4a 0x277404984990946 0x5d426486fb1342) (w 0x194047c0c5006a 0x32b4049808d082a 0x13040628035031a 0x1960b280af0116)) (q (w 0x6840d283bf1029 0xd0c35288768147 0x281c051806501a3 0x105426486fb13ba) (w 0x5d40578093011a 0x22c01a818d195a 0x1962608165018a 0x1f343bd81d50fb5)))) (q (q (q (w 0xb2c06940a38f8a 0x3fc000833314a2 0x2fec639804101ea 0x23640d381510126) (w 0x64c05180cf0032 0x2774383864d0036 0x105426486fb1342 0x5940c68cad0126)) (q (w 0x31401a81750982 0x23c37d89dd01a2 0x23403284150992 0x2bc049801b0146) (w 0x634656819302ea 0x594062808b006a 0x6443dd80630982 0x594062808b006a))) (q (q (w 0x196555801980c6 0x22e00d825502b9 0x6840188bc50cc5 0x19cc29c85910b1e) (w 0x91c33d867f0d56 0x85c0f085490ae2 0x1d6c48c87251386 0x2362d2874f0d2e)) (q (w 0x23e0d081a50b21 0x140c489841b0ea9 0x594012851c8147 0x223c11f80590ffe) (w 0x31ac07a8aef03a6 0xcb46d48a370612 0x2be3b18541040e 0x20d40578c9717ad))))) (q (q (q (q (w 0x23a40b280631162 0x6c433809307da 0x22c400c88e880c7 0x3144278b4b023e) (w 0x238400d886700c6 0x33e250899280c7 0x2bca068c11d08e9 0xb3c5cf82b506ba)) (q (w 0x16c09540d38152 0x1824033856a81ab 0x4c52b40678ade 0x23cc04184cc81ff) (w 0x40637986f5020e 0x120a053c195014d 0xfe2089c3650942 0x13641d184e1150e))) (q (q (w 0x624638412589be 0x2c394412d906a 0x104c592414d8022 0x10d40568a7e82cf) (w 0x20d42c18c6a8313 0x1ffc0238b82834f 0x2fbc096808d111e 0x22843de8ad306ba)) (q (w 0x128425986050ace 0x1f7c2b788e70456 0x236c4748b251232 0x244c3a786d70a86) (w 0x219a046c02500c6 0x85c51b81ad061e 0x20640f085bf0c3a 0x239a096c8351186)))) (q (q (q (w 0x219c6878259175a 0x16c406280af109e 0x21ec40c85c70c32 0x2694690872f106a) (w 0x23a42c480630d2e 0x4b430288e683ab 0x116c690875f03aa 0x346433b808d1226)) (q (w 0x94031892510f6 0x343a096c8e91186 0x2bc427886704b2 0x26942c48835018a) (w 0x239a057c0630d2e 0x184c0578635173a 0x170c2e486190432 0x34643aa8677025a))) (q (q (w 0x241c461887b1032 0x2494690872f0c52 0x23a4046802500c6 0x23425788e6811b) (w 0x238401280631226 0x171c13d8bac811b 0x92c4708c6d0b92 0x20d443d88190492)) (q (w 0x116c690872f0482 0x18c489808d124a 0x9647388e9004a 0x94447841311c1) (w 0x1ffc04f820e811b 0x34c3618a090f7a 0x234c1bb88a10942 0xd742b188e113d6)))))) (q (q (q (q (q (w 0x15c11e8407037a 0x2a444d9868d106a 0x69c20580630c52 0x9447380c5109e) (w 0x160c3cc4063811a 0x1022012c02500c6 0x18e1e1837900ba 0x2872046c6e1168d)) (q (w 0x643d840af82f6 0x111c42040d38f82 0x1c420d3c025025b 0x179c56941d58626) (w 0x83e57b86a483b3 0x287210cc14d0fcd 0xbca10fc047144a 0x92115caa519ca))) (q (q (w 0x10c4477424598f6 0x2c9c242849f0a4a 0x1bcc37586d906ca 0x138c27289cc84b3) (w 0x9e665187a484cb 0xaa6272840d0995 0x28e2157ca6d0049 0xaee1308b3d1626)) (q (w 0x5d46a882e50681 0x93c3d242cb818a 0xbce14c82d98682 0x180c17cc4470dd1) (w 0xbce0ba82f30c02 0xc9c14e82f90c01 0x135c3d6429d85e6 0xe4c5a984991726)))) (q (q (q (w 0x13840628c89088e 0x51c5c987ac85e7 0x14ac5a941478932 0x943d4826105f3) (w 0x13843da8501028e 0x95c17c43338f4e 0x51c199811d060e 0x942f3897f0f72)) (q (w 0x1eec3e08c8905e6 0x140427080c50f7e 0x2eb44aa41478f6a 0x183429285210952) (w 0x1d3437d85e70a4e 0xb62179cd210ebe 0x1eac3d182f3058a 0x5d43dd87c11912))) (q (q (w 0xb6217cc025018a 0x111c2f08c87130a 0x3143df814705f2 0x51e13d8175053a) (w 0x1e216ccc871309 0x2d4c16c88f71852 0xb663da84470bc2 0x284c12d8ba90ad1)) (q (w 0x179c31482f304fa 0x7c40f782d9004a 0x94c1a082c503ce 0x1eec0a387bf0596) (w 0x32243d387ab0f46 0x9e43d087c1018a 0x4b20a3c29d02ea 0x4b6186844708e2))))) (q (q (q (q (w 0x1c442eb80f51819 0x942f3826108a2 0x18a431e8a13025a 0xc843d487bf0c4a) (w 0x1e9c14e8147061a 0x5d43e080c51912 0x4b46208d74825b 0x13ac679412d82ea)) (q (w 0x5d40968d53028f 0x7be27a8024825b 0x1ce214ec10d08a2 0x1edc13e82470ae2) (w 0x2f2c3308c7d0cfa 0x1e8c0eb81f103ce 0x1e94690872f0f66 0x2c546464247858a))) (q (q (w 0x283c1798025048e 0xc441878341058a 0x744213829d061a 0x93c3dd87c109ce) (w 0x1843d587a30f4a 0x9e43d0810d05ce 0x1efc09687b10d2e 0x5d40628c890f4e)) (q (w 0x1e0c023883e848f 0x1e6c023889084f3 0xa760e5891284fb 0xb2e400817f0f35) (w 0x9216cc1930d05 0x14d401242f98bc6 0x14fc1508a6d15a2 0x7dc103830111ba)))) (q (q (q (w 0xe8c1f6809311aa 0xcce1bc805d0812 0x232419987d1188d 0x1a74093433380ba) (w 0xde402e88c914ae 0x175430a88ea869b 0x1d3c50987250b1e 0x98429a84510c52)) (q (w 0xfdc5378851004a 0x235446e853f0542 0xe8c07a83ed0126 0x21a41bc805d0812) (w 0x1f82199c333069a 0x289c428434d82f2 0xfb404980f5018a 0xcce57783331146))) (q (q (w 0x29da1b5c05d14f1 0xa2c18482e900ba 0xd34199437786d6 0xdac11382e90646) (w 0x93c3cd422798a2 0x3a43df817b071f 0xccc0ba8011000e 0xdac174828d0522)) (q (w 0x89c1828c4718a2 0x13220bdcacf06ee 0x102c0ba84e9043a 0x101c4598a530746) (w 0x4400a87e10812 0x17408c811f047e 0xddc07a817b1002 0x237462d88b282f7))))))) (q (q (q (q (q (q (w 0x27140ce8d80843b 0x676184828b1192 0x672113ca95047d 0x2940574333840e) (w 0x3bc39d87bf0cbe 0xcc44718c9518be 0x5ec44889730ade 0x1e6c0a68a370482)) (q (w 0xa440d8885112ce 0x3141038c7b1812 0x15043b140af9002 0x3bc13789c481df) (w 0xc0578a371192 0x8d402c804f001e 0x2be19982fd146e 0x2324628831d1389))) (q (q (w 0x2be10380af060a 0x1645a580c510a1 0x143c5c486ee81df 0x1bcc27086d70c76) (w 0x10420a89250e9e 0x1e6c448880101de 0x8d602c804f0596 0x10410e841311c5)) (q (w 0x2bc11a889101de 0xa6c46c40af80ba 0x626083818881df 0x9210ec32314b1) (w 0x9bc0124235888e 0xa6e2ef802484df 0x9217ec5e10049 0x17342a143238a7a)))) (q (q (q (w 0xcce2ed80248663 0x113213ac5cd04e9 0x110c012436b8b9a 0xe4e222802486ef) (w 0x113a1d2c5cd0895 0x2a3401243ad8b9a 0xf762e68540879b 0x921fbcac70049)) (q (w 0x17345d344059676 0x110e4858024885f 0x92222c92b0049 0x23b401244479742) (w 0x113661380248897 0x30b2227c9490049 0x29bc01244718b9a 0x12c62e68bd088ef))) (q (q (w 0x9225dccc70049 0x194401244e9977e 0x143e2e689c689eb 0x28ea292c5cd15e9) (w 0x27dc01245298b9a 0x14f656080248a57 0x921ffc3ff0049 0x173453d43b38766)) (q (w 0x150e2e689748a83 0x2caa2a4cd930049 0x173460345638b9a 0x15fe2e687588ae7) (w 0x9204cc0990049 0x1c7401245819296 0x165e2dd80248b07 0x9c22cfc7910049))))) (q (q (q (q (w 0x17345eb42718b9a 0x16be2e689668b47 0x62a2ddcc7d0049 0x19ac012418b8b9a) (w 0xcd62e683348b7f 0x922e6cc0b0049 0x30ac012437186e2 0x177e5a480248bb7)) (q (w 0x922f0c7870049 0x30a401243ab8756 0x178e02c812a804b 0x1ec44558bb3115d) (w 0x1bec4d0847f1086 0x30c0e7447f92e2 0x17d61bc8a20839f 0x2a522ffc3af14c1))) (q (q (w 0x5408f8bf30316 0x27fc23f88828317 0x280c2138cad0932 0x3144180818b05f2) (w 0x30e40e7817501ea 0x540e9853f0e46 0x1d0408f85f502e2 0x5c419f80590186)) (q (w 0x5c431f80590186 0x5c435180590186 0x214a0c5c0590186 0x237a0e7c8430032) (w 0x133223fc8ad0032 0x8d450f45f59402 0xc4c23382f68c03 0x346a081c10309da)))) (q (q (q (w 0x222c233c74f0a6a 0x1642276c0931112 0x1d3c3928aa919c2 0x186625088b28c07) (w 0x20e43f380191051 0x218c1e288608c7f 0x1ff449d85c6878b 0x1936093814a8c8b)) (q (w 0x215a328c5711999 0x1fea330c86513b6 0x26b2331c7db02f2 0xcc551466b8306) (w 0x13e435c82848ce7 0x2e6c0ec857b09f6 0x2114425884d03c6 0xa16429883d100e))) (q (q (w 0xcb412b8c450609 0x1d8c29983dd0baa 0x284c3058285040e 0x3484314874d0ebe) (w 0x1264429868b0a4e 0x1f9c42886730f92 0x276c42642858ce6 0x75627b81d4865b)) (q (w 0xa1441d885110a6 0x282142c6730f92 0x138464344f9965e 0x213430584270a5e) (w 0x214c12b868b147e 0xa1424c885101a2 0x18a45098d210e9a 0x139c42944fb9602)))))) (q (q (q (q (q (w 0x1a2c297860a8cef 0x1264426867710a6 0x34843a688511602 0x13ee27d88431602) (w 0x78c188830f19d5 0x1a2c29387110c16 0x214424c8807108a 0x1264281817d10a6)) (q (w 0x14be5808d210e9a 0xc4430e85b11099 0x244c1c586bb0c6a 0x201c422817d05a2) (w 0x182c0f1875f107a 0xb4624c8d210e9a 0x25e412e85a50bd5 0x1ae434a82d50356))) (q (q (w 0x2134493857b0d76 0x13bc30581e305a2 0x214c345852709e6 0x20f440388450a5e) (w 0x1d7c3a688510932 0x2c043148a131a42 0x6ae27d883b0fd2 0x2bea0f1c17d15f5)) (q (w 0x5e43f4425d82fe 0x3b2019c7c90066 0xe42076c35508e6 0x24b403c42d1812a) (w 0x4f41a0447382ea 0x16e227dc03302ea 0x118c42183410272 0x704428835b1876)))) (q (q (q (w 0x13ec079890d0732 0x214c0ba8b01108e 0x1ac01983e50816 0x1b4193839080d7) (w 0x5d442380f311ee 0x1ac03882d10066 0x1ae019817508e6 0x1ae035804f103d)) (q (w 0xe445f28069029d 0x5d442382e105c6 0xe407280df0066 0x1a6035803318b2) (w 0x1ac019803918b1 0xe44005807080db 0x1b4035817505c2 0x31645fa881e80db))) (q (q (w 0x1b45ff839100d6 0x74019806902ea 0xcc12e87828067 0x1a612b82fc8067) (w 0xce01981e30f4d 0x1d8a035c4270809 0x184c492406d8646 0x78e07a845081bf)) (q (w 0x3ca12ec1c30561 0x282158c98d003a 0x2132050c43304fe 0x24744c9427f8826) (w 0x3d43f4885302ca 0x321c26c8a4b0f92 0x8d424b809f0066 0xb4623b844b0932))))) (q (q (q (q (w 0xe4622282350809 0x9fe41f827f0ee5 0xd7427483790932 0xe442c082d10746) (w 0x2f425f42d18066 0xf0429f837d092e 0x1604168834f06aa 0x28321c8c23509d2)) (q (w 0xc8c56f84610e8a 0x207a1f2c4d901ea 0x27c1f2853f029a 0x126401282d10066) (w 0xe4411a8a4b0fd2 0x1ca440f43e589d2 0xe441f28aa115be 0xe4611a8a95004a))) (q (q (w 0x125c550835d04fd 0x16041d182350066 0x1fa213fc4e90932 0x20ec00d80c311e6) (w 0x9fc04f80330722 0x9fe11a84d901ea 0xbd4034c5e500d1 0xcc41d8313131e)) (q (w 0xdd429f439190a6 0x2ec1be8279103e 0x1fa441f803306ba 0x59454a8511179a) (w 0x3d41c8811f0fd2 0x140462e87c90b9a 0x104c27082d1046a 0x9fc57087070c7a)))) (q (q (q (w 0xcc24c883f108e 0x11ac09485088177 0x9e613f80bb069e 0x1045748b111095) (w 0x214c1e681250746 0x14cc13c87c9023a 0x1bec503841305a2 0xcc24c883f15c2)) (q (w 0x8d413f834f1456 0x2d8a092c0bb108e 0x138441d801b0066 0x49413f80bb0972) (w 0x941ca40bb909a 0x2ec13f884711ee 0x23e448240bb89d2 0x127c37989250db2))) (q (q (w 0x20f44228b290936 0x2ec0e084c10066 0x1624209883b0036 0xcc4ed4125909a) (w 0x11f4426883b0036 0x49609280bb0382 0x9e61c583630ab1 0x126442181cf1a6d)) (q (w 0x107c426427f8066 0xa140d581990f06 0x6ae01984991226 0xa140d5818d1881) (w 0x9d20d5c67304fe 0x9fe18381490522 0xa16019832d107d 0x22d445982cf0a4d)))))))) (q (q (q (q (q (q (w 0x2a62168c0a909f2 0x984115432d8d8a 0x7e00f80e88457 0x293a1a7c05917e1) (w 0x5340b8833103a6 0x16458e833f02e2 0x3142d7834086c7 0xe462198a3886eb)) (q (w 0x47c10580c50961 0x15aa1cac3630c7e 0x2e440e681f1001e 0x3042e981731452) (w 0x2e342ea40c1905a 0xf5c29b830d0c2a 0x45c01b870d025e 0xfe402283df0c66))) (q (q (w 0x10dc32989dd1432 0x1c1c37d86fd0746 0x264c20a82bd0406 0x2a42518c2309ee) (w 0x64c3d287c70f02 0x25dc311874302ea 0xe542c480c1103e 0x20ac41c84c1023e)) (q (w 0x209c31f8823100a 0xb9c1b187e70266 0x25ca01bc55702a2 0xbac3b6856f06ba) (w 0x24c3c28d49082a 0x1ea416780a90d6a 0x11600d883b10d2 0x114060c24f08b1)))) (q (q (q (w 0x2fe445e40458382 0x4be2d28466822f 0x4ce0dc82730b7d 0x159c443835d04ed) (w 0x15442a788b906de 0x1ae43538318839b 0x2c2c1d480fd042e 0x2b5c0e88c79183e)) (q (w 0x1134213818b039a 0x2f0c2f985f113f2 0x22a4273897f00ee 0x15141ac85550a9e) (w 0x1cbc46482e710e6 0x1d3c36b8d210ebe 0x6dc0d989cf0b4a 0x2fac3fb41cd8372))) (q (q (w 0x372437c8c6102ea 0x27e427a84271396 0x211c2aa854f1786 0x6dc0d989cf018a) (w 0x1d7c37d88c90372 0x7c631489b31a42 0x13dc3eb83211a01 0x1a5c39081f109c2)) (q (w 0x6dc0d989cf0b4a 0x7343f341f18372 0x154c2a7811703e2 0xf1c52141179182) (w 0x22a40c68b79023e 0x6401a83ed105a 0xd5c2a7809316ba 0x6cc4e780c50aa6))))) (q (q (q (q (w 0x45e08b81b9036e 0xdbc29a85290ba9 0x217c423813304c2 0x45c64e86291426) (w 0x6cc0dc80c5036e 0x34942bd8754839b 0x149c5e18a0b0c16 0x15144648dc90a1e)) (q (w 0x273c42388731022 0x6cc0dc81b7193a 0x217c3b2875f0e9a 0x31408b81331182) (w 0x15ec505858c83e3 0x2324287826d12f2 0x1d7c43988110a8a 0x2bc464e8b5b03c2))) (q (q (w 0x1cbc0f881cd110e 0x45c099885f0eca 0x6cc4e785a5018a 0x73646081b9036e) (w 0x1d7c30682cd0409 0x15c449389330e9a 0x21cc408836f0eca 0x327442f88c1108e)) (q (w 0x45c099850f1192 0x2dac45484e7018a 0x153c1ab81cd117a 0x6e40db81b3139e) (w 0x7c41c889ca83e3 0xd5c2a78b6b1152 0x6cc0dc81b7193a 0x22f442f884704c2)))) (q (q (q (w 0x45c099850f039a 0x121c29341cd818a 0x211c43988110a8a 0x6e40db8c9d139e) (w 0x4cc28788c90366 0x73444380c5022e 0x2e1457841f19182 0x21cc40882c90c12)) (q (w 0x32744e78c91108e 0x2e740d981b9036e 0x217c3b2872f0e9a 0x31408b81330a1e) (w 0x23040e688870826 0x73646481f1095e 0x31fc5528ad51171 0x18943a68691039a))) (q (q (w 0x4cc464850f0eca 0x230408b885f193a 0x6dc0d9854f0372 0x45e06288470aa2) (w 0x1202099cb2f0901 0x1f4c26441b3960e 0x2b741c9835a836f 0x295c3a585310662)) (q (w 0x6e608b800b0ada 0x1d4c10581b504e9 0x229447541cd8962 0x23742508b5083e3) (w 0x9043ad8dca840b 0x24c0f887e709a6 0x24c102813307da 0x704213809f07da)))))) (q (q (q (q (w 0x4c3a5840b14ae 0x197425d42758016 0x36c44e28d4e84ef 0xe9413b81171592) (w 0x25404b80d901b6 0x9d40ba877718ae 0x135429880050192 0x295c29f840909a2)) (q (w 0x366062800b0026 0x45c1588acf0399 0x3cc1628c191b8e 0x1b1a06dc9bf02ea) (w 0x7dc2ec82610962 0x81444d895b0a6a 0x284c24089bf01b6 0x18a437d86eb0d22))) (q (q (w 0xe4c69086f30c4a 0x3644ab846308d2 0x109c04f83ed0126 0x295c00280c90382) (w 0x13541d1874b0816 0x31400580130812 0x4c00881b9022e 0x1ff420f83a081b3)) (q (w 0x1d2a06dc7fb0efa 0x11241aa8351084a 0xe8c0db41b981b2 0x4c3a584090816) (w 0x2b5c40141b78016 0x3ca102c7f3039b 0x2b2c16287e3032a 0x33b447581f10366)))) (q (q (q (w 0x265c0d9419595ae 0x22cc25085710d9e 0x70404f81951156 0x238c61d88e4832b) (w 0x8140e08195115e 0x102c1d183c9048a 0xfb4049874b0812 0x140098011084e)) (q (w 0x11a41aa83ad0016 0x3640dc85b30892 0x108a064c0c50192 0xddc24680d992ae) (w 0x1e320cac1170192 0x2f406441b382fe 0x81627381b68373 0x229c42d808b1399))) (q (q (w 0x139c2798871101e 0x244c22d863b1ad2 0x2e5c49286f311e6 0x35d404f83ed0126) (w 0xd6c1bf840b032a 0xddc246800b0a62 0x5340648489129a 0x45c06281b90d36)) (w 0x1fcc65281b68117 0x32b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134346),(6,1277980),(12,8389353535),(13,516155),(15,6789163015433339715732),(16,7969898751338826875028),(18,120410952818802),(25,12214255649),(26,102816552321087),(27,8523359635189951357043),(31,97317450596494),(34,69823362126977980521709631),(49,1058466323385409711),(50,64683287418149527171498016),(51,846820808462146878622522613782),(52,115456573587507),(53,124259041951827),(54,1058472918575865970),(55,7674638252319962136712),(58,62871116281940435107168392),(59,4612194984015327379516),(62,15089733922307694649371),(69,71032435633148932811579506),(70,1010262439420710375717817466898),(71,199018853261347),(72,128649974718489),(73,639039),(76,995415378846400626),(78,1908873),(80,34760011924706101771321366),(81,1010196855158147830483431964704),(83,4462667441651053929332178511077516),(87,102816082419832),(89,14462634693044667080722),(91,1058448728514699406),(93,986406528108871734),(95,13208765039629923311714),(96,15503581329),(98,183),(99,12322934004626561294350),(100,963886332626845847),(102,4612095889978104741919),(103,12987070844371237863453),(104,120409074057373),(105,119856968491032),(106,981902930159812767),(107,3357586677029776121870),(108,1026937277166174353),(109,8633787874409011724318),(110,537328847096122237376208683148),(111,4612212999512543182880),(118,68916926138282329018409110),(119,128658296356969),(123,8296213649545309759541139105619982),(124,299615342713873994420368801832),(127,1058466322848080014),(128,3357640721874572009491),(129,940939013525403961419945697309),(137,12618117938602933084182),(138,222849156487367541195838472202),(139,229),(146,581898014015761143379503005719),(149,981902928750305422),(150,986406526094942232),(151,37783175123059703584112682),(152,990912328102273181),(153,396364601467846678),(154,118208171557017),(157,579393721486876025016562384936),(160,14832607381),(163,7932820615057131110433),(166,129205167054999),(169,846816880043695580120248672326),(171,8634058129426230091926),(174,10551816850933027127318),(175,10551816850933027127310),(176,10551816850933027094542),(177,10551816850382935736334),(178,1294399),(179,4612194968620151078941),(180,792729752423358606),(181,13577348635934461657136),(187,10551785325185745502233),(189,932347938948333688),(192,3394592766715301912601),(196,7018560560291902968517783527350291),(197,118210050777247),(199,10671562897),(202,65894094832695565531480094),(206,842269348995481720),(211,777500097263769103972054827067),(213,119309226369078),(214,14905419600110310195234),(217,981863889644036127),(220,950373331433103511),(224,1753174),(225,161635054714919),(226,103916399476766),(229,10603716638),(230,5829580999943252328478),(231,119858981756982),(232,414381199000584218),(234,4612231017208379564061),(236,37783396492999086156791868),(241,698121168188039223),(242,972895728824606886),(244,127008761372879),(245,8375664084311025746090),(246,15503843503),(247,126035128894303908177338399),(248,14362312793),(249,4464621029226292166712),(254,2435231450700189941770),(255,1342130966025822218),(257,27808503953935104232103961),(258,7637632158785071628320),(260,129207784276138),(262,8633913992795529773222),(263,3948013103325702045758),(268,129205166858302),(270,8375673092609590755485),(271,55501070128021961757398629006233034769),(274,1040418382992457758),(275,968389380351017102),(276,129207784317098),(277,6369444191570174390306302847287351),(279,1058470168789909645),(280,14430052505),(282,120410953375858),(291,7932784578557020217368),(298,14351864159359312584731),(300,2089335804690251615241643598553110),(302,767611684168092490685460398120),(306,14315123812294747291714),(307,14942272563556993196059),(308,34456821090474779031592970),(309,111229809129357254522101808),(310,37783396483988587360673854),(311,102816485367922),(312,113257550340174),(316,13208332681419567013961),(318,927820696128839695),(319,544750443698991235197847158899),(320,986403780672577695),(322,927841584702537782),(323,1819518574713471015),(325,102816485294234),(327,986391685037899933),(329,247615514203384589517173571602),(330,102816753819818),(333,134155586650226),(334,711617125005131806),(335,96218677321873),(336,1053962173465280654),(338,8671005667914660831374),(339,309521584070553912365539541018),(340,1585317102519705677),(343,1017933926738837618),(344,68916741486180812591366289),(348,64986625812833088214081599),(349,544759810254353795049513738282),(351,115458788237401),(352,56825306493165181198278796),(353,203417369329699),(357,86871083253793),(360,65890700316498843343970329),(361,2454419176951112886146214660423705),(363,297135834677144667480610062360),(364,113810125013137),(365,65894057930196370969837600),(366,109412029908202684592807978),(367,14832754893),(372,98967590600824),(377,20771641890461715991534331131643314209),(378,1414163272303001626),(379,1414163272302936090),(380,124258908258418),(381,32438948806682),(382,134154512908402),(401,129208120270962),(406,2535600816705977789725482202652727),(407,125357010673832),(408,15705333875),(409,124808731189362),(410,579425456933393101839678193712),(411,4612194984015730008106),(412,12685107263),(414,4464634533977927385120),(422,85769960300575),(423,127005338452127),(425,1058470169796796570),(432,555396320233986056471557229193251877568522),(433,1040434330005135475),(435,1468220762757857351),(436,127008761372831),(437,119860996235379),(438,103916332564659),(440,1058472920455127154),(442,6936818041613542752371),(443,118211795902578),(445,103366957998188231465033759),(451,846820507706706249576388157522),(452,247615513354708236595070492701),(455,97318524092432),(457,120410819158130),(459,128108541436054),(461,15638077608),(462,8634112156672665083962),(463,14093852761),(469,124259244064882),(473,1017933376915914866),(475,12175256457150223441930),(476,12175328513094859710474),(477,12175328519691929477130),(479,13355924648408021327914),(482,579425458482892557694504747046),(486,986406529451376754),(493,1695887),(494,15436898419),(495,284756435391235138336973930506),(499,193519952724000),(500,193520221224992),(507,1017933926604423282),(508,1504246261309063182),(509,1504246261309030414),(510,1932087675817869326),(511,8412701704137785655410),(512,517249969341432039186687935647780430217282),(519,1558296054712582170),(526,13651540942794041221170),(532,27808540869951695685419030),(533,963870386419859479),(535,8043753311868605218931),(536,247615514129579598823826194466),(541,12470404365078758055954),(542,282280555275775397087943393298),(543,12470512453668838203410),(545,1058473471284658290),(547,1062978720179503218),(551,8671010171515160805490),(552,517946946456313882),(559,20605488388512722794080810532782719008),(563,4243237584543737692202),(566,247715023680618510),(567,977391082450165909),(568,8670987648570161225843),(570,102816283861146),(571,8338914727845095194738),(573,37782289562225833249341471),(575,128657491050559),(576,1540279456911474710),(577,1540279456911376406),(578,1540278906820018198),(579,1393961290849851779343398601204040115268542498),(583,13909362977973501091862),(595,7600743172038122463310),(597,2028461336664185648710412946071577),(598,1035941171509780551),(600,842273197286178931),(602,8486322015906839584791),(605,124256894992498),(606,1558296054712647754),(612,193520221159456),(613,193520221225040),(614,1558295504352788506),(615,279240771163570190),(617,11812593815),(619,118211460325521),(622,986403780672307293),(628,120411020517490),(629,118208238706833),(630,70730646877534465519370282),(632,15052993575241854238749),(636,4243161012903638188054),(638,2515266406971510306941989988876316),(640,1026942225773822109),(641,50583440965664),(642,1585329197147226129),(643,32342566113845914806902846),(645,563013731203137596),(646,12987435655186334015520),(649,1585329197147217937),(650,7017998479299053705295269300813850),(651,12765628834200420605963),(652,12322888959833724805134),(653,26296202859679909463449614),(654,2914864804417272758289),(658,66528306159728),(659,4612231017210124419128),(660,810742502201925747),(661,1017928976990388338),(662,279253966913945622),(667,194620672491619),(668,194621209362531),(669,194621209395299),(670,986407080079573106),(671,15705358563),(672,874051559948549586906906296383),(673,8486047272689130258488),(676,8523364149785164693618),(686,127558852591759),(687,13208332681419566997542),(689,13651644583309428523058),(690,128658095792295),(697,8670987648570161209459),(700,13208413748962376736809),(703,119861197004915),(704,990912328974811250),(705,68915708536074926610923634),(706,113810192195737),(707,15638003880),(709,544999332492329016),(715,571997215002210520882378014834),(719,563012631691485213),(721,8634062632476034154611),(730,277331515939597768003812868140),(731,307042076882487431396084695084),(733,1058473471284396146),(734,118208171548699),(736,1504313883555913742),(741,118761685901471),(749,102816485163122),(750,113260301525022),(751,102816485294194),(752,968391028141899890),(753,981902928750436511),(759,113811266068646),(762,409872651034017818),(763,13724918087124272185396),(764,13356005721448724906026),(765,921139219441970303187357958226),(766,851272699154243614),(767,7343088965789655503642497999257626),(768,8634062633025789968498),(769,569518308771681508285745709098),(780,119852807954519),(785,100067236323391),(786,3539006),(787,1751936541212688394),(788,3440702),(789,1769950939722170378),(790,1787965338231652362),(791,14315123789751604543522),(792,1823994135250616330),(793,1842008533760098314),(794,15089887040847405711394),(795,113810125045910),(796,3481969),(797,3514655),(798,3547451),(799,1786030),(802,13577515286163439878174),(803,32039412254177977467813903),(804,109413152407694),(805,10552501410720838311962),(806,544759510679549847462653173900),(807,66800826302568819349110920),(808,108203325485551235583762470),(810,3383583),(813,4746593922076138442537729568006170),(815,3547423),(816,7600896276281699024928),(817,1053929184693141537),(818,37783396502000237560561704),(819,118211392823450),(820,14499591248083033849922),(821,562998336093921305),(824,3350823),(828,1053929182612791326),(834,163425616602537183590800834570),(835,14630715485),(836,113813011087511),(837,819723859510845494),(838,3449143),(840,3547447),(841,725166411156275228),(842,3350841),(843,3407934),(844,32989308600346),(847,1058470171944542317),(853,3187043),(854,10551929453568162258970),(855,104580717454789896468922394),(857,3219787),(859,3318099),(860,14942313105852063088706),(861,15052993570294320398402),(862,3246982775430384402449),(864,114856586921469712085499964),(865,396364600662482975),(870,111225787617547597250273360),(872,14497276047),(874,12322934004626561294410),(875,3481935),(876,3514703),(877,3187027),(879,225331384312137681361747558431),(881,100067236364351),(883,119860592590929),(885,3514711),(886,2515308503280075497729613917339700),(888,1523886),(889,3506238),(890,3514715),(891,8634112154473641828406),(892,1585333595462623264),(897,4103505916690493054526937070523963172245274690),(898,1040450275608510671),(900,102266796490815),(903,1558314196654440474),(904,4612231017210392854588),(905,711647914283884559),(907,1058472916629209118),(909,297137346941367964621597106216),(911,8670987648019868377263),(912,3416427),(914,3481963),(916,1058448728514674830),(917,517249969260297448407461202620828797698114),(918,11585118278274758623261),(920,2454453842597238586166346861051922),(921,968376734893449369),(922,12987070839973459787793),(923,1585333595127021600),(926,3121523),(927,3416435),(929,12550660253),(935,3473470),(936,846820506821127387566534443087),(938,15053106169082238533698),(941,4612194984014522073136),(942,3394556728020060815377),(944,13208413754460270772294),(945,129207784399023),(946,3383355),(947,127558852731055),(948,13356496664934795034666),(949,127008761233583),(951,247615514018881117783834509330),(952,1012735900393213761054998544402),(955,86871888756769),(964,539804122637955667621921275966),(965,1558295504352665629),(1011,1425470),(1030,11585073225236054728730),(1040,103365435662481),(1068,127008022847587),(1088,409871550515511325),(1098,7261682063566961941832633420562511),(1099,846853145309220565352855535686),(1100,117570471175457090184601610),(1122,12765664862997775466522),(1126,842269898684211353),(1143,1504246261309063238),(1144,1504264403250921542),(1145,279240771163602966),(1146,196819561537571),(1147,125359158403281),(1148,1504253408134668358),(1149,1058466322848489614),(1150,846817485871673480282282582086),(1151,126454038577241),(1152,113647513257681569198833694),(1153,10201464921),(1155,3449209),(1156,102260017848378),(1158,1026940026482163865),(1159,102816149790893),(1160,26599319789814406535397398),(1161,48383880839200),(1162,15052993573043837698114),(1163,4464634531778367258656),(1164,4612194984016132833342),(1165,8486484160886587252763),(1167,522480785270915134),(1168,4464621029224211488785),(1169,1585333595462557769),(1170,50582904094752),(1171,4464634545523806371902),(1172,12987232991552560046110),(1175,562999987106463776),(1176,4169450606598625550368),(1177,4612231017211466842174),(1178,247615514129579597174357114890),(1180,126453501706321),(1181,86871082934302),(1182,33853022344527157685223464),(1183,113810124955710),(1184,3481959),(1185,10201276503),(1186,3473467),(1187,1058466873409683663),(1190,118761685909711),(1191,1026940026280878283),(1192,8412692695292820635790),(1195,1026937277300465809),(1197,4243233078743140909098),(1198,34088149114895),(1199,119857237327965),(1200,409869901449396250),(1201,1053944579131490463),(1202,1058439931279917086),(1204,1630361895557636173),(1205,16443449524),(1206,10551947470165694996494),(1207,8523422700980246069390),(1211,100067236380735),(1212,14020088512500382261301),(1213,114363101986953),(1214,4464621029226359275576),(1215,4612208498113751253054),(1217,37783396483986388068982846),(1218,102266998014131),(1219,100066162245695),(1220,8412692696942356586638),(1221,846820508149126327687409426454),(1222,125356742115481),(1224,968361891486441614),(1225,1585335794216992797),(1226,932341340871843994),(1229,3514721),(1230,12987489725870190493728),(1231,128104850071694),(1234,3416379),(1235,544992735422562360),(1236,2535600817311215543840439949131810),(1237,1040449725382910154),(1238,562998336093945885),(1239,936862535235256395),(1240,284752808613717738307371589654),(1241,3449175),(1242,3383639),(1243,111611974123661),(1244,2547999),(1246,1414190210337841178),(1247,117659958714422),(1248,2892119),(1249,3416445),(1250,125356406612143),(1252,932341891634380959),(1254,14315123807345938333762),(1255,98967590600828),(1256,986391133402873998),(1257,7600761203479263510590),(1258,1062978718233223343),(1259,299615645461891783584133873686),(1261,508955141706596384),(1262,3383631),(1263,3039294),(1264,3416411),(1266,409860003831472150),(1269,13208413754460270542886),(1270,8412701700842472407194),(1271,8633787858466026315806),(1272,120410617364555),(1273,8670996655768945770638),(1274,8634098642579275219111),(1277,34760417753075723381891134),(1279,3394610785512663023642),(1282,14295900304),(1283,3383659),(1284,396364600662540310),(1285,14020088509751536082989),(1287,101717040799896),(1288,113811266068649),(1289,3449203),(1290,522480785270751282),(1293,986375740105891990),(1294,86441110967250403264217105),(1295,1053962723422486682),(1296,8634058125027579388063),(1297,981863891188031569),(1301,8412710711340798935190),(1302,247613398103517356855681761290),(1304,6862832853051513225232),(1305,1693419988129865753),(1306,86869271273502),(1307,129205167063215),(1308,522480784197009458),(1310,13892722831),(1311,13651153631026661179442),(1312,1053944579131490446),(1314,13825605713),(1315,8670987648569691291822),(1316,3948017612972844769342),(1318,59485062437019639940397353020015870024),(1321,113810192195734),(1322,1711436585663037469),(1323,1058466322848465038),(1324,124806650757288),(1325,247616118444883924500303011850),(1326,1040455773166624934),(1327,13872496541113814548536),(1329,118208238706830),(1330,96218408665131),(1331,96216797241383),(1332,1058448728581857422),(1333,1585317101915709472),(1336,13651108582383788974135),(1337,32156760415885819247750630546248960433189923471374),(1340,96218677321870),(1342,13872496541112807530521),(1344,128649974718551),(1345,927808051544481870),(1346,14020088508102268911676),(1348,91819959640206),(1349,106394105765322096820617245),(1351,13577366650333239574576),(1352,3449191),(1353,1044962121573064870),(1355,12323479003411378044942),(1357,936862535503962271),(1359,120410617782426),(1360,118211594543254),(1361,12215107647),(1362,11437499272096421175334),(1363,96217939001497),(1364,3984978655114472964138),(1365,7895909108657810817056),(1367,1585335794418778144),(1368,67962582269071984779177599206112215050),(1371,102815948423322),(1372,109412145684622),(1373,15503999119),(1374,544986138285834302),(1375,3023201),(1377,7969714099905478385800),(1378,16617114724944771795730637837180223498),(1380,102815746990234),(1382,86441406115155582617075737),(1383,12550791341),(1384,481939041164967978),(1385,4612208498113751007292),(1387,562999986703908926),(1388,1044962122311000233),(1389,1585329197415661585),(1392,1585329197147611168),(1393,986391685037965471),(1394,7505387856700126030729720984199195),(1395,8375664079363223412878),(1396,13356005721448725102666),(1397,1526756559844163594),(1398,1558295503815794717),(1399,127007485976746),(1400,1657386792527921231),(1404,1040449725517127830),(1405,12214255646),(1406,562999986569592864),(1407,127007486197935),(1409,544983389036855328),(1410,7600761199080948351008),(1412,8080642294215360282803),(1413,1657386792527913033),(1414,1585329197416046624),(1415,986376289995956366),(1419,26296202859679909463449626),(1420,1585333594590093344),(1421,34759975013199154105229334),(1423,12765561280205473407007),(1424,16617195862012035674647215643683856399),(1425,127008023134358),(1426,562993938047434781),(1427,3800425643785434152982),(1430,12987489696179013943328),(1432,981886980864598043),(1433,1058448728715903038),(1434,13651153631026661310514),(1435,8043492068445533765662),(1436,14362542169),(1438,517946396431958042),(1439,684626312023171088),(1443,846853145309220564801958363154),(1445,10603716663),(1446,1819512526527094794),(1447,7564079388915934544008),(1449,14497276114),(1453,4612194984014454964272),(1455,129207784677578),(1456,56523923687580202316316702),(1457,927825092296556576),(1458,8043600154838469697559),(1459,1035914785915191329),(1460,11437373169657520209951),(1461,1058470171944542412),(1462,127008761307311),(1463,13577857593823336398878),(1464,1540278906819895321),(1465,4464634531777159290905),(1466,66194370617440249982484502),(1467,10738720922),(1470,127008761045158),(1471,8043708259925788049435),(1472,129204428857517),(1474,2535581007851665260734022372622370),(1475,13577366650333239771215),(1477,118761685434451),(1479,14430126223),(1481,508957341333971006),(1482,1657386792527667271),(1483,8043600158136333500446),(1484,127008090284185),(1487,1540278906014588953),(1489,119860592615502),(1493,1711436585662898236),(1494,2535600816102142132265419658395682),(1495,36574175471417386913234969),(1498,544759510679549847462653173908),(1499,12618036865563303231567),(1500,96768768680081),(1501,87971601793169),(1504,222108463186019),(1505,114852565094406983399596124),(1507,66498484090639526938230929),(1508,13577857593820316500016),(1511,127008090284182),(1513,3357663246472329019406),(1514,1010265462141132818458998226976),(1517,15503999151),(1519,13577839566227331530800),(1520,1657393389933232205),(1521,118761684885527),(1523,127005338452137),(1524,6899870500373311791134),(1526,53199119357155449502834830),(1531,96218408689806),(1534,702645112874147868),(1535,7969808679346279465096),(1536,8043618185727237677083),(1544,1053962173465026702),(1546,8634058125026035843231),(1548,11437499272096421175318),(1549,127007553347729),(1550,391858252256100374),(1551,13577348635934797389872),(1554,53199119357155448965939336),(1559,14020088505352482938909),(1560,932333094467485841),(1561,13651113095330943262770),(1562,1026938926433222798),(1563,8486430102296889712670),(1564,118208171548814),(1565,4612231004015917924414),(1566,262473514573395310948597170186),(1567,114363102478481),(1568,120407261962397),(1569,14020088512500852293692),(1571,113811198918822),(1572,113647513257681019443019806),(1573,8412701696994047139994),(1574,10551929453568162258958),(1576,11812593834),(1577,129207314809039),(1578,120407194837134),(1584,12617969311018801094687),(1585,62871706577752443885592712),(1586,7600896314770914394139),(1588,1504264403250921486),(1591,837768498281513018),(1592,96218006151321),(1593,12765628834750780792858),(1596,810742502202261534),(1599,13872496542763753201720),(1600,121510666354899),(1601,111061144649821),(1602,842269349196808334),(1606,810742502202212376),(1607,85772108242972),(1608,4612231016110411604030),(1609,102264782659642),(1610,15638143144),(1613,23576488605835282576695306),(1616,309521584070553923360387235865),(1617,968370137890807953),(1618,119857371389982),(1619,118209245347999),(1620,113261912137782),(1621,986391685037899935),(1622,14631010397),(1623,1053959970750283865),(1626,1053941280395296874),(1630,86871619870750),(1632,66498484158208914712928410),(1634,86871888592929),(1638,13208386729564038815782),(1643,96768767614991),(1644,224308023345251),(1646,1035941172315086919),(1649,127008760987814),(1655,936862535235526801),(1656,6862873393145009618976),(1657,85772108693537),(1658,544755279439118145865691332752),(1659,711654509138894875),(1666,11437373169657520111647),(1669,98967925956720),(1672,539805937133561809179447034001),(1674,96768768680078),(1675,101166882226237),(1676,14942425704639981224002),(1678,109415461452999943349174379),(1680,3383358),(1681,119855156953181),(1682,123617129618052973334986786),(1683,119856431865872),(1684,981870488190181403),(1686,206716307021912),(1687,8043744286519219970071),(1689,66497856833787026402918545),(1691,6715024718779040317472),(1693,55617266144289887205113992),(1695,6973711525362110013470),(1696,1053955570891857998),(1697,539769061058762446553242501160),(1698,128657491050589),(1700,837753103238774817),(1701,837755296490463263),(1702,13872987473606244515896),(1705,86871888822305),(1709,981886981401468955),(1710,981883686357368922),(1711,101166680875153),(1712,810742502202146832),(1713,10201563225),(1714,10469965917),(1715,113260167405646),(1716,981886981669904411),(1717,10469900381),(1722,86871620321313),(1723,128656685768782),(1726,981868291314917409),(1727,85772108431393),(1735,981888633891168346),(1738,1026938926433222801),(1739,119859250438202),(1741,1414234198319259698),(1743,842274297200484497),(1744,1040450275608486038),(1747,111229809129357253850562576),(1751,810742502202245148),(1752,842274297200484505),(1754,117657945636953),(1755,85771571306524),(1758,963872585039945786),(1760,120409073991837),(1763,117660227149882),(1765,14362214489),(1767,1053944579131293735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c2178a051299 0x6de0648489091a 0x229c3d884ab10b5 0x8142798871101e) (w 0x23cc49289131ad2 0x86404f83ed0126 0x135c20583ed0126 0x3240dc8195036e)) (q (w 0x5f43d44195884e 0x43422841b78fd6 0x1ec20e6c3a3039a 0x2ed2102c7f302fa) (w 0x5d417381cd061a 0x17d20e6c2051aa6 0x6dc190814901ea 0x24c6a98205039a))) (q (q (w 0xe8c0ba846907da 0x11940dc800b0812 0x10bc0ca80c50066 0x3240458489091a) (w 0x2c52b408b884e 0x22e064848d0116 0x656064848d0d11 0x9c14180850d09)) (q (w 0x23cc48f85d915ca 0xcc42586f7099e 0x18a45098807107a 0x1652042c6970e42) (w 0x13c456d41b994ca 0x1e5446c81150c66 0x98c13081b910ee 0x247c2ec854d0346)))) (q (q (q (w 0x18a45098d210df6 0x1ee20dcc6970e42 0x14d447f40918122 0x9c0dc83e70122) (w 0x2f46ba84cf11e6 0x297469086fb013e 0x2141f680930662 0x2c3f384070816)) (q (w 0x109c04f83ed0126 0xdfc1d184c1091a 0x297422083bd06b6 0x22c19881950022) (w 0x45c0648235018a 0x324220848d01b2 0x12c43f54085822e 0x17642ca826103ee))) (q (q (w 0x1a5c4f78a130e42 0x1fa43fd87f90c52 0x13540088a5d010a 0x8d419881950746) (w 0x31421383ed0126 0x200a042c08b0192 0xa8206ccca512fe 0x324042848d0016)) (q (w 0x2afc39a40858116 0x2ce4099408b951e 0x109c04f83ed0126 0x2d404280c30382) (w 0x107c0454085810a 0x122c25b89508117 0x27ac43440c9822e 0x6561b580988267))))) (q (q (q (q (w 0x31412489770fcd 0x45c1ad41b98682 0x81608b894e839b 0x254210cc1171219) (w 0x45c0dd4245822e 0x9d608b88f68377 0x113a13bc1170a01 0x45c61a42bd822e)) (q (w 0xc6608b896e85d7 0x27121a8c11713d9 0x45c4c44355822e 0xcbe08b832e86af) (w 0xffa1acc1171455 0x45c625435b822e 0xdfe08b858286df 0x255a1c8c1170b2d))) (q (q (w 0x45c6ca4395822e 0xe9608b898c8743 0xa921d6c11713e5 0x45c07642a5822e) (w 0x45e08b82b081db 0x10fa0a2c0950289 0x3074229808715d6 0x23cc0138365164e)) (q (w 0x95c50a4087899e 0x177c1828533146a 0x1d6c3fd89650ec6 0xc743fe81cb1006) (w 0x92449d8c790fd6 0xac6120824b049e 0x15c42998ad90ff1 0x19e45b785910ade)))) (q (q (q (w 0x1cbc3fd88030ffa 0x72c34b87211a42 0x243c63c8c5103ee 0x7641bf43d7946e) (w 0x6b469f811d042e 0x13dc6528d190f86 0x1d6c136857b0afa 0x1fd40e587e51232)) (q (w 0x6c43fd88030fda 0x1ff43f783d704f6 0x2146d041cb8bba 0xd2453843d78e0a) (w 0x13dc10143e5868e 0x21bc43f87ab0f9a 0x2d2c0c58191031a 0x277c1f24347868e))) (q (q (w 0xffe02e82ea87cb 0x18a4548876110f9 0x21d4202c3490686 0x6c1f2442390f2) (w 0x21d400d840487cb 0xd2202c85510f2 0xa8e41182a3068e 0x21521a3c4050846)) (q (w 0x1bcc151c01b0546 0x108e1038aee880b 0x1d3c3928ae910fd 0xd14211842590ee) (w 0xd1c15188790692 0xf9442a44239046 0x23c443643e58846 0xd141a183e50847)))))) (q (q (q (q (q (w 0xf9620286d910f2 0xf941918b6d1045 0xd141a18423068e 0x109420286d910f2) (w 0xa8c43c8349068a 0xc8c03684768547 0xa8c062883c8687 0xf5c13a89aa8547)) (q (w 0x124085815e868b 0x87610e837e868f 0x17641ae84270925 0x1340b943498ab2) (w 0xf9609084da82e7 0x6ea1acc4d106b1 0x81c05b8c850516 0xf361e183cc816f))) (q (q (w 0x2192202c18d09d5 0x1ea44348861175e 0x108e00d80931076 0x9a2212ca5b0901) (w 0x313415b8d05004e 0xa8c32f86910d5a 0x140c51188e484d3 0x348437d83e7125e)) (q (w 0x139427186ec885f 0x5f440144378546 0xdf41b882bc887f 0x103c20589ae857b) (w 0x163c10a81fc86e3 0x1c8429a84c715a2 0xa8c083810b0d2e 0x15641c1860a8883)))) (q (q (q (w 0x3144c344458aee 0xdc03683c68893 0x47c1408acf153e 0x2dc445784ad084e) (w 0x29143dd8065173e 0x6440c6889f11ca 0xd40c581750326 0x6c432884d1066)) (q (w 0xde04983ed0892 0x20da032c6230f49 0x1f1c41c84f71942 0x6340ba8065103e) (w 0x64c04983ed148a 0xa0606286e312ee 0xf1e140818b02c9 0xae606282b90e11))) (q (q (w 0x245c0ba8ca31a91 0x104c64985e7059e 0x21ac15c87a910d2 0xf1c432883b0e12) (w 0x314049801b0502 0x218402286f08573 0xb3c4328dbd13ae 0x7043d480a910d2)) (q (w 0x6c062883b0572 0x1140c88c70808b 0x168a022c1650de2 0x11408f809307da) (w 0x2da1e3c2b902ca 0x59408f83c700b2 0x2cb205bc281008a 0x2a42518b1b0a82))))) (q (q (q (q (w 0x2dc0e780d3195a 0x64c0c8818d148a 0x704022803502ea 0x24c1f682b902ca) (w 0x169c5904045818a 0x232c54b88b50f3a 0xfb45c38931103a 0x34c6568180816f)) (q (w 0xccc5714165839e 0x60608f8a1f0672 0x15a42b5835d02ca 0xfb4522818d0322) (w 0x62c0e081930126 0x31401a804500da 0x15845be428183a6 0xae40c0876a8573))) (q (q (w 0xfb403681d30502 0xda0c0c0450126 0x27744da8639016e 0x1bec380835f0852) (w 0x2cb40b284a30152 0x73c0698cad08fe 0x1b4140856f0302 0x6340c88175008a)) (q (w 0x64c04983ed148a 0x3140c581c1006a 0x109c08f8a1e806f 0x6427b82031156) (w 0x337442487d90f6e 0x64404983ed06ca 0x62c0e08035031a 0x1d4200cc037018a)))) (q (q (q (w 0x2ce404983e71382 0x59408f8a1f084e 0x6340c881750032 0x64c04983ed148a) (w 0x3140c581c1006a 0x1641524019806e 0x31455180370032 0x20dc5d7881e8033)) (q (w 0x1944198175105e 0x6406280350126 0x110c00a85ba806f 0xc5c33285911062) (w 0x26a4655862103ee 0x18fc41c833909ee 0xb3c308856f0af6 0x207c3e388051466))) (q (q (w 0x281c4e1890714fa 0xf9c37d86fd0dfe 0xdc2ab88370966 0x1940c9818d148a) (w 0x5d400c86e31066 0x31404983ed006a 0x2f6a00cc2a3008a 0x11437880358646)) (q (w 0x74c4b140378032 0x6438486f1006e 0x36f44eb4037818a 0x27c06182cf0382) (w 0x219463881710f52 0x21a401b88611076 0x1bc438480590036 0x108a00dc0c50032))))))) (q (q (q (q (q (q (w 0xdc00d81750322 0x6606280190e12 0x133401388f91459 0x12743b78bd3097a) (w 0x641518433094a 0x6942af88128037 0x643f34037833e 0x645818800808b)) (q (w 0x1b600c891280cb 0x10441a3889904c9 0x1bcc48985030c76 0x83a049c0190546) (w 0x6428f82650706 0xa8c56240a98546 0xacc4dc815c816f 0x6459940d38032))) (q (q (w 0x60600c8ad682cb 0x73e00c892f11c9 0x11bc0718d0b00f5 0x3d428a80988407) (w 0xec10182c1029e 0x1ff40bc87dd0642 0x248c265840b031e 0x22fc40b88e509ce)) (q (w 0x12e41f68499115e 0x80e0ba88e30432 0x6143fe87330fb9 0x80c3cb828182fe) (w 0x1bcc37a899b039e 0x73e00c8499115e 0xa0424c842f115d 0xdba101c0190f2e)))) (q (q (q (w 0x80c08e82771982 0x86425c8321032e 0x1b44175888c8407 0x1ff407a875d017a) (w 0x22ba15cc0190e66 0x29145ff80cd1612 0x2d4c24a82eb0012 0x11d400c80bd0da2)) (q (w 0x3140cb87330ffa 0x1e5c14088e50406 0x47469182b8819b 0x80c3cb88e5019a) (w 0x1f740bc87fc819b 0xb3c0be833c8407 0xa06270849911c6 0xa1a15cc17d0ff9))) (q (q (w 0x2c45b482b70c62 0x1a5a160c0190546 0x149430742eb8032 0x236218bc8e31b96) (w 0x366c1a043398a6a 0x19c305433d8472 0x227c4718dcb0a4a 0xf1e00c850280cf)) (q (w 0x108e4af8d7f07d1 0x162a214c019127d 0xe2c21b44438032 0x18441f48aaf0506) (w 0x195448386fb0c1e 0x57448880d30cb2 0x640ae40d38032 0x58600c816082bb))))) (q (q (q (q (w 0x58a0afc01902bd 0x6415941638032 0xace00c82b48507 0x133a15ac019056d) (w 0x6456642b78032 0x10de00c85268717 0x24ba224c0190d79 0x64296444b8032)) (q (w 0x113e00c86de889b 0x2e4a229c0191a41 0x6431244598032 0x11a600c862888c3) (w 0x1d3a235c0190de5 0x64524446f8032 0x11fe151862c88e7 0x18c2000c2a30001))) (q (q (w 0xa8c31944898546 0x641518ab08917 0x124e1518702891b 0x1ae224ec2a309f9) (w 0xa8c4e644ab8546 0x12de15186ba895b 0x189a25ec2a30cd1 0xa8c31544bf8546)) (q (w 0x133e1518770898f 0x1002268c01911e5 0xa8c5c244018546 0x135e00c89fa89ab) (w 0x99a27ac2a31759 0xa8c4d442678546 0x1f6151807c89f7 0x24920fec2a303f9)))) (q (q (q (w 0x6449344fd8032 0x140e15185b48a03 0x1c42284c2a31a31 0xa8c3aa450f8032) (w 0x145600c875a8a23 0x22621b0c2a306c1 0xa8c12a451f8546 0x147600c851c84ab)) (q (w 0x16da293c01912b5 0x64285452d8546 0x13c615184f08a17 0x1caa08ac2a30229) (w 0x644ae452f8546 0x150600c89608a63 0x117e151801908bd 0x25f22a1c0190a85))) (q (q (w 0x644bf45458032 0x154600c89828a9f 0x26b22a9c019134d 0x644e945558032) (w 0x157e00c89da8ab3 0x9b20e8c01903a1 0x6450e426d8032 0x159e00c8abc8ac3)) (q (w 0x196a2b4c2a314e5 0xa8c07b456b8032 0x15b600c893281ef 0x2b4a2bbc019164d) (w 0xa8c48a45838032 0x163600c8ad08b17 0xe222cbc0191551 0x6459243898546)))))) (q (q (q (q (q (w 0x141e00c85068b4f 0x28222d7c01916e9 0x6423d45b38032 0x16d61518c9a88f7) (w 0x2c122dbc0191555 0x6451c45b98032 0xcd600c83348b77 0x1e2216dc01905b5)) (q (w 0x645b145bf8032 0xb4e15182d28b9b 0x35a2e9c01916e5 0x6459b40d78032) (w 0x17d61518bd48bd7 0x3242304c01919e1 0x6461d460f8032 0x6415184868c23))) (q (q (w 0xa8c00c80a2890f 0x40600c81008147 0x9620b3c01902cd 0x645ad42598032) (w 0x99615182648c27 0x83a15dc0190575 0x64581420f8032 0x87e00c821e8c2b)) (q (w 0xbca0c4c0190311 0x762179c2a30032 0x6406d41d98032 0x75600c81d481b7) (w 0x4ba0f9c01903e5 0x6406c412f8032 0x188e00c866a81b3 0x1982312c0191839)))) (q (q (q (w 0x6457e46278032 0x1de00c80768c53 0x180a233c01908cd 0x641e246038032) (w 0x97600c825c878b 0xb42142c0190509 0x6406f42d18032 0xa8c00c808681bf)) (q (w 0xa8e00c8346810f 0x10ba134c01904d1 0x6469b43478032 0x13e600c84f8885f) (w 0x11200cc0190881 0x257c0e844418316 0x193a315c8af1a52 0x66c5a7858107c2))) (q (q (w 0x9410c84490f2e 0x2a8444684e90932 0x66e11a84970012 0x12641f0c99311c9) (w 0x5dc32a86fb09d2 0x314426819b0f76 0x195437d83e082ef 0x12640bb809f02ba)) (q (w 0x1f7409184e90406 0x34a091c15101ea 0x5f44718903059e 0x1eec062884d117e) (w 0x57604f80bd01a7 0x22340e78b8b03a1 0x33447284e70742 0x2940694177915e))))) (q (q (q (q (w 0x22bc0ae81770f76 0x3144268123023a 0x240c211412381ea 0x47c235899b0e86) (w 0x22320aec1230ffa 0x30e42c286d1039e 0x1ff408f815d0322 0x33431541238246)) (q (w 0x2a84213824500a2 0x1ff40e7888d06f2 0x2f42f08123026a 0x65c5e380cc82bb) (w 0x109c04c862b0642 0x57424a849106f2 0x2f43fe85e1039a 0x4d60918231026a))) (q (q (w 0x34a423a82570899 0x238c16780a501a6 0x31442687bb115e 0x35fc0b982da81a7) (w 0x1ff43a180c30cce 0x4d4091890301a6 0x1a4412b828281a7 0xfa42f2870705fa)) (q (w 0x238c15c82cf0502 0x30c27087bb0ffa 0x136424c809f017a 0x34c11a84e906b6) (w 0x34e062884d0246 0x112091c0f509a1 0x1a422641358e52 0x65464040698886)))) (q (q (q (w 0x5ce0c585e282bb 0x200a0bbc1790711 0x120a0c5c7c30b4e 0x27c0b0419587e6) (w 0x66e11a84d882c3 0x34ea0e7c4bf0959 0x94c12889cf074a 0x1e7400e803b00e2)) (q (w 0x200c0ba8cc502fe 0x13c401817d0f82 0x200c0bf879d008a 0xa061278044848b) (w 0xa0e04b83730399 0x1254141800901d5 0x91410c8175198a 0x7f2075c43f0f82))) (q (q (w 0x81c0224215842a 0x91602c8044840f 0x296a141c8f90b15 0x11215cc38107a2) (w 0x1bac235423f847e 0xc444de862085b7 0x224416787ac86e7 0x139c22c87ba8713)) (q (w 0x18ba1d0c7b10f82 0x16462a43e1897e 0x108e1278d7519e6 0x13e02c804f1ae9) (w 0x7041a082c503e5 0x35d46a98247064e 0x134c0e9817116ce 0x13c11e8a690f52)))))))) (q (q (q (q (q (q (q (w 0x13e3df81750f76 0x1663cb817f0ff9 0x110e2138277128d 0x112619483271ac1) (w 0x113a2f1c3230a55 0x135c21981890526 0x1bd4375863b06ca 0xff4235429388d6)) (q (w 0x147c13243fd86ca 0x18ec4cd82a31632 0x113e273881d1196 0x10e425b83b50915) (w 0x3f40e88541081e 0x74221cc46b0dea 0xf3c27e462b81ea 0x11ac36c840d07f2))) (q (q (w 0xe0c25f826487f3 0xa8c08384c511de 0x18b6273856c898b 0x18c625684a9078d) (w 0x147c04984a90959 0x24e235863b0546 0x2002319cd4b0fd5 0x10fa31cc7bf02fa)) (q (w 0x31401982cf086e 0x9040e587ea887f 0x171c38b81a7008a 0x2d9c2708617194a) (w 0x18f42f285f309ea 0x154422c860f0e5e 0x114c23085d30aa6 0xb3c65e87e50fde)))) (q (q (q (w 0x17743fe80330c72 0x32f421f817d1006 0x69e062817d0c72 0x1e6c59f84b30aa5) (w 0x323c65685588397 0x132c2758a44887f 0x174e2758d268b8f 0x171c25984050f35)) (q (w 0x61c0ba843f0ba6 0x114c37d81a70306 0x5d46208146830f 0x1120a3c1a7030e) (w 0x30c529418780a6 0x15143fe41a782ea 0x14418c87f9087f 0xb3c0be8cbd1aea))) (q (q (w 0xcc0a381a70c72 0x2fdc02244b3818a 0xacc0de8a928b8f 0x10fc348856f16ce) (w 0x12cc04f84610aa6 0x18e4167817d197a 0x3140198147034e 0x69e0ba8a62828f)) (q (w 0x12ce0628a0f1abd 0xc343e081ef05d5 0x94c6cf83410f52 0xa041a0456f8f62) (w 0x15bc64683270ba7 0x12cc0ba812d0f42 0x15be0a38d531aea 0x17ce14c828d05f9))))) (q (q (q (q (w 0xa82307c4270c55 0xa34027829b0aca 0x8f40f382e50532 0x314022824f00ae) (w 0x15bc6ba8147025a 0x17cc3078148809f 0x3d468841e7852e 0x109c1bb809b03a2)) (q (w 0xe8424c81e716a6 0x5d402787ad0132 0x139c2b78d751aa6 0x51c09687b10f82) (w 0xc8412387a8809f 0x35d46a98147009e 0x98427382a6809f 0xc843d487c1021a))) (q (q (w 0x91c6ba409b861a 0x81c3dc41e7828e 0x1f0427385e70a9e 0x79c0db83750f76) (w 0x1efc027809b02ea 0xcc09687b10f42 0x12cc6468253018a 0x6de6ba81471aa6)) (q (w 0x26c6ba81750ba5 0x3140198d530f42 0x79e0f680448137 0xb143d182f30f81) (w 0x1efc027827b0136 0x1eec0db812d0f62 0x1264368404f828e 0x16c3d683a10137)))) (q (q (q (w 0x51c096804f034e 0x4b62bf82bc809f 0x1afa0a3c1271a21 0xd442bf41a7898e) (w 0xec038807b07b2 0x6de01184b90432 0x21a426581ef0df9 0x200434388eb1166)) (q (w 0x91e27380ea83df 0x8444bc8b951a85 0x351430985a5066e 0x13bc2a888ab088e) (w 0x1cbc12388b5115e 0xfec6cb84530ebe 0x1bec36c84cb1746 0x14cc0f7845308d6))) (q (q (w 0x1040db896b0536 0xf8c1ec83510796 0x864038840b0842 0x4f405384990972) (w 0x3a409b80f10282 0x23341868273017a 0x94c410802305c6 0x31402781b103ae)) (q (w 0xe44e740a782ea 0x5061a0814b05c2 0x6de1938329139d 0x29c0db81270281) (w 0x19320a0c175009e 0xd041708d5d0072 0x13c0a084e71b1e 0x50627080a702ea)))))) (q (q (q (q (q (w 0xe40a780e50da1 0x7be1a083a503af 0x6ea11bc2370089 0x7bc5f6804f05c2) (w 0x5d41a084e1014e 0x14a42dd41ef809e 0x1362123c42704c2 0x31bc23b824703c6)) (q (w 0xc34193832914b2 0xcc270814103de 0xba20a0c0a7018a 0x6dc52c84770a1e) (w 0x31418683270652 0x6ea0f1c141014e 0x78c1a082e1014e 0x75a0f7c04f02ea))) (q (q (w 0x741188c2504ee 0x78c1a0804f03de 0x11940a341d782ea 0x318a0a3cbb50922) (w 0x51c10c80e704ea 0xe5403d4147976a 0x296209fc13f02ba 0x4fc25d81271a66)) (q (w 0x394070849106d6 0xb844c28147012e 0x13c05e80c50682 0x4fe0eb80a702ea) (w 0x43413082a705d1 0x6dc6378a590976 0xca42fe8d8f06da 0x75c09f830d064e)))) (q (q (q (w 0x29c06280330282 0x6ec4878044827f 0x13c09f8db105c2 0x31e2053c281014e) (w 0x3209fcdaf02f2 0x51e053814182f2 0xc4c03b8b810ff5 0x1f0c27b8b610c66)) (q (w 0x75e18a850e836f 0x1ff466281b70089 0x208409f814704a2 0x175209fc0a7009e) (w 0x200451a8c430e7a 0x14cc2ce87fa828f 0x9843fe814700ee 0x17941b682fc828f))) (q (q (w 0x1d7c3f9861f046a 0x6de18684530b3e 0x331431984f7028e 0xcc18f8221045a) (w 0x1f0c09f830d018a 0x7141954147814e 0x50409f80a7028e 0x13dc2b6413f814e)) (q (w 0x13dc0ea81b6828f 0x5043e187eb1002 0x93c1a08cc5018a 0x4fc1708175008a) (w 0x174a053c0a7009e 0x4fc17080a7063a 0xf5a053c04f02ea 0x125a064c3190192))))) (q (q (q (q (w 0x3b413b815d0012 0x2f411883ff01d2 0x14540bf879481db 0xb9c06689d50562) (w 0x291407583410482 0xfac4db80bd07fe 0x1140768cf5029e 0x6d4027809505c2)) (q (w 0x29c3bb832702ea 0x16041ee822e819b 0x26dc06681271482 0x53c00380030ece) (w 0x3b407485870292 0xc9c02280bd0462 0x6c40da82e1012a 0x29c3bb804f02ea))) (q (q (w 0x3b61118c50819b 0x53c1aa8341074a 0x6ea093c77702ea 0x7e05e83a5003e) (w 0x13c0ba81270652 0x11406680a70eee 0x12e405e8020824f 0x1ddc027817504ee)) (q (w 0x112010c127014e 0x506066813f86aa 0xde416f82190929 0x5fc3c9415d817a) (w 0x1d345e7890118fe 0x16fc22c84530932 0xb142708a4500b2 0x840ae80990bce)))) (q (q (q (w 0xb2c05e812701d6 0x7c19481410682 0x13c0ba8777019a 0x5fc401401f814e) (w 0x2f402740218f3a 0x3c400484948133 0x2604c804f02ea 0x5d40dd83290371)) (q (w 0x3360538777019a 0x2aec096859906dd 0x7d411c823d072e 0x4dc0e3820d0eee) (w 0x11412583411b62 0x12e407180cd035e 0x13c00f81750012 0x2604c80a70eee))) (q (q (w 0x7c07281e50089 0x54004833b009e 0x240728099092a 0x2642004c04f003e) (w 0x13c0048175048a 0x7e11c80448013 0x112027cc710089 0x2ee40224099933e)) (q (w 0x3361268044814f 0xb5a071c49907ad 0x2fa402240e583b6 0x12541ab849681d7) (w 0x148c10b8620824f 0x12ac2e185c5035a 0x4b62f88be109f6 0x4b420d86cd0acd))))))) (q (q (q (q (q (q (w 0x1d3416682c90c16 0x114c2a989c30e5e 0x1162096c4a105d6 0x222c46c84db1a8a) (w 0x25c09b8395040a 0x3c4074849904ea 0x8c038807b0016 0xc9c65a82e304a6)) (q (w 0xcb2078c1750652 0x136417e88ad1a8a 0x1d41cc81cd08c6 0x240e0836d0016) (w 0x218c18680c51096 0x32d412988df0642 0x23744b58329064e 0x4e401d80f301d2))) (q (q (w 0x8c0788143027a 0xc9c1948cb505c6 0xb842e9402382ea 0x20840ba8039196a) (w 0x2c06e40398046 0x2c00e80e88017 0x1d66af81168017 0x53c03a82750015)) (q (w 0x5d46af8cb5012a 0x2e01c80231042 0x1be13a80e700dd 0x1bc00e8ac31849) (w 0x94401c8175029e 0x208400582e1196a 0xd742ae406f8046 0x11ac46786d907f6)))) (q (q (q (w 0x222c46c839b03e6 0x1ec020840b072a 0x1bc04b80e1184a 0xb8446e8cb504a2) (w 0x7040ba800b058a 0xe401188210012 0xb6400280728017 0x1164205888b00aa)) (q (w 0x31046a288d90996 0x5f43fd8caf02ea 0x2c3dc846b1336 0x100c44540058012) (w 0x236426584590816 0xd744cd8caf1a8a 0x212c23586eb173e 0xf2400481c1018a))) (q (q (w 0x13401d81751882 0x1ee40be87fb000a 0x31046a240058016 0x266c46c841f0996) (w 0x5d40bf87fb08d6 0x70454080050f2a 0x63c3dc40058012 0x198c0c287950306)) (q (w 0x2362002c0050fb6 0x1e54002806d083e 0x2a0444e400b831e 0x17c04281708047) (w 0xee36889908073 0x64446e84a1113a 0x3494306406f8932 0x170c06f85110b62))))) (q (q (q (q (w 0x237407784af0926 0x233c00288bb102a 0x2a039c45b11b2 0x2f8c0e8400b80de) (w 0x28fc46f406f89a2 0x1cfc5a9842700eb 0x212c431826105d6 0x12245a6407b818a)) (q (w 0x1ee03d88dc812f 0x109c175873f00e9 0xbc5868c3c80eb 0x12a41e9821b0a06) (w 0x186c0c0806f095e 0x179c22586290a16 0x34445688df1a8a 0x2d4c213807504ae))) (q (q (w 0x2c3fd80051176 0x114c3af86fb11ba 0xb34306407580f6 0x14bc09d84f500f7) (w 0x295427b84af0952 0x20542f385550b4e 0x1d7c3a680051176 0x237c27b81d708a6)) (q (w 0x31442580750fb6 0x157c445407591ba 0x1446c81e901bb 0x37e03a84990662) (w 0x236428085e711bd 0x126446e80df119e 0x4740cd407580ea 0x13846a287db08ee)))) (q (q (q (w 0x237c00283c70aaa 0x104c0398b0c81bf 0x12b4355853b149a 0x37c5f084af0952) (w 0x212c00288bb11be 0x236429f88dd08f2 0x1d3439786fb01de 0x233c2348a9108a6)) (q (w 0x24a039c075018a 0x114c37d89e514d6 0x37c27488ac81bf 0x126425783d71116) (w 0x212c00288bb102a 0x237400587fb018a 0x37e431807300ea 0x1041de896d1159))) (q (q (w 0xf5c06489ab0432 0x1b42af840b1116 0x2c3fd800501be 0x11ac31d886300e6) (w 0x126406e40df91b2 0x8d405e853d15f2 0x1cc03a88d9000a 0x131404984d081bb)) (q (w 0x13f431d86d909ca 0x157c209846b095e 0x1445d88151116 0x11d43ed40e191b2) (w 0x109c4ff80f501fa 0x12640028af90a92 0x1c1c32f816107ae 0x12640208d4507d2)))))) (q (q (q (q (q (w 0x22b407083d70192 0x1d403980df01ba 0x314425800511ba 0xa82039c00b0ff6) (w 0x120c03ac04106ba 0x1bec32f89b5189a 0x1446f8aaf0e0e 0x1cc44e80b1115a)) (q (w 0x2c3fd80c51096 0x326039889d1502 0x236406ec41309f9 0x14064888b1a8a) (w 0x1be418780e48193 0x1bec4068373056a 0x19544d289c30d1a 0x1ab458b86570cb2))) (q (q (w 0x1d7a06fc2610162 0xc441f040e588a6 0x237416682c91886 0x37c082810901ca) (w 0x227443188df0196 0x212c00587fb00e6 0x205445d8005018a 0x266c37c88dc8197)) (q (w 0x140658b690d1e 0x314425886304c2 0x1cc44e800b0ff6 0xf9c1c08a5a8197) (w 0x2c44d88c6101bf 0x1bac58b851b004e 0x9845b4868f1336 0x1445d88151502)))) (q (q (q (w 0x1fec062884b10c6 0x13cc039889d0016 0x8a072c8df0196 0x101c445402380e6) (w 0xf9c1ae83f30816 0x19544d986fb0906 0x39e02080050cb2 0x266c63080df0905)) (q (w 0x1ab4084846b0dd6 0x2c4002802301ce 0x2c3fd8073113a 0x212c43188bb102a) (w 0x237c06584f3018a 0x120c1c083e68047 0x37e27985110b16 0x2034188830f0c69))) (q (q (w 0xad40ed80df00fa 0x269434689b30df6 0x313432b86590caa 0x237c06580e50046) (w 0x22ec40a886304c2 0x1cc44e80b1000a 0x2c3fd80c51096 0x9fc27086f88047)) (q (w 0x65c190811d11ba 0x1cc44e80c5000a 0x1f6a065c0c90046 0x195437d80cb1516) (w 0x212c44e80050d5a 0x237c00587fb018a 0x12841e340cb80e6 0x2374039889d000a))))) (q (q (q (q (w 0x65c190827e81bf 0x37c27084f70fb6 0x8c46f80cb01ea 0x92c4664023818a) (w 0x52c1118cb50416 0xc8408e826f0612 0xd02065c19701a2 0x3b206fc2e30496)) (q (w 0x65c06f8cb50492 0x5240a58095008a 0x138427b87db032e 0x27d41b684ba812b) (w 0x32d4022824b041a 0x31404a8329064e 0x138427b87db0196 0x1409180c90046))) (q (q (w 0x212c039889d0162 0x237c00587fb018a 0x25607a85ae8047 0x324383865f0d5a) (w 0x2c4011800507d2 0x2c3fd80c51096 0x22745408073113a 0x373c15a400b80e6)) (q (w 0x118415b86910082 0x1ce00580908047 0x151444581ed119d 0x1cc00288d90abe) (w 0x2c3dc88dd059e 0x2e02280c51096 0x1632039c10709a1 0xad2016c02d005e)))) (q (q (q (w 0x11f4267409184c2 0x321402240c9815a 0x37e56780448197 0x112072c2010089) (w 0x2f6c02240e786fe 0xadc375819481db 0xdfa077c06d08d6 0x9e2078c21d064a)) (q (w 0x3ce218848b19b2 0x109207ec487086d 0x1bac1c0802707a2 0x16cc26882b7078e) (w 0x203c453806d08d6 0x202c15c411789f2 0x3bc1e3806d110a 0x120426882b7004e))) (q (q (w 0x112091c46b0dd6 0x72402241378476 0x1bac09184828277 0x135c3f9412388d6) (w 0x4f63f887f90fde 0x12b20a0c4e1078d 0x13bc20888970db6 0x1b44d986d711f2)) (q (w 0x50e234846f078e 0x5260918c370b65 0x52e27c898b1105 0x1140a7c2491701) (w 0x57c01783fc82bb 0x10445db83df0092 0x197c4d986d711f2 0x11a423783c700da))))))))) (q (q (q (q (q (q (q (q (w 0x19ba0b0c36508c2 0x57a0bec1c30912 0x18ec2a088c50c8e 0x11b20c0c46b0dea) (w 0x19b426380490212 0x306415a82cd0386 0x656230869104c2 0x21aa048c0b10121)) (q (w 0x6be42d8dc70896 0x12fc2da826515b5 0x201c0b0883e8363 0x58605888450162) (w 0x6d606482831619 0x1b20a4c1610291 0x26fc14241618836 0x6e66e38626836f))) (q (q (w 0x70e250847b08bd 0x22bc30c85050f19 0x211422f88508393 0x15c409641d59092) (w 0x2374209850683af 0x224445988e311aa 0x796239889083c7 0x62a0f7c0b109a1)) (q (w 0x49441f418b8bba 0x1be444841258162 0x21c4484201961a 0x128440d820591aa) (w 0x109c17c420b8246 0x326064858a841b 0x14ec10bc48b0e19 0x86e69688c68433)))) (q (q (q (w 0x87627e83f1081d 0x21a441d8b190125 0x11ac4cd8a6b10ba 0x139c22788528127) (w 0x57c268821d0d0e 0x87a10ec46b0c76 0x12a425b421f8932 0x248c39884728443)) (q (w 0x217443488630df2 0x35a453584e7155e 0x1842083c10d020e 0x702111c70f07e2) (w 0x371c55740e381c6 0x103427984c8845b 0x197c36c821e845f 0x87e230846b00da))) (q (q (w 0x109c2ec82170a6d 0x85e2c484e109b2 0x1bec03e822f0b15 0x8e6077845309a2) (w 0x37642b80dd10c9 0x214447580b10471 0x238a123c8c71036 0x87a100c6f90402)) (q (w 0x1284630421f882a 0x12a42fa4249884e 0x9361178b19096e 0x183455281dd04b9) (w 0x282c12686711a4a 0x66a0eec2610bce 0xf1c26884e101ea 0x94e1ad81c084a3))))) (q (q (q (q (w 0x256250809509a1 0x1f426842738162 0x9d4055848a84eb 0x9ce13981c084f3) (w 0x13b213dc19b0381 0x18540e0427f8c06 0x173c2228a4c8507 0x133417d84e30ba2)) (q (w 0x1d340158029163e 0x2a4423586f508a6 0x1acc1dc428d88d2 0x16d402581010c82) (w 0xa66024815e852f 0x1cbc25484af0925 0x114c06e855f0537 0x219442b841310ba))) (q (q (w 0x1bd4086821c81bb 0x16b42c8421d88d6 0x107426c42a783f2 0x15b430e84e105da) (w 0x2c3215cc0f50bce 0x94a16bc413098a 0x112129c09f0162 0x126427442df87fe)) (q (w 0x102c62942e195c2 0x126403742e38e6e 0xeb2172c4e70896 0x145c28f405d80ba) (w 0x157c14d84fc85d3 0x62400d429b88a6 0x1b6431d84d706ca 0x6e23586f50dd6)))) (q (q (q (w 0x1242bb84a51269 0x70426683fd02b2 0xebc47c81898012 0x240e0836518e6) (w 0xd2c1e8849285db 0x564079851885e7 0xdc17685770762 0x2a4423586f50db2)) (q (w 0x240e0843508d2 0x224245808c81e7 0x18ec0b184850092 0x3cc0c440898dd6) (w 0x128400d82a9176e 0x114c37d80090382 0x6e23586f50dd6 0x22ba046c3710acd))) (q (q (w 0x242442b40f38ad6 0x40415184be82b3 0x13f41d7863b0152 0x564431846b00da) (w 0x2a642e880910ae 0x157a080cb5f09b5 0x5641b28087036a 0x1bec42e886110ca)) (q (w 0xdc23586d908a6 0x207201bc4691522 0x6840d28815066e 0x8e411780c8810f) (w 0x201c42982851952 0x1bec41f88451076 0x32623586d908a6 0x6260ed819f02f9)))))) (q (q (q (q (q (w 0x40e44581030f9d 0x6d61f38aaf0dcd 0x9d437d824d1169 0x2794453880f08a6) (w 0x76e4f288b31106 0x114c26886fb020d 0x76c42d8857057a 0x9e403e8298820f)) (q (w 0x203c45388b5049a 0x114c37d821d1166 0x3140edc46b0c76 0x2dfc17288928533) (w 0xaa60a882991106 0x202442d809310ad 0x31408382a9057b 0x220c11c88b4820f))) (q (q (w 0x8e64f2880f114e 0x8e46e380ef10ad 0x41e08381c10162 0x210c41f821d1075) (w 0x41e0628107043b 0x2dfc082880f0329 0x54426889e51ab6 0x6a4164825c8473)) (q (w 0x22140bb82e50636 0x1a8433682991122 0x84c014851f098e 0x35c59e84510342) (w 0x11a43468557021a 0x220a06bc0ab04c2 0x2c40e080d703b6 0x41c2ab80c50472)))) (q (q (q (w 0x12fc132863081af 0x29ac151809300e6 0x21a442d88571632 0x18ec06b885d1012) (w 0x314229846b0df6 0x35e062821c8127 0x1e3c0ee40938126 0x93c0ff827d0e26)) (q (w 0x10423f823b0cea 0x6840fb82130052 0x54459e845102be 0x1d7c3a686fb0156) (w 0x1a34235863b0eca 0x23aa083c04508d2 0x104425685e90bda 0x175c1fd82550a9a))) (q (q (w 0x1254213835d0586 0x284c23586d90922 0x17a4475417788d2 0x296c28884b70bae) (w 0x86c208881700fa 0x12642af806d078e 0x4240ad83f902ee 0x98404f8557020e)) (q (w 0x284c3b2874d043e 0x5642b4410788d2 0x934245804902be 0x2c64404885d10d6) (w 0x11ac37d863b0db2 0x41c43480ab08a6 0xe3a083c0b10382 0x6f40cf823d032a))))) (q (q (q (q (w 0x11c0828045056a 0xadc268868d0082 0x5de2ab826108d2 0x98c245824d10d5) (w 0x93c11e81bd056a 0x12402380450f0a 0xadc37d868d0082 0x202442e845308d2)) (q (w 0x41e083817710d2 0x98413888590ba9 0x1142348a1310ae 0x5de08380b10382) (w 0x9c08282cd02f9 0xadc268844d056a 0x984234868d02ee 0x41c44888571016))) (q (q (w 0x8d459141078aae 0x41c04f80b10382 0xd0c50f41778126 0x91a0bec0c5046a) (w 0x5f40e080ef0942 0x24c06284d101ea 0x13840cd8dc681df 0x134427e806d01ea)) (q (w 0x11404980ef02b2 0xe42077c177020e 0x66c54f849909fe 0x2540e0823504a2) (w 0x54426880f518ca 0x41c0bb80ef1122 0x62415a40ef8126 0x41e1308c19020a)))) (q (q (q (w 0x27c06281ab179d 0x5de07780c5036e 0x5dc13a824d10a5 0x20fc42884530df6) (w 0x3bc403883b108a 0x2ec0db4177818a 0x31404980ef02ee 0x1f2406788528127)) (q (w 0x134404a8c0081df 0x24a0bbc8510382 0x2242049c04503da 0xd740a9417d894e) (w 0xb3c2478a328313 0x22cc3d888b50bce 0x2694081419596ca 0x295a081c9c313c2))) (q (q (w 0xf0c57f41a980a2 0x31841e78a5a8357 0x1bac361845906be 0x2cd20eec02f08d6) (w 0x338c16580210a66 0x6f419e824b049e 0x284c31e82c50122 0x11a4230844d0d1a)) (q (w 0x2c40ba815104c2 0x240e080c50066 0x21ac2f380fc83db 0x215c43288691b8e) (w 0x240f6885d1012 0x79c06280930066 0xe941a040fd808a 0x740388c250272))))))) (q (q (q (q (q (q (w 0x1c608681b2803b 0xad416281bd0679 0x18f4234868d089a 0x126c05b413988c2) (w 0x137c213862518c2 0x16441d183a70a96 0x2c40d182f10b2a 0xbac390846b0dd6)) (q (w 0x6ce082810901ea 0x29140108a8f00b1 0x1da2010c241049e 0x2f6c17885330366) (w 0x7041758721000a 0x345a0d9c0330012 0xacc17b81ed858a 0x8f411d81bd03ee))) (q (q (w 0x2c40ba846d0082 0x118431e84690d1a 0x31401980090382 0x2c40d9813883ff) (w 0x1cbc01081ff02ea 0xcc00481c108a6 0x140a881e7018a 0x7720d9c093008a)) (q (w 0x2dfc4538c690c32 0x55408681b31662 0x8409c81a303fe 0x114c235872f0db2) (w 0x2c40ba8151000a 0x240e080c50066 0xd402281e70126 0x112010c0fd008a)))) (q (q (q (w 0x840bf87850182 0x109c26e40218126 0xbbc1d185d9150a 0x1bdc0978ae905e2) (w 0x28a01ac0f51092 0x5dc4df815b091a 0x42401a84770382 0x213440388450016)) (q (w 0x11ac31d84530ebe 0xbac39084691426 0x31442980210a7e 0x24e3248408806b) (w 0x20fc5c3857110a1 0x2ba40fb83a30126 0x11400586f7025e 0x1cbc062884d1092))) (q (q (w 0x84175872108a6 0x1a5416a40938082 0x7cc4bc80a303be 0xe2c42889bf17be) (w 0x57c04984770382 0x2c42985a5006a 0x1cbc42688451092 0x11ac31d84530ebe)) (q (w 0xd601080c50a7e 0x20c144857507c1 0xbd42ec85d50692 0x18f42348a131522) (w 0x702041c09f08c2 0x11ec273849900de 0x210c6008853085e 0x235201ac0c5006a))))) (q (q (q (q (w 0x8446b85a50572 0x11a450984530ebe 0x175422b843a80df 0x1bc29a80938bb2) (w 0x284c058807d0dc2 0x984082810d08d2 0x7e4233406f810e 0x14d42ea82870b52)) (q (w 0x306415a8489020e 0x284c346808700de 0x984082810908d2 0x11a450982610ac6) (w 0x1064200406f8042 0xe8c26d84e109fa 0x1d7c19b85930a8e 0x1694175872108a6))) (q (q (w 0x7e416085828183 0x1a3406082f105de 0x254082810908d2 0x3d405885af093e) (w 0x16bc005808703e2 0x16bc6e580f50162 0x1bc23b81c10162 0xd4005853f018a)) (q (w 0x164a037c0f50042 0x13f458682ef076e 0x1bec36585110d82 0xbac39084530ebe) (w 0x2c2c03e85a5114e 0x2cc46b4880f0b4a 0x434084806f1236 0x84229872f0016)))) (q (q (q (w 0x179c2be807a80df 0x235c187862f11aa 0x24c29a88d1116e 0x7ec25f80010dba) (w 0x98459e82130342 0x314260847708a2 0x11a450984530e9a 0xb9446b407b8382)) (q (w 0x1a1c1e340c19156 0x20c31784990af2 0x175428f854d0512 0x2cf429a821303f6) (w 0x284c548845104c2 0x12a041c4d108d2 0x190c2888b0d15b6 0x164a025c47f0916))) (q (q (w 0x229c025802b0052 0x1bec2d282e51616 0xbac39084530e5e 0xae235863b02be) (w 0x12a421e82e90959 0x1504475845f095e 0x20c01588b51196 0x1ab437a800b010e)) (q (w 0x1344055846b0c76 0x239417288ae8107 0x2ac03d80c10106 0x1bc35684d10382) (w 0x11ac31d800b0a7e 0x318201ac021006a 0x128415c8257041a 0x169412788d50272)))))) (q (q (q (q (q (w 0x22ac46b88d10f26 0x5fc0ba800b0a7e 0xcc0e080b1008a 0x11ac37584530ebe) (w 0xd400484691426 0x1be0868021018a 0x137c0fc83a30a4d 0x17540cf84270582)) (q (w 0x98429a80910bb2 0x31401980090382 0x1ee082810901ea 0xb2c448839519dd) (w 0xd941fb852b0492 0xcc0e0815106ba 0x20e07a80c50012 0x153c03b830f0bed))) (q (q (w 0x148424d84a10e8e 0x20c5a386c30d6e 0x1bac01981c10162 0x1ec082810d08d6) (w 0x24234868d1426 0xfdc0354077818a 0x240e081f118c2 0xe52035c0c50066)) (q (w 0x109c67784d909fe 0x1b0c630888d06ba 0x1644718dcb0226 0x1ec03580770406) (w 0x114005853f02a2 0x1bac01981c10162 0x11a4509868d08d6 0x8406280350012)))) (q (q (q (w 0x356a035c06f01ea 0x35a440788a703ae 0x1bc03580779662 0xd400480330382) (w 0x7fa035c10d018a 0x242037c793049e 0x11a43468b3d14ce 0x1ee058846d0082)) (q (w 0x9041278da70f35 0x1bc229872f03fe 0x11401a806b02fe 0x85c58640358042) (w 0x98408083c31112 0x41408480f507ba 0x114c37d88d11026 0x2222035c4691426))) (q (q (w 0x235413983cd05c2 0x31442484530df6 0x234407a806b0042 0x8448d80c51092) (w 0x9c415d406b806a 0x27c0ad835918d2 0x1be1d1846b0db2 0x2fdc522816b04f9)) (q (w 0xad402081bd0a62 0x1d94397806f056e 0x7dc13084690d1a 0x20e24f804a80df) (w 0x5240cf8893110a 0x70462680910daa 0x414084815100de 0x18ec3b286fb00d6))))) (q (q (q (q (w 0x11a4346846b0db2 0xe8c0a78209018a 0x3d408083c10786 0x1be01a802107ba) (w 0x223413c824d11c5 0x1bc40b88bf11ca 0x3d401a81010786 0x1d9437d83dd0212)) (q (w 0xafc305406f8042 0x28fc2f380bd084e 0x1ac6ad81950ae2 0x11a450987650e9a) (w 0x35a45988261018a 0x3132043c10d00de 0x70469781170106 0x35a440788a7010e))) (q (q (w 0x424086806f1662 0x18ec3b286fb020a 0x12a037c0c508d6 0xa1463488f10706) (w 0x4041d183c3107e 0x201c4268c0110a6 0x1bec36c806f108a 0x3141ee876508d6)) (q (w 0x42407a80350042 0x8c42e6404b820a 0x66c00684e104ee 0x174105406f879a) (w 0x8403781c10162 0x12bc2548a4c80df 0x1f438680a30a76 0x203c2348a9103b6)))) (q (q (q (w 0x15c45f0810d114e 0x28a041c4530e5e 0x2f8403e80830b16 0x203c4538d5b0ae2) (w 0x16240378b311ad2 0x1ac08680fb01ea 0xd402584530e5e 0xb8c0db406b818a)) (q (w 0x300442880bb0382 0x12c22986fb00d6 0x13f2025c035018a 0x25a035c41905e6) (w 0x2ac0d080290426 0x2ca014c451167a 0x12a416984af097a 0x15c43058c7f17c2))) (q (q (w 0x201c42288510d16 0x11c4064406f818a 0x204188806f08f2 0x214c0fb82fb0d32) (w 0x1cbc1ee814f0412 0x213442487650e9a 0x11ac31d815f0052 0x1624025802109a2)) (q (w 0x89a037c0c5006a 0xf1c27085810b32 0x11dc11a853d0932 0x494171885080fb) (w 0x10403e81c10162 0x1bec31d809f02be 0x1bc229846b09a2 0x1be01a804b018a)))))))) (q (q (q (q (q (q (w 0x14b203ec2e510a5 0x170c27184af0486 0x1cd456d85130b92 0xfb41468297083e) (w 0x1bec42880d70ae2 0x211442487650e5e 0xa44218541100e 0x1344235863b02be)) (q (w 0x20606285890042 0x20405682930301 0x2114403884d1086 0x18ec0af80291092) (w 0x84062846b09a2 0x1bc02580350b12 0x27c1ff88828053 0xb941ff88928103))) (q (q (w 0x206268809f0102 0x1bc05881c103b6 0x20e02580c509a2 0x70c062807d0381) (w 0x2114426884310a2 0x8406280831092 0xa6014806f0096 0x582025c1a50431)) (q (w 0xa4022406f895e 0x6ec01e81448053 0x93c21187770892 0x5d409c81750496) (w 0xf60a780c50066 0x15cc01e80f500f5 0x240e080b102a2 0xcc13083dd02fe)))) (q (q (q (w 0x31a201ec045018a 0x235444484a103ba 0x1f645b881311a2 0x22442b8812d1125) (w 0x704063880b110a 0x1b6406280330012 0x15dc446408388d6 0x2c403e80831b96)) (q (w 0x11ac36c80330382 0x1740aa80c50012 0x13cc05b405d81ea 0x4e446b845504be) (w 0x12412786c30902 0x22243c984a108b2 0x22dc40988d111aa 0xcc0e080b102ea))) (q (q (w 0x2423586eb02fe 0x22409c407d818a 0xb2c448824f06ca 0x2c40ba81511036) (w 0x31401980090382 0x4b466e408388d6 0x2401981c10ae2 0x86c405888d018a)) (q (w 0x21e25081130d86 0x114c3a6807d0106 0x2c4236846b0dd6 0x31401980090382) (w 0x48422186248107 0xeb447d8a5706ba 0x17423680410106 0x240e080b102a2))))) (q (q (q (q (w 0xf426080c50066 0x11401a80210052 0x4e41278070806b 0x5d4130804500f6) (w 0xd401981c10162 0xf606280290012 0x70408680771235 0xa400480350066)) (q (w 0x224202ec021018a 0x70440d88c704b2 0x20c03e80870012 0x11ac37584530e9a) (w 0x240e080b108da 0x232038c0c50066 0x235c36184e706ba 0x1bd445588d50942))) (q (q (w 0x2c4236804108d6 0x31401980090382 0x1a640f682b280ef 0x8ec11e81f7037a) (w 0x70203dc4690d1a 0x16403ec00903ae 0x1e3c3bf82cb0f3a 0x1c403b807b049e)) (q (w 0x1040bf817502a2 0x240e080b108da 0x17402280c50066 0xa401a8021007a) (w 0xadc66b82b48053 0x13c201ac4690d1a 0x2c3408a83fb0706 0x215c05481590c4e)))) (q (q (q (w 0x1b6422986fb10ba 0x122c0ad886508d6 0xe74016883b0156 0xd9a01ec80910c6) (w 0x21841e28ccd070a 0x64049405990c6 0xfb402c82ad0bb2 0x131c36e86bf007a)) (q (w 0x202405880ab0002 0x284c548883b10c2 0x218c1ce802d08d2 0x163c13182148003) (w 0x109c1d185d90b1a 0x216c27084d909b6 0x20ec42b80a9161a 0x11a450984530df6))) (q (q (w 0xe7443282eb0e42 0x840148863018a 0x2b6c1c284f08033 0x122c08a83c5199a) (w 0x290413181bd0b6a 0x202442e84c10046 0x11a454884530df6 0xadc020839d005a)) (q (w 0x8e1f6886110c6 0x138c13284af0bf5 0x144c56d87350986 0x1cc3a385b5097e) (w 0xfb4011885b04ce 0xb400082b70032 0x20ec404885d073a 0x284c22986fb10c6)))))) (q (q (w 0x219401080c508d2 0x882000c0f50052 0x169422588691616 0x84430885d10d6) (w 0x7341e5802910b6 0x42c24582bd02ae 0x7043d4885b0bc2 0x2c405282530156)) (w 0x218c41d8809013e 0x219406284530e5e 0x6600080f50052 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,70729023424444385529683995),(2,15704342561),(4,1761313),(5,1917034),(6,1277980),(12,70729023424398755729989655),(13,38217759305424247794047677438665941018),(14,53198639728297634660753550),(15,11812552870),(16,15503671327),(18,120410952818802),(20,12482732063),(21,296761949493026067002050103541276715728914),(22,58830448975883),(25,12214255649),(26,53199192671194951473946646),(27,38219483515742835910918055180680560671),(28,950373332574011551),(29,972895727750733977),(31,97317450596494),(34,174),(37,513468638280433674),(39,10738720921),(49,1058466323385409711),(50,711616575249317918),(51,7627032831783261316381347590643734),(52,63473070155292609173970966),(53,61147003124512628533347503401092096032),(54,5906235424),(55,66528037380128),(57,409845160357314579),(58,1053962173464240143),(61,435807790236659643964312469526),(62,309521583996816497656566399009),(64,65894390057121803019739162),(66,14161666199),(69,37783101309053011197427729),(71,199018853261347),(74,8080218887670598983702),(76,15637749902),(77,14429577305),(78,1908873),(80,34760011924706101771321366),(83,11812544657),(87,102816082419832),(95,13208765039629923311714),(96,69521278376587312035520538),(98,183),(99,12322934004626561294350),(101,102815948292238),(102,11879653521),(103,12987070844371237863453),(104,120409074057373),(105,118210050277488),(106,981902930159812767),(108,8043492048657747632158),(109,1053929183887818782),(110,510087515811526277630972608544),(111,1532077),(112,70729761051008010191036447),(113,127007485272150),(114,12550774955),(115,846779545558401138),(117,842260001467932702),(118,1892578),(119,106392187443558265813123104),(120,68613440133636077340803186),(121,579421832443434104232287133722),(123,1012721392360838498943123038222),(124,299615342713873994420368801832),(127,1058466322848080014),(129,1032512722525215793708379258939),(137,12618117938602933084182),(145,7600454922966447415318),(147,968387732626915470),(149,981902928750305422),(150,2535600816101957642308332955123745),(151,4612203994514123972650),(152,990912328102273181),(153,108205723553268118529196070),(154,129205166981262),(155,11812552846),(157,15503532199),(158,569518312424578215683681878046),(159,1474737),(160,14831779872),(161,2535583481011882170359681764605984),(163,563016481593196573),(165,846820508149536170096974290966),(166,129205167054999),(169,846816880043695580120248672326),(174,1925293),(175,1288047087694594062),(177,1288046537603203086),(178,129205167079578),(179,563012081130143773),(180,792729752423358606),(185,119861197267103),(189,932347938948333688),(190,927825092095434830),(195,10671497359),(196,846816880670992988658742263895),(197,927828395126161438),(199,10671562897),(205,990912328974418034),(206,842269348995481720),(211,179772432990218),(212,1058466322848465041),(213,1058472920723611823),(214,14905419600110310195234),(215,981902378993664032),(216,479136349998588107522163161915276677734410),(218,12987489725868378095648),(219,117661570089014),(220,963883582437670944),(221,12081004712),(224,1753174),(226,103916399476766),(228,12987489691781168816160),(229,5608458773932340879376),(231,30226244885683268952932362),(232,50583642456090),(234,569507428771373394846848303136),(236,4612231017211802509372),(241,8634112174270958207063),(242,7600599049153666572370),(243,1892559),(244,127008761372879),(245,8375664084311025746090),(247,391843406298734618),(248,14362312793),(254,261232970529128458),(256,1585380324706803744),(257,86871888494625),(258,38219483352334750725247834153239699478),(259,15772115115),(263,481935193277063238),(269,25233760344),(273,856692290581868048629763358735),(274,1040418382992457758),(276,129207784317098),(277,6369444191570174390306302847287351),(278,106393368170289171337265184),(279,1585335793613381664),(282,120410953375858),(283,96768433111182),(287,11409866894),(290,1302671),(294,123323420671536547930693664),(308,8782565635006407006921444039057430),(309,111229809129357254522101808),(310,4612231016111888105551),(311,102816485367922),(317,990912324880449622),(319,579425459663894030720105799722),(320,1450129),(321,117655864999968),(325,102816485294234),(327,986391685037899933),(330,102816753819818),(333,2515318406498379772378627927826464),(334,711617125005131806),(335,96218677321873),(336,1053962173465280654),(338,1058472368820052110),(339,13356005718149585920045),(343,1017933926738837618),(344,797233351915683870),(346,1396146124410372118),(347,17594266599438),(348,7708231791210006797421539622346779),(357,86871083253793),(360,8043298378478862655513),(363,3925385819705789055908942782879184890057973787),(364,113810125013137),(365,343),(366,109412029908202684592807978),(367,14430101654),(368,106393552768328251789140000),(370,7932662951678455308314),(373,416),(395,1693471115353915448),(401,129208120270962),(407,12685107368),(408,15705333875),(409,124808731189362),(410,70730646598314587626815536),(411,4612194984015730008106),(412,1053905542240329827),(418,1040453024387555530),(419,981863889711595552),(422,85769960300575),(423,127005338452127),(425,1058470169796796570),(432,67797402372312751034125638329254379530),(433,1040434330005135475),(435,1468220762757857351),(436,127008761372831),(442,6936818041613542752371),(445,103366957998188231465033759),(451,846820507706706249576388157522),(452,927825091356991543),(457,120410819158130),(458,116562259992721),(459,128108541436054),(462,8634112156672665083962),(463,14093852761),(464,981868287556706328),(466,12416549017),(469,124259244064882),(470,1058466322848104590),(473,1017933376915914866),(477,12175328519691929477130),(479,13355924648408021327914),(482,70730646787462470421659686),(483,6174736416),(491,127008090284239),(493,1695887),(494,15436898419),(498,8117553791813754798236),(507,1017933926604423282),(508,43435876941838),(514,118208171581585),(532,13892837519),(533,963870386419859479),(540,156547669236544085281509733718415139659805),(543,5829716119477885009950),(544,14429937823),(546,113652235457531251960594505),(549,68725584363552),(550,30790016974870),(551,8701453329566956643176049119846423),(553,413),(556,62128581705807),(560,432),(563,517973337956999210),(564,420),(565,428),(566,247715023680618510),(567,424),(570,102816283861146),(571,8338914727845095194738),(575,218255339962378),(581,224852409729034),(590,307039356319764441765379637276),(598,1747451636638908488),(600,842273197286178931),(602,8486322015906839584791),(603,1837523629186318408),(605,124256894992498),(613,193520221225040),(616,17594266632214),(617,11812593815),(618,309519165997517732022256468002),(628,120411020517490),(629,118208238706833),(632,1837523629790265373),(637,309521584144435491191459741730),(638,6174670880),(642,1585329197147226129),(644,1824026575273435208),(646,12987435655186334015520),(648,1837537374155546696),(652,12322888959833724805134),(654,355801964828901393),(655,14351814606019314769930),(658,66528306159728),(661,1017928976990388338),(667,194620672491619),(668,194621209362531),(670,986407080079573106),(671,15705358563),(672,50032946708506),(673,1035894442466934840),(674,544997684231733304),(679,563013732679901276),(681,66527433523256),(682,68725382578205),(684,927827295346589784),(687,62128313196576),(688,10551893412126692392977),(689,13651644583309428523058),(691,66526628208720),(694,563016481593196636),(699,463919145969901590),(700,13208413748962376736809),(703,119861197004915),(706,113810192195737),(710,58830449360938),(715,486447589735653418),(721,8634062632476034154611),(723,68724845707293),(727,8080367507011749019670),(730,2877845207782699163658),(731,963856092365455392),(732,927827294809686048),(734,118208171548699),(736,1504313883555913742),(739,11141259406),(741,118761685901471),(745,103366442352785),(749,102816485163122),(750,113260301525022),(751,102816485294194),(753,8671010161618616500338),(757,981871590386171934),(759,113811266068646),(764,13356005721448724906026),(767,7343088965789655503642497999257626),(768,8634062633025789968498),(769,69521277926230652866912298),(772,837753099749113888),(776,563016479982411856),(777,563012083009577008),(778,66526292607008),(780,119852807954519),(785,68725382553625),(787,927843783725760544),(788,68725584298016),(790,563016481593196635),(794,15089887040847405711394),(795,113810125045910),(796,86871620124705),(797,3514655),(798,3547451),(802,13577515286163439878174),(805,10552501410720838311962),(808,108203325485551235583762470),(815,3547423),(828,1053929182612791326),(835,14630715485),(840,3547447),(841,725166411156275228),(847,1058470171944542317),(854,10551929453568162258970),(855,104580717454789896468922394),(865,396364600662482975),(876,3514703),(885,3514711),(890,3514715),(892,1585333595462623264),(903,1558314196654440474),(907,1058472916629209118),(909,297137346941367964621597106216),(911,8670987648019868377263),(912,3416427),(914,3481963),(918,11585118278274758623261),(922,12987070839973459787793),(944,13208413754460270772294),(945,129207784399023),(946,3383355),(947,127558852731055),(948,13356496664934795034666),(955,86871888756769),(965,1558295504352665629),(1088,409871550515511325),(1098,7261682063566961941832633420562511),(1126,842269898684211353),(1146,196819561537571),(1150,846817485871673480282282582086),(1153,10201464921),(1168,4464621029224211488785),(1172,12987232991552560046110),(1178,247615514129579597174357114890),(1180,126453501706321),(1181,86871082934302),(1182,33853022344527157685223464),(1184,3481959),(1185,10201276503),(1186,3473467),(1187,1058466873409683663),(1190,118761685909711),(1204,1630361895557636173),(1212,14020088512500382261301),(1213,114363101986953),(1225,1585335794216992797),(1226,932341340871843994),(1229,3514721),(1230,12987489725870190493728),(1247,117659958714422),(1252,932341891634380959),(1256,986391133402873998),(1269,13208413754460270542886),(1272,120410617364555),(1285,14020088509751536082989),(1288,113811266068649),(1289,3449203),(1293,986375740105891990),(1295,1053962723422486682),(1296,8634058125027579388063),(1304,6862832853051513225232),(1306,86869271273502),(1310,13892722831),(1312,1053944579131490446),(1314,13825605713),(1315,8670987648569691291822),(1318,59485062437019639940397353020015870024),(1321,113810192195734),(1322,1711436585663037469),(1324,124806650757288),(1327,13872496541113814548536),(1340,96218677321870),(1345,927808051544481870),(1348,91819959640206),(1352,3449191),(1357,936862535503962271),(1363,96217939001497),(1367,1585335794418778144),(1371,102815948423322),(1372,109412145684622),(1373,15503999119),(1380,102815746990234),(1389,1585329197415661585),(1392,1585329197147611168),(1395,8375664079363223412878),(1398,1558295503815794717),(1400,1657386792527921231),(1405,12214255646),(1413,1657386792527913033),(1414,1585329197416046624),(1415,986376289995956366),(1420,1585333594590093344),(1434,13651153631026661310514),(1436,14362542169),(1438,517946396431958042),(1455,129207784677578),(1459,1035914785915191329),(1461,1058470171944542412),(1463,13577857593823336398878),(1467,10738720922),(1475,13577366650333239771215),(1479,14430126223),(1483,8043600158136333500446),(1484,127008090284185),(1487,1540278906014588953),(1489,119860592615502),(1493,1711436585662898236),(1501,87971601793169),(1504,222108463186019),(1505,114852565094406983399596124),(1508,13577857593820316500016),(1520,1657393389933232205),(1523,127005338452137),(1531,96218408689806),(1534,702645112874147868),(1544,1053962173465026702),(1546,8634058125026035843231),(1549,127007553347729),(1551,13577348635934797389872),(1559,14020088505352482938909),(1560,932333094467485841),(1561,13651113095330943262770),(1564,118208171548814),(1566,262473514573395310948597170186),(1567,114363102478481),(1568,120407261962397),(1569,14020088512500852293692),(1571,113811198918822),(1572,113647513257681019443019806),(1576,11812593834),(1578,120407194837134),(1588,1504264403250921486),(1592,96218006151321),(1599,13872496542763753201720),(1601,111061144649821),(1607,85772108242972),(1609,102264782659642),(1610,15638143144),(1618,119857371389982),(1619,118209245347999),(1620,113261912137782),(1622,14631010397),(1630,86871619870750),(1634,86871888592929),(1646,1035941172315086919),(1657,85772108693537),(1659,711654509138894875),(1674,96768768680078),(1678,109415461452999943349174379),(1683,119856431865872),(1687,8043744286519219970071),(1696,1053955570891857998),(1700,837753103238774817),(1702,13872987473606244515896),(1713,10201563225),(1714,10469965917),(1715,113260167405646),(1717,10469900381),(1722,86871620321313),(1723,128656685768782),(1726,981868291314917409),(1754,117657945636953),(1755,85771571306524),(1760,120409073991837),(1763,117660227149882),(1765,14362214489),(1767,1053944579131293735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x138442d803704f5 0x215c2af8b0d05ae 0x114c37d880910ba 0x219423586d90c76) (w 0x254434402381ea 0x14fc06284770382 0x16d201bc0210052 0x114c37d803d8e6a)) (q (w 0xdc42d807310d6 0xadc013802307da 0x8440480010032 0x21a2000c02910ca) (w 0x25a428f84ad1632 0x189c586804908b6 0x218c404885d10ae 0xbac39084530df6))) (q (q (w 0x11ac31d815f10ca 0x31441d800109a2 0x660148021073a 0xf1401bc35d024d) (w 0x134404f80191b9e 0x10441d86ad0382 0x11ac31d800102be 0x6601080c50052)) (q (w 0x6423b802b10d5 0x134435680ab0382 0x20ec43088090002 0x11ac31d88630a7e) (w 0xa44328021018a 0x2ac0d383668003 0x402240198162 0xea449a81d08003)))) (q (q (q (w 0x169438784e71616 0x11ac37a84530e5e 0x21a403e886a80b3 0x2174432800100bb) (w 0x31441d88611012 0x4ca000c0210052 0xb92038c49706ba 0x8d4025885b0216)) (q (w 0x11a454880710ab6 0x204085885a8097 0x12dc578853d0916 0x154c22e84fb0932) (w 0x12c0df82ab18fe 0x21ac037857117c2 0x2ac0e0804510d2 0x202442e809f0162))) (q (q (w 0x42c4883b10c2 0x114c3a6872f10ca 0x12e01080c50052 0x1cc434806f0361) (w 0x9c1f683ad10b6 0xadc07a80230082 0x114c37d804b09a2 0x84404885d10ca)) (q (w 0x2192011c0010052 0x2184404885d00ba 0x12e062883b0042 0x27aa011c0290046) (w 0x11a4548806f0032 0x42c031885a8033 0xfb4434801900bb 0x219401088611012))))) (q (q (q (q (w 0x31441d80b10382 0x6600080450052 0x116c017848b06c1 0x2c3463483f905ae) (w 0x56c00c88570c4e 0x1624430880910ba 0x114c37d88650002 0x8423586d90c76)) (q (w 0x314014883b0156 0x21a401b89ea8033 0x11a4548886510c2 0x20ec05881c1013e) (w 0x18ec00c815f0082 0x84062802908d6 0x21a412680dc806f 0x215c02480638916))) (q (q (w 0x217400c815f006e 0x42c488611012 0x11ac31d84530df6 0x31441d80ab0042) (w 0x1cbc03540198052 0x93c3c2403788a6 0x104021806b847a 0x12b428f805d02be)) (q (w 0x151422e85e7006e 0x21744348d4d00de 0x8c2c488611012 0x18ec229874d10ca) (w 0x2c40e0802108d6 0xaac0de8001008a 0x314014883b0032 0x57c0178c68806f)))) (q (q (q (w 0xfe41dd402f8092 0x1bec0ad82d718d2 0x18ec36c802f08a6 0x104035404388d6) (w 0x1b24021815f0a3a 0x215c313802f08fe 0x11400c81bd006e 0x20ec404885d0156)) (q (w 0x18ec43280010b12 0x314014846b0db2 0x202401e886a8033 0xeb442d80730df6) (w 0xfb4000804101ea 0x114c15b84d1004e 0xbe00c802910ca 0x93c01a826300c5))) (q (q (w 0x215c2b080450f0a 0x134415b8027005e 0x2184404885d0032 0x8c00085891076) (w 0x11ac31d84530df6 0x12c01080c50052 0x5f452f40018052 0x223444488910712)) (q (w 0x220c08188928033 0x8e02883ac8043 0x43f58a3102dd 0x102c4a681c0804f) (w 0x2abc31486f90932 0x3d401187f3194a 0x1e2011c8031002 0x9041ca805112f6)))))) (q (q (q (q (q (w 0x1fe429f8c1f07ee 0x102c60d40299002 0x12640a0402f8c2a 0xbc0e083d70336) (w 0x1d7c39782b90052 0x3d42348a1308a6 0x10640e740299002 0x43c08886290be2)) (q (w 0x19e401487f301b2 0x200c03780230ff6 0x1fd43f288010ffa 0x407a80271862) (w 0x184235899b07da 0x93c00a823c8047 0x560d4804500ae 0x18a41d1840b187d))) (q (q (w 0x9e3f988030e1e 0x8c23586f50002 0x30e43044029802a 0x216c43584e7045a) (w 0x114127807a805f 0x11ac4cd802f006b 0x15400a8023005f 0x5601482d9013e)) (q (w 0xcdc1c985330a55 0x34740fb8395167a 0x31402b824f0476 0x1ff43f582eb0e42) (w 0x19e402280011006 0x2c01180011006 0xe7c2aa4015802a 0x3401a886910d6)))) (q (q (q (w 0x15404f808518aa 0x56011801505b2 0x9e23586f5004d 0xb6402a809f005d) (w 0x40118015004e 0x138449d84fc802b 0x14cc2ec8427128e 0x98459e81f70b42)) (q (w 0xf0c3f584691426 0xf1c37c80e28047 0x2902013c46b1336 0xa6022805f1512) (w 0x1e6a017c4a30381 0x7c46e584a10e6a 0x11ac4cd81c9068e 0x21ac39a8864806f))) (q (q (w 0x1a7a01ec85b0f0a 0x293406d85c30a66 0x7041eb87f90ae2 0x1bc24c84a909e6) (w 0x200c14e84fd0c2a 0x1fd4400893b0ffa 0x2a44229872f07da 0x16c07f404388d2)) (q (w 0x12e014804994a6 0x14600080150086 0x1e740f8850511c9 0x1ff439a880280af) (w 0x70202dc7f30efa 0x35402d405d806e 0x174000846b1336 0x31457d8051002a))))) (q (q (q (q (w 0x135457840158002 0x2c642b882c9059a 0x116c40188011892 0x1bec397874d09fa) (w 0x1ff43b285dd0abe 0x1f943f587ef0ff2 0x26c2dc40518002 0x310406184eb02e2)) (q (w 0x176653804480b7 0x359c6b584a10abd 0x7041008c411aca 0x11ac4cd805100ba) (w 0x17745cb4051802a 0x17e000805d818a 0x2fda030cc930c4d 0x5cc022406380a6))) (q (q (w 0x1ae00a805100be 0xdc029824f02d1 0x14403581c100be 0x175201bc045002a) (w 0x200c51a85091782 0x11a403784fd1426 0x20043fe85dd04c2 0x155c00087f50fd6)) (q (w 0x1b46388b3880a3 0x32029c063148a 0x6e40b380b91436 0x215c435886500c2) (w 0x46c026850c80bf 0x2b82026c16d02e2 0x310405a8d671672 0x113415a81bd00ce)))) (q (q (q (w 0x704100804d013e 0x266c348874d00b6 0x11ac23084530dd6 0x1624028805f04c2) (w 0x192028c015006e 0x15fc095405f8bba 0x144000801500ba 0x6d42af88e480cb)) (q (w 0x8045d186870942 0x19c3b286fa80cf 0x14403281c1035e 0x2a0c6194051802a) (w 0x2e62032c8891122 0x189c03081b90932 0x12645cc8cbc80c3 0xda43f787fd0abe))) (q (q (w 0x14401b83310002 0x31046b3406b802a 0x2aec62a40718402 0x1ce2af84a11aca) (w 0x8bc2778a0b1279 0xb3416485251632 0x1cc18b88e311ca 0x17c100806700e2)) (q (w 0x4030806b0382 0x11ac4cd83310016 0x54229875f0e9a 0x1fca01bc03700a2) (w 0x266c27381c105c2 0x11ac27e829b0c2a 0x162411287f90fea 0x42ee87fd0fde))))))) (q (q (q (q (q (q (w 0x401b80151002 0x14c008804c806f 0x266c00a8ca70382 0x702026c03708d6) (w 0xdc026806702e6 0x11400a846b1336 0x25e450581ac806f 0x16942be86050a12)) (q (w 0x2dbc2af8b19161a 0x1fbc3fe88011006 0x266c3fa87e50fd6 0x114c3af872f08d6) (w 0x359c61787ce809b 0x224c6a08c411126 0x23f2028c01510ae 0x8bc08d81e10e36))) (q (q (w 0x7c46b28b870c26 0x1b430a8dcb0936 0x1cbc235899b0dd6 0x35aa029c4e108a6) (w 0x80402984131882 0x134028805b0382 0x11ac229899b0ebe 0xdc00a800b0002)) (q (w 0x18a42028a4480a3 0x215c44988830042 0xec4ce402185d6 0x2c3424c8cad080a) (w 0xee235899b0abe 0xebc48185bd0e1d 0xec47288af0896 0x266c03381c10042)))) (q (q (q (w 0x4235804d0dea 0x92c02240218016 0x5402880208077 0x14e42c64015806e) (w 0x14241f783650e16 0x185425086f90286 0x86235899b1632 0x4062801515f5)) (q (w 0x3d40cc8022802b 0xf0c00084db07ca 0x1e841a2802e8047 0x2d7c49483c707ba) (w 0x11ac011899b09c2 0x440183c30ffa 0x10b461e4023802a 0x2cf42a0841b0062))) (q (q (w 0x33dc4408aed0f16 0x11ac37a87f50f86 0x1df465e8504805f 0x266c01781970332) (w 0x16241f6801508d6 0x43f987fd0fd6 0x155402b40238046 0xbe235899b1672)) (q (w 0x166c5b583e31535 0x112018c3c3148e 0x8c01883dd0356 0x1e74396878c8063) (w 0x239439688ae806f 0xf41308037083e 0x13f44cd863d1b6e 0xc4656846b08c2))))) (q (q (q (q (w 0x54011818d0326 0xc627b8c2e8047 0x18d418782c70455 0x7841218511008a) (w 0x2b6c282838d0482 0x6643be80db0c8a 0x24a43d080310f86 0x1cbc3af88030cf2)) (q (w 0x114c4cd86910c7a 0x1fac3fe846b08c2 0x5400087f50fca 0x169401840378046) (w 0x1f2c20f85a68063 0xf6432886b0f0a 0x14146db84f70f39 0x172c24c806d078e))) (q (q (w 0x172a028c46b1336 0x1f7447286230932 0x1e72028c0510f76 0x188a029c41f0062) (w 0x14c3dd88e51b6a 0xf402885b71b6e 0x8c00584530ebe 0xdc0c681930322)) (q (w 0x24a465e4023802a 0x11ac4cd80151006 0x43f787fd0abe 0x59c6b140378046) (w 0x13f46b38d6b001a 0x29140c681910b72 0x8c00a80370326 0x1fe4167843e8047)))) (q (q (q (w 0x1c5c4008cbd0f42 0x1f845fe8920806f 0x1463bd879f0fb2 0x11ac4cd8929006d) (w 0x8c00a87fd1006 0x169c6b140378002 0x15c40e5405780da 0x24e420f879b0ef2)) (q (w 0x188a028c05100ae 0x1f7402dc8e51206 0x64c0c680510f76 0x5401b80518322) (w 0x15c0f48a44806f 0x64c0c6800d005e 0xdc38b83230322 0x8e0008023002a))) (q (q (w 0x200c06d80310d25 0x1fe422985710ebe 0x543f587fd1002 0x14401180010016) (w 0x664021402f802a 0x9c0188ca50f86 0x1ff44008803009a 0x1d7c00580010fd6)) (q (w 0x14c02b402788a6 0x1b2018c4530ebe 0x1eea01bcc8f1b6e 0xf401b803100b6) (w 0x9c0c88193031a 0xbc011800b002a 0x109c4f8858c802b 0x8e2348a130bb2)))))) (q (q (q (q (q (w 0x337445a8417041d 0x9e472879d1126 0x112017c1d30089 0x8f40224031838e) (w 0xf61198044806f 0x112021ca790089 0x2884022404d95ce 0x14e14f804480a3)) (q (w 0x11202bc71f0089 0x3454022405b89a6 0x1860f5804480bf 0x112035cc510089) (w 0x1d9c022406d988e 0x1ce1a9804480e3 0x11203bc9c90089 0x2a9c0224079932a))) (q (q (w 0x206508804480f7 0x112041cc150089 0xa9402240878ec6 0x2362f780448113) (w 0x112048c14d0089 0x2bc0224093833a 0x26e0bd8044812f 0x112051c34f0089)) (q (w 0xac402240a586c6 0x2b607880448153 0x112057cbe70089 0x18c02240398072) (w 0x18e00481c0808b 0x1f94059c07d1005 0x20043fc87fd0fea 0x14aa05bc0150002)))) (q (q (q (w 0x35240fb8599167a 0x4c022823f0812 0x5c407a85850022 0x31421480790072) (w 0x4605b801502ea 0x27c2bb80b51285 0x5d428c804102e2 0x61c544403980c6)) (q (w 0x540ba8045808a 0xe400c40b9816e 0x114c235874d0db2 0x29140ba804f00c6) (w 0x13dc62087d88073 0x235c44484a108b2 0x184205dc8d511a2 0x22ac46b88890826))) (q (q (w 0xe205ec8d511a2 0x4405b80150172 0x18c0ba80bb0073 0x2e600880b7002a) (w 0x4405c80390179 0x1ea2008c01500c6 0x1045cf8171016a 0x219442b80c706ca)) (q (w 0x27c01a403990c2 0x2eec0c380f502e2 0x5d40278cf2806b 0xe401a8c41016b) (w 0x18c23586d90dd6 0x5d405b80110052 0x1f44574039802a 0x2914308880f1156))))) (q (q (q (q (w 0x128410d8045004e 0xe4229874d03c6 0x5403181750052 0x46008800b016e) (w 0x1f2c2c281830f51 0x16146a4402782ea 0xe843d6402982ea 0x1162b3879a8073)) (q (w 0x132a05bc4a305a1 0x2cd205ccb391afa 0x155c112853704c2 0x282c51a85388177) (w 0x16944bc81ad054e 0x284c284870b0176 0x1c942bd857d0ebe 0x2514096845308d2))) (q (q (w 0x1f942ab87ef08b2 0x128440187fd0fea 0x1fac0f380631002 0x2ee00880150002) (w 0x116427b8c410019 0x21ac432804910ae 0x15458780268093 0x2ec00a81750052)) (q (w 0x1042e084da804f 0x13dc0068b0f0236 0x9c42b826d09c2 0x124005846b0db2) (w 0x246e380bb02ea 0x21ac4328869002a 0x4b43038068804f 0x2842f1800b0a9e)))) (q (q (q (w 0xb6407a809f010a 0x116442b80291862 0x21ac013885b09ce 0x21746e3886910ca) (w 0x240ba80c51012 0x2ec008801500c6 0x540ba804a804f 0x5d462040298176)) (q (w 0x1f040c7879c8093 0x15659c85588097 0x1540c78a450089 0x60c0c2804b09ee) (w 0x18c0048049001a 0xa601480bb002a 0xd2008c1e70021 0x2405c403582ea))) (q (q (w 0x5d401a8a45009e 0x114c37d80270176 0x4600a80290022 0x44062800115f5) (w 0x15342a385d48003 0x5619c88d08023 0x52a013c5ad1279 0x2014c46b0dd6)) (q (w 0xf74043403585ce 0xc400f40458002 0x37c2ef8a590076 0x1140008087040e) (w 0xfd407b84f0808b 0xe8c0984049961a 0x16942b6859309c2 0x8c29a88d511ae)))))))) (q (q (q (q (q (q (q (w 0x47406882570ac6 0x11a4509846f0e4a 0xf6c20440238002 0x16343b083a306ba) (w 0x7dc23789410a6a 0x235c2d281468097 0x4bc475404b8096 0x7dc025806991aa)) (q (w 0x16b422280f88097 0x264c2bc825b0b56 0x542b184670a4a 0x213446888e311ca) (w 0x2c011800d0096 0x2504229874d0df6 0x7dc2348a1308de 0x2160bc80ea8097))) (q (q (w 0x140118777001a 0x12e00081f70096 0x214c401881d0091 0x1da42c687610a96) (w 0x1bec29a8467025e 0x2504230865f08a6 0x126037846f0e4a 0x28646b81671111)) (q (w 0xfc407b40498092 0x5412685a70b1a 0x22fc44687fd11ca 0x1bec024884d102e) (w 0x126230865f08a6 0x1dda034c06911c5 0x1a40248085810a 0x7dc0058023001a)))) (q (q (q (w 0x9aa011c0010096 0x8fc00f8a3d0482 0x3200fc651037a 0x76452a830d051e) (w 0x7c46b85a50bce 0xc12025c0010136 0xf6c12b8043065e 0x1d7c397804b0ac6)) (q (w 0x284c237894108a6 0x2025c00108d2 0xb40fe409b9b82 0x1040af82b700fe) (w 0x6f41208211046e 0x15c43288b6f1792 0x197c229872f0a6a 0xd4237894108c2))) (q (q (w 0x2016c0490142 0x12a4013407f810a 0x264c2bc825b14aa 0x158c292822f1632) (w 0x223446888e5002a 0x1d7c37d802d109a 0x284c237894108a6 0x3594586401588d2)) (q (w 0x1fc00a889111c6 0x2c025809b001a 0x11401184530df6 0x9e09f81368047) (w 0x2016c26f0001 0x81c000404b863a 0x28608e8000810b 0x205cc11f0001))))) (q (q (q (q (w 0x46400040bb8602 0x30e1908000817b 0x2063c3050001 0xc1c00040c98612) (w 0x356185800081a3 0x206bc3030001 0xbfc00040db81ca 0x136026800081bb)) (q (w 0x2071cab70001 0x4d4000405780ae 0x32e065800081cb 0x2075c2950001) (w 0x18400040f1838a 0x39e073800080c3 0x207bc8cd0001 0x1cc00040f982ca))) (q (q (w 0x3ee564800080e7 0x207ec4750001 0x12c400040df81be 0x4062ed800081ff) (w 0x2081c5df0001 0x2240004087810e 0x24604880008113 0x2049c0930001)) (q (w 0x25c00041058516 0x41e1ba8000812f 0x2084c4410001 0xd405440a5814a) (w 0x2b605680008153 0x9a2085c9d10001 0x34c0004035806a 0x32c02181ba8003)))) (q (q (q (w 0x4fc0404043820a 0x284061810101ce 0x6ec01d80808197 0x2142040c0db0202) (w 0x33c3e140d381de 0x34c35688011006 0x3d405d82af0382 0x23aa040c0cb0102)) (q (w 0x202067c8dd0bf2 0x114c23086fb0cbe 0x20601180450a7e 0x34e15780bb0c01) (w 0x812053c0cd014d 0x2c401a8095033e 0x1fea01ac4610982 0x1fbc40088030042))) (q (q (w 0x7dc26080350fea 0x14fc06981c1036e 0x8602280230102 0x10a01ac2350755) (w 0x40c013404387b6 0x9e010802307b6 0x8c022853f0069 0x12840588122806b)) (q (w 0x20604980c901e2 0x3d405086ad0315 0x11840db865f0102 0x8401380350382) (w 0x9e03f800c8043 0xd601080230196 0x250c25080f70fc1 0x109c0dd83870076)))))) (q (q (q (q (q (w 0x20606d8a1f0202 0x18c04080a10019 0x1fe094807e8103 0x11403f82db0101) (w 0x8e0118021006a 0x1f643e287d500f9 0x1fc1018cc50fc2 0x8401980230136)) (q (w 0xdec4484021818a 0x26fc250880111aa 0x232011c1c1070e 0x10e201ac3db1822) (w 0x22d446584af0952 0x3462183c7103a 0xc3407880c3195a 0xd2040c4530ebe))) (q (q (w 0xcd2046c3dd010e 0x95c04682410502 0x2c034808101a2 0xf7404381f70042) (w 0x349c5e1879c8103 0x22ac04588d6811b 0x18b2045c26b011a 0x23645588d70b4a)) (q (w 0xa8401e80c30681 0x150c0a982c506ba 0x1fc034800d0942 0x2040ba8063000a) (w 0x7dc010846b0dd6 0x235a01ec3dd010e 0xf542d2849d05ba 0x2c3403786030952)))) (q (q (q (w 0x158c00880650abe 0x11bc39284530df6 0x4603484691426 0x1960cb81991339) (w 0x30c008825701a1 0xf740438049001a 0x34bc014406f80d2 0x8c2508433027a)) (q (w 0x1bc014c00900c6 0x11ac375800b00d2 0x7dc01e83dd010e 0x7c046403d8042) (w 0x95c18680d6803f 0x14942b188e51756 0x21c005801f115e 0x11a4509809307ba))) (q (q (w 0x1cbc3af846f1282 0x3ec006401f88a6 0xf74043801500df 0x1bac00580290126) (w 0x24c1ee808708d6 0x7e010803d003e 0xd2014c0ab0b69 0x8408081bb0076)) (q (w 0x10c00f808501b6 0xc1d281f4807b 0x29c02f8397133a 0x6ec01880db00b6) (w 0x1bec06d8101027e 0x18a4429403188a6 0x702021cca91086 0x1bec00f80670062))))) (q (q (q (q (w 0xc601e802108a6 0x16e01d80f70019 0x2d9c21581130031 0x6601980630012) (w 0x36c080805b0375 0x1fc0f180190103 0x1d34375803100c6 0x84042845308d6)) (q (w 0x291200fc03d003e 0x32b40dd84fd00a6 0xf401080fb01c6 0x1ba018c01f020a) (w 0x7e00f803100fe 0x10429a80bf0541 0x118432f815f0182 0x362018c46f1282))) (q (q (w 0xc40e0403d946a 0xa8425081888063 0xf40af80410062 0x11ac37584610cbe) (w 0x112c1728dca8063 0xc43fe88af11ca 0x2140fb800b00d2 0xc600f80f50042)) (q (w 0x70425080b103a9 0xf6268809f05be 0x14e42680010c95 0xed42a380590969) (w 0x164c2c881c11a5e 0x27c2d282df011e 0x1c940fb84d1007a 0xe942e9403d88de)))) (q (q (q (w 0x200c5cb893b1252 0x3d4010803d0bd6 0x114c37d80dd01b6 0x2140058031003e) (w 0x14e02987fc807b 0x13441da87350051 0x33c47588b302be 0xf440d880110a2)) (q (w 0x1bec0fb83ed0016 0x14c237872508a6 0x214230865f0062 0xa6010801f01ea) (w 0x2c4361807502c5 0x1f43fe4031810a 0xc43f287f91006 0x118432f84a10436))) (q (q (w 0xc603184530e9a 0x18e41a682810039 0xc440080970596 0xa4019817501ea) (w 0x304200ec01f0042 0x222014c06d07b6 0x84014403187b6 0x22ba00ec01d0062)) (q (w 0x30415685ff0ca2 0x1240e08d770022 0x10c033827f09a2 0x3d4005805d00d2) (w 0x1bd422986fb003e 0x11bc392894108d6 0x2140fb801d0042 0xa0404580f28023))))))) (q (q (q (q (q (q (w 0x30c03281070482 0x1cbc37d8015001a 0x2c3200ac4530ebe 0x5447188910d0e) (w 0x1bec07a800b00ba 0xf7402b801108a6 0x46010801f003a 0x1740af80410111)) (q (w 0x3d401084610cbe 0x1aba00ac01d003e 0xac45a8893089e 0x11ac37a857111ea) (w 0x1344055846f1282 0x206c01588ea8053 0xa626880ab0052 0xa446e80e11159))) (q (q (w 0x10c03381c10182 0x197c37d805300ba 0x4400a846108a6 0x7400f80f50042) (w 0x220c44a88ae8023 0x561ee843300ae 0x25c52c805b0031 0x15c0ae80890206)) (q (w 0x114c3a6807f010a 0x11ac3758023002a 0x24031846f1282 0x22ac1118888802b) (w 0x33742d2808f00fa 0x1bd405886c308da 0x1284237872508d6 0x2cc3fc401980c6)))) (q (q (q (w 0x223200cc0190fca 0x23443fe88af0036 0x128410d8019102e 0x1d3400a800503c6) (w 0xcc03180f508a6 0x7c010801d0022 0x24407580e88023 0xf7402b4015810a)) (q (w 0x4606280108033 0x2ce200dc0b900e5 0x27c05c85af0322 0x2e40e0863700f2) (w 0x2e42d180110212 0x441ee81090036 0x5d403c85a2803b 0xf7405c801b003a))) (q (q (w 0x1da00dc0110212 0xf7404280190452 0xd4009803e8033 0x6c00c842900a2) (w 0x19c0e0401d8022 0x7e08484530df6 0x76008801b003a 0x862148ab900a1)) (q (w 0xcc05b804f0071 0x640ba80210382 0x10cc0f240238212 0x8c30c84a10a42) (w 0x5d401080050382 0x6c0848019003a 0x1ec59c40198022 0x42a00dc0b90212))))) (q (q (q (q (w 0x6c2d7809f048a 0x4405c81090382 0x760ba8b768037 0x6e00880b90036) (w 0x18dc29f80bb0765 0x20c02881090026 0x4400c801b008a 0x4e008801b003e)) (q (w 0x8200cc011003a 0x13c02a401d8122 0x2f46568109003f 0x2d40c38171003a) (w 0x5d400d8019017a 0x4606280110026 0x4040dd813f00bd 0x1fcc33c85968027))) (q (q (w 0x663fd88030fde 0xe001800701c9 0x1e06d80a70375 0x4200dc1e70021) (w 0x86198801d81da 0x40e0402381f2 0x1da46418201161a 0x16344cd87250746)) (q (w 0x14cc03f846b08de 0x3f425d800d0016 0x6c01180f90202 0x82000c0d503ee) (w 0x266c033400b810a 0x2e3c141402388d6 0x1c5228333012e 0xb40f380ed0026)))) (q (q (q (w 0x406d80110016 0x2040538d74800f 0x3400e8331015a 0x1e042800700fe) (w 0x1c071400d81fe 0x4c05781ba8027 0x1c0068001005a 0x7bc42840018022)) (q (w 0x26464a40079002 0x36274802500e2 0x27c0af8041002d 0x4e23584d10c76) (w 0x62006c00d0021 0x1c41be809d0026 0x3404281f7005e 0x6c008800101ea))) (q (q (w 0x2b846b5400d8016 0x14cc3b482010942 0x440fb80a101da 0x266c07a81c1000e) (w 0x34237872508d6 0x8c04280010036 0x1e00d800d0382 0x1e32006c0a1004d)) (q (w 0x11c00285c7077e 0xecc01785330ed2 0x1c94004801103ee 0x2c4236804108de) (w 0x3d404280bb00c6 0xcc0fb801b0032 0x2c0038001001a 0x4c0544005810a)))))) (q (q (q (w 0xbc001823f001e 0x407a801100d6 0x12c52c4001800a 0x4010400781be) (w 0x35d400180148003 0xd0406382810522 0x21c52c8061000e 0x5d400880af01be)) (q (w 0x60108001000a 0x2bc08180df0375 0x1400080038022 0x91401b4001818a) (w 0x36c0dd813b0076 0xa002c0010022 0x402001c00501fe 0x40088003014a))) (q (w 0xcfc656801e8007 0x79c076804d0212 0x2e405e80a3048a 0x31400080110006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h67 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457765 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z3979 u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1051,(R (R Z2005 u111 111) u119 119),(R (R Z3013 u124 124) u126 126)⟩,⟨⟨(R u1 Z420 1),Z4103,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1296 18),(R Z2193 u59 59),Z3551⟩,⟨Z627,Z1490,Z2364,Z3761⟩,⟨Z788,(R u34 Z1800 34),Z2671,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z4018 u23 23),(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1107 82),Z2041,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z513,Z4121,Z513,Z513⟩,Z1337,(R u48 Z2229 48),Z3598⟩,⟨(R (R Z665 u69 69) u73 73),(R u96 Z1529 96),(R u48 Z2448 48),Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨Z300,Z4039,Z300,Z300⟩,Z1182,Z2091,Z3384⟩,⟨⟨(R u67 Z555 67),(R Z4146 u120 120),(R u67 Z555 67),(R u67 Z555 67)⟩,(R (R Z1392 u95 95) u123 123),Z2276,Z3651⟩,⟨Z716,(R u96 (R Z1653 u95 95) 96),(R (R Z2538 u81 81) u97 97),Z3837⟩,⟨(R (R Z938 u3 3) u23 23),Z1886,Z2878,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z353,Z4059,Z353,Z353⟩,Z1248,(R u34 Z2137 34),Z3488⟩,⟨⟨Z605,(R Z4162 u120 120),Z605,Z605⟩,(R u96 Z1432 96),Z2329,Z3706⟩,⟨Z749,Z1752,Z2623,Z3874⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3985,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R Z1070 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),Z2200,Z3572⟩,⟨Z632,(R (R Z1497 u95 95) u125 125),(R (R Z2381 u112 112) u126 126),Z3765⟩,⟨Z804,(R u34 Z1810 34),Z2700,Z3906⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4024 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2065,Z3318⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,Z1347,(R u48 Z2235 48),Z3610⟩,⟨Z671,(R u96 Z1540 96),(R u48 Z2457 48),Z3813⟩,⟨(R u18 Z891 18),Z1860,Z2757,Z3924⟩⟩,⟨⟨⟨Z315,Z4044,Z315,Z315⟩,(R u96 Z1210 96),(R (R Z2112 u73 73) u97 97),Z3417⟩,⟨⟨(R Z561 u73 73),(R Z4150 u124 124),(R Z561 u73 73),(R Z561 u73 73)⟩,Z1398,(R Z2297 u61 61),Z3665⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z950,(R (R Z1903 u69 69) u97 97),(R (R Z2884 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨Z391,(R Z4063 u124 124),Z391,Z391⟩,Z1260,(R u98 Z2152 98),Z3495⟩,⟨⟨Z612,(R Z4166 u126 126),Z612,Z612⟩,Z1448,(R u48 Z2333 48),Z3721⟩,⟨(R Z771 u95 95),(R Z1769 u3 3),(R (R Z2642 u119 119) u123 123),Z3878⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z2968,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4002,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1077 18),(R u48 Z2016 48),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z472,(R Z4112 u124 124),Z472,Z472⟩,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z638,Z1509,(R u63 (R u48 Z2392 48) 63),Z3786⟩,⟨(R u96 Z809 96),Z1824,(R (R Z2722 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4029 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,Z2074,Z3325⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,(R Z1363 u59 59),(R u48 Z2241 48),Z3632⟩,⟨Z697,(R u63 Z1572 63),(R (R u48 Z2461 48) u64 64),Z3827⟩,⟨(R u82 Z907 82),Z1867,Z2768,Z3930⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4048 u124 124),(R u67 Z333 67),(R u67 Z333 67)⟩,(R u96 Z1222 96),Z2117,Z3446⟩,⟨⟨Z588,(R Z4154 u120 120),Z588,Z588⟩,Z1410,Z2307,Z3680⟩,⟨Z724,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z961,(R u34 Z1916 34),Z2932,Z3950⟩⟩,⟨⟨⟨Z400,Z4083,Z400,Z400⟩,Z1274,(R u98 Z2160 98),Z3506⟩,⟨Z616,Z1464,(R u48 Z2342 48),Z3737⟩,⟨(R (R Z775 u95 95) u111 111),Z1780,Z2652,Z3883⟩,⟨(R u82 Z1011 82),Z1962,Z2977,Z3970⟩⟩⟩,⟨⟨⟨⟨Z158,Z4011,Z158,Z158⟩,(R u18 Z1089 18),(R u48 Z2025 48),Z3197⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4117,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u82 Z1329 82),Z2223,Z3591⟩,⟨Z647,(R Z1521 u32 32),(R u63 Z2399 63),Z3794⟩,⟨(R u96 Z817 96),(R u98 Z1836 98),Z2745,Z3915⟩⟩,⟨⟨⟨Z287,(R (R Z4033 u23 23) u126 126),Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2083,Z3335⟩,⟨⟨Z545,Z4142,Z545,Z545⟩,Z1369,Z2258,Z3639⟩,⟨Z705,(R u128 (R u96 Z1648 96) 128),Z2512,Z3831⟩,⟨(R u82 Z914 82),Z1875,Z2789,Z3935⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4054,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1236,(R u34 Z2126 34),Z3463⟩,⟨⟨Z594,(R Z4158 u120 120),Z594,Z594⟩,(R u96 Z1421 96),(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨Z729,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨Z404,(R Z4095 u120 120),Z404,Z404⟩,(R (R Z1287 u73 73) u81 81),Z2170,Z3525⟩,⟨Z620,(R Z1472 u61 61),Z2348,Z3756⟩,⟨(R u48 Z781 48),(R u67 Z1790 67),Z2656,Z3895⟩,⟨Z1032,(R Z1982 u55 55),Z2990,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z3980 u126 126),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1053,(R Z2006 u111 111),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3553⟩,⟨Z628,(R Z1494 u95 95),(R (R Z2376 u112 112) u126 126),Z3762⟩,⟨(R u48 Z790 48),(R u34 Z1801 34),(R (R Z2694 u120 120) u124 124),Z3901⟩⟩,⟨⟨⟨Z184,(R Z4020 u23 23),Z184,Z184⟩,(R u82 Z1108 82),Z2044,(R u63 Z3246 63)⟩,⟨⟨Z515,(R Z4122 u124 124),Z515,Z515⟩,Z1341,(R u48 Z2230 48),Z3601⟩,⟨(R (R Z666 u69 69) u73 73),Z1532,(R u48 Z2450 48),Z3805⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2753,Z3920⟩⟩,⟨⟨⟨Z302,Z4040,Z302,Z302⟩,Z1198,Z2093,Z3385⟩,⟨⟨(R u67 Z556 67),Z4147,(R u67 Z556 67),(R u67 Z556 67)⟩,(R (R Z1393 u95 95) u123 123),Z2283,Z3654⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),(R (R Z2539 u81 81) u97 97),Z3839⟩,⟨(R (R Z940 u3 3) u23 23),Z1892,(R (R Z2880 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨Z365,Z4060,Z365,Z365⟩,Z1251,(R u98 Z2145 98),Z3489⟩,⟨⟨Z606,(R (R Z4163 u120 120) u124 124),Z606,Z606⟩,(R u96 Z1437 96),(R u48 Z2330 48),Z3716⟩,⟨Z750,Z1754,Z2630,Z3875⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),(R Z3960 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3993,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R (R Z1072 u69 69) u81 81),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,(R u18 Z1308 18),Z2205,Z3574⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3773⟩,⟨Z805,(R u34 Z1811 34),Z2706,Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4026 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),Z2067,Z3319⟩,⟨⟨Z524,Z4127,Z524,Z524⟩,Z1349,(R u48 Z2236 48),Z3612⟩,⟨Z674,(R Z1551 u126 126),(R (R u48 Z2458 48) u64 64),Z3816⟩,⟨(R u18 Z894 18),Z1861,Z2761,Z3926⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u23 23),Z4045,(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,(R u96 Z1213 96),(R (R Z2114 u73 73) u97 97),Z3424⟩,⟨⟨Z565,(R Z4151 u126 126),Z565,Z565⟩,Z1402,(R Z2299 u61 61),Z3670⟩,⟨Z721,(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R u67 Z951 67),Z1905,(R Z2885 u64 64),Z3945⟩⟩,⟨⟨⟨Z395,(R Z4064 u126 126),Z395,Z395⟩,Z1262,(R u98 Z2154 98),Z3496⟩,⟨⟨Z613,(R (R Z4167 u124 124) u126 126),Z613,Z613⟩,Z1449,Z2337,Z3722⟩,⟨(R Z772 u111 111),(R Z1770 u3 3),(R (R Z2645 u119 119) u123 123),Z3880⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z2969,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4005,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u18 Z1081 18),(R u48 Z2019 48),Z3194⟩,⟨⟨(R Z484 u2 2),(R Z4113 u126 126),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),(R Z2220 u123 123),Z3582⟩,⟨Z639,Z1510,(R u63 Z2394 63),Z3787⟩,⟨(R u96 Z811 96),(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z249,(R (R Z4030 u23 23) u120 120),Z249,Z249⟩,Z1158,Z2076,Z3327⟩,⟨⟨(R Z536 u3 3),(R Z4131 u124 124),(R Z536 u3 3),(R Z536 u3 3)⟩,(R Z1364 u59 59),(R u48 Z2242 48),Z3633⟩,⟨Z701,(R (R Z1574 u23 23) u32 32),Z2488,Z3828⟩,⟨(R u82 Z909 82),Z1868,Z2773,Z3932⟩⟩,⟨⟨⟨Z334,(R Z4049 u126 126),Z334,Z334⟩,(R u96 Z1225 96),(R u34 Z2119 34),Z3458⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,Z1414,Z2309,Z3682⟩,⟨Z725,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u67 Z962 67),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z401,Z4088,Z401,Z401⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2161 98),Z3517⟩,⟨Z617,(R Z1469 u61 61),(R u48 Z2343 48),Z3738⟩,⟨(R (R Z776 u95 95) u111 111),(R u67 Z1781 67),Z2653,Z3884⟩,⟨(R u82 Z1012 82),Z1965,Z2978,Z3971⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4013 u124 124),Z159,Z159⟩,(R u18 Z1094 18),(R u48 Z2028 48),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4118,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1331 82),(R u48 Z2224 48),Z3593⟩,⟨Z648,(R Z1526 u32 32),(R u63 Z2401 63),Z3799⟩,⟨(R u96 Z820 96),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z288,Z4034,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2086,Z3337⟩,⟨⟨(R u67 Z546 67),Z4143,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1370,(R (R Z2270 u112 112) u124 124),Z3641⟩,⟨Z711,(R u128 (R u96 Z1650 96) 128),Z2513,Z3832⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1877,(R (R Z2805 u120 120) u126 126),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4055,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1239,(R u34 Z2128 34),Z3464⟩,⟨⟨Z595,Z4159,Z595,Z595⟩,(R u96 Z1425 96),(R (R Z2326 u111 111) u125 125),Z3697⟩,⟨Z735,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z2958,Z3956⟩⟩,⟨⟨⟨Z405,Z4097,Z405,Z405⟩,Z1288,Z2174,Z3545⟩,⟨Z621,(R Z1473 u61 61),Z2349,Z3758⟩,⟨Z782,(R u67 Z1791 67),Z2664,Z3896⟩,⟨Z1043,(R Z1983 u55 55),Z2991,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z3981 u23 23),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1058,(R (R Z2008 u111 111) u119 119),Z3085⟩,⟨⟨(R u1 Z423 1),Z4106,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3559⟩,⟨Z630,(R (R Z1495 u95 95) u125 125),(R (R Z2378 u112 112) u126 126),Z3763⟩,⟨(R u48 Z792 48),(R u34 Z1802 34),(R Z2697 u124 124),Z3902⟩⟩,⟨⟨⟨Z185,(R Z4022 u23 23),Z185,Z185⟩,(R u82 Z1109 82),(R (R Z2063 u112 112) u120 120),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z518,(R Z4123 u126 126),Z518,Z518⟩,Z1342,Z2231,Z3602⟩,⟨(R (R Z669 u69 69) u73 73),Z1534,(R u48 Z2453 48),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2755,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z304,Z4042,Z304,Z304⟩,Z1201,Z2096,Z3399⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,Z1394,Z2285,Z3661⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2541,Z3840⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),(R (R Z2881 u55 55) u64 64),Z3941⟩⟩,⟨⟨⟨Z378,(R Z4061 u120 120),Z378,Z378⟩,Z1256,(R u98 Z2148 98),Z3491⟩,⟨⟨Z607,(R (R Z4164 u120 120) u126 126),Z607,Z607⟩,(R Z1444 u124 124),(R u48 Z2331 48),Z3718⟩,⟨Z751,Z1763,Z2636,Z3876⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z2965,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3995,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1074 u69 69) u81 81),(R u48 Z2013 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z460,(R Z4110 u120 120),Z460,Z460⟩,(R u82 Z1316 82),Z2211,Z3575⟩,⟨Z634,Z1500,(R u63 (R u48 Z2388 48) 63),Z3774⟩,⟨(R u96 Z806 96),(R u34 Z1813 34),Z2710,Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4027 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2070,Z3321⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,Z1355,Z2239,Z3613⟩,⟨Z694,(R u63 Z1566 63),(R (R u48 Z2459 48) u64 64),Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z1862,Z2762,Z3928⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4046 u120 120),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1214,(R (R Z2115 u73 73) u97 97),Z3439⟩,⟨⟨Z571,(R Z4152 u126 126),Z571,Z571⟩,Z1403,(R Z2300 u61 61),Z3672⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z952,(R u34 Z1906 34),Z2912,Z3947⟩⟩,⟨⟨⟨Z398,Z4079,Z398,Z398⟩,Z1265,(R u98 Z2157 98),Z3500⟩,⟨Z614,Z1453,Z2339,Z3733⟩,⟨(R (R Z773 u95 95) u111 111),Z1777,(R (R Z2646 u119 119) u123 123),Z3881⟩,⟨(R u82 Z1009 82),Z1958,Z2971,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4007,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1083 18),(R u48 Z2020 48),Z3195⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3587⟩,⟨Z643,Z1519,(R u63 Z2396 63),Z3789⟩,⟨Z814,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z251,(R Z4031 u23 23),Z251,Z251⟩,Z1161,Z2077,Z3328⟩,⟨⟨(R u67 Z543 67),(R Z4132 u126 126),(R u67 Z543 67),(R u67 Z543 67)⟩,(R Z1366 u59 59),Z2243,Z3635⟩,⟨Z702,(R u128 (R u96 Z1645 96) 128),Z2499,Z3829⟩,⟨(R u82 Z910 82),Z1872,Z2776,Z3933⟩⟩,⟨⟨⟨Z335,Z4051,Z335,Z335⟩,(R Z1231 u120 120),(R u34 Z2122 34),Z3460⟩,⟨⟨Z591,(R Z4156 u124 124),Z591,Z591⟩,(R Z1415 u32 32),Z2320,Z3683⟩,⟨Z726,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨(R u67 Z963 67),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z402,Z4091,Z402,Z402⟩,(R (R Z1285 u73 73) u81 81),(R u98 Z2163 98),Z3521⟩,⟨Z618,(R Z1470 u61 61),(R u48 Z2344 48),Z3739⟩,⟨Z777,(R u67 Z1782 67),Z2654,Z3885⟩,⟨Z1021,Z1971,Z2984,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4015 u126 126),(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1095 18),(R u48 Z2029 48),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4119,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1332 82),Z2226,Z3594⟩,⟨Z654,(R u96 Z1527 96),(R u63 Z2402 63),Z3800⟩,⟨(R Z825 u112 112),(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4036,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1180 u95 95) u119 119),Z2088,Z3339⟩,⟨⟨(R u67 Z547 67),Z4144,(R u67 Z547 67),(R u67 Z547 67)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2274 u112 112) u124 124),Z3642⟩,⟨Z714,(R u128 (R u96 Z1651 96) 128),Z2525,Z3833⟩,⟨Z917,Z1880,Z2871,Z3937⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4057,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1242,(R u34 Z2131 34),Z3465⟩,⟨⟨Z600,(R Z4160 u124 124),Z600,Z600⟩,(R u96 Z1426 96),(R Z2327 u125 125),Z3703⟩,⟨Z747,Z1746,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4099 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1290 18),Z2179,Z3546⟩,⟨Z622,Z1479,Z2354,Z3759⟩,⟨(R u48 Z784 48),(R u67 Z1792 67),Z2665,Z3897⟩,⟨(R Z1044 u23 23),(R Z1984 u55 55),Z3001,(R Z3977 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3983,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1064,(R (R Z2009 u111 111) u119 119),Z3086⟩,⟨⟨(R u1 Z424 1),Z4107,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2198,Z3560⟩,⟨Z631,(R (R Z1496 u95 95) u125 125),(R (R Z2379 u112 112) u126 126),Z3764⟩,⟨(R u48 Z795 48),(R u34 Z1803 34),(R (R Z2699 u120 120) u124 124),Z3904⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4023 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),Z2064,Z3317⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,Z1346,Z2233,Z3603⟩,⟨(R (R Z670 u69 69) u73 73),(R u96 Z1538 96),(R (R u48 Z2456 48) u64 64),Z3808⟩,⟨(R u18 Z885 18),Z1855,Z2756,Z3923⟩⟩,⟨⟨⟨Z309,Z4043,Z309,Z309⟩,(R (R Z1203 u23 23) u32 32),Z2102,Z3412⟩,⟨⟨(R u67 Z558 67),(R Z4149 u124 124),(R u67 Z558 67),(R u67 Z558 67)⟩,Z1397,Z2294,Z3663⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨(R u67 Z949 67),(R (R Z1901 u69 69) u97 97),(R (R Z2883 u55 55) u64 64),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z385,Z4062,Z385,Z385⟩,Z1259,(R u98 Z2151 98),Z3493⟩,⟨⟨Z611,(R Z4165 u124 124),Z611,Z611⟩,Z1447,(R u48 Z2332 48),Z3719⟩,⟨Z752,(R Z1768 u3 3),(R (R Z2641 u119 119) u123 123),Z3877⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2966,(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3997,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1076,Z2014,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z471,Z4111,Z471,Z471⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z637,Z1507,(R u63 (R u48 Z2390 48) 63),Z3784⟩,⟨Z808,(R u34 Z1815 34),(R (R Z2721 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4028 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),Z2071,Z3323⟩,⟨⟨Z528,(R Z4129 u120 120),Z528,Z528⟩,Z1358,(R u48 Z2240 48),Z3620⟩,⟨Z695,(R u63 Z1569 63),(R (R u48 Z2460 48) u64 64),Z3826⟩,⟨(R u82 Z906 82),Z1866,Z2767,Z3929⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4047,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u96 Z1216 96),(R (R Z2116 u73 73) u97 97),Z3445⟩,⟨⟨Z587,Z4153,Z587,Z587⟩,Z1404,(R Z2302 u61 61),Z3675⟩,⟨Z723,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3859⟩,⟨(R u67 Z960 67),(R u34 Z1910 34),Z2922,Z3949⟩⟩,⟨⟨⟨Z399,Z4081,Z399,Z399⟩,Z1268,(R u98 Z2158 98),Z3505⟩,⟨Z615,Z1455,(R u48 Z2341 48),Z3735⟩,⟨(R (R Z774 u95 95) u111 111),(R u67 Z1779 67),Z2647,Z3882⟩,⟨(R u82 Z1010 82),Z1959,Z2972,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z4009 u120 120),(R u67 Z139 67),(R u67 Z139 67)⟩,(R u18 Z1087 18),Z2021,Z3196⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z644,Z1520,(R u63 Z2398 63),Z3791⟩,⟨(R u96 Z815 96),(R u98 Z1828 98),Z2732,(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z262,(R (R Z4032 u23 23) u124 124),Z262,Z262⟩,(R Z1176 u95 95),Z2080,Z3333⟩,⟨⟨Z544,Z4141,Z544,Z544⟩,(R Z1367 u59 59),Z2253,Z3637⟩,⟨Z703,(R u128 (R u96 Z1647 96) 128),Z2511,Z3830⟩,⟨(R u82 Z912 82),Z1874,Z2778,Z3934⟩⟩,⟨⟨⟨Z336,Z4053,Z336,Z336⟩,Z1235,(R u34 Z2125 34),Z3462⟩,⟨⟨Z593,(R Z4157 u126 126),Z593,Z593⟩,(R Z1420 u32 32),(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z727,(R u98 Z1740 98),Z2594,Z3863⟩,⟨Z970,Z1929,(R (R Z2935 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨Z403,Z4093,Z403,Z403⟩,(R (R Z1286 u73 73) u81 81),Z2166,Z3524⟩,⟨Z619,(R Z1471 u61 61),(R u48 Z2345 48),Z3745⟩,⟨Z778,Z1789,Z2655,Z3886⟩,⟨Z1023,(R Z1979 u55 55),Z2989,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),(R Z4017 u23 23),(R u67 Z175 67),(R u67 Z175 67)⟩,(R u82 Z1103 82),(R u48 Z2031 48),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z512,(R Z4120 u120 120),Z512,Z512⟩,(R u82 Z1334 82),(R u48 Z2228 48),Z3596⟩,⟨Z660,(R u96 Z1528 96),(R u48 Z2446 48),Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4038,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),Z2089,Z3341⟩,⟨⟨Z548,(R Z4145 u120 120),Z548,Z548⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2275 u112 112) u124 124),Z3644⟩,⟨Z715,(R u128 (R u96 Z1652 96) 128),(R (R Z2537 u81 81) u97 97),Z3835⟩,⟨Z926,Z1881,Z2872,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z346,Z4058,Z346,Z346⟩,Z1247,(R u34 Z2134 34),Z3467⟩,⟨⟨Z601,(R Z4161 u126 126),Z601,Z601⟩,Z1428,(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z748,Z1751,(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4101 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3547⟩,⟨Z625,Z1481,Z2362,Z3760⟩,⟨(R u48 Z786 48),Z1799,Z2666,Z3898⟩,⟨(R Z1046 u23 23),Z1985,(R (R Z3012 u124 124) u126 126),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
