import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857237147676) (lf 155655) (lf 155655)) (lf 1482925) (lf 5973286983) (lf 7584194665)) (node (node (lf 96216999387271) (lf 16644423800) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510375) (lf 133605092925651) (lf 1711436585126035516)) (node (node (lf 7896026205551489900678) (lf 126458870415456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396146674501828646) (lf 120410617757850) (lf 3506491)) (node (lf 1288047087694594062) (lf 35738221912093) (lf 128108608643239) (lf 3424627))) (node (node (node (lf 10134560903) (lf 119857371365406) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 15772377291) (lf 134706483585203)) (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 6241853525) (lf 3285391)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 123709890978005) (lf 3162439)) (node (lf 53328528793625) (lf 7084401006900703232156) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (lf 58827831877675) (lf 1679501) (lf 139104933028083)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 1540278906820018198) (lf 3490077)) (node (lf 102814874558611) (lf 136901614280857) (lf 9298167940976811344076) (lf 3391835)) (node (lf 123705863954589) (lf 11806208974138999439392) (lf 7181262891) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 16175079629) (lf 66528305946681)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 4094107701) (lf 66526963769417) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 12685107355) (lf 128658297348258) (lf 3309923)) (node (lf 8265006124671624741008) (lf 11953940565911115726914) (lf 139104396091627) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 1646791) (lf 16175177961)) (node (node (lf 11745239183) (lf 12214362166) (lf 11745239183) (lf 11745239183)) (lf 11745452175) (lf 133604958691475) (lf 139104127525053)) (node (node (lf 84628054252200188107210772) (lf 136354475212896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639155) (lf 68725987057755) (lf 3408193)) (node (lf 10805829783) (lf 103916399665309) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 13355835527) (lf 128653464518686) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 1053962173263995018) (lf 134156727763122)) (node (node (lf 1812111379) (lf 12483076154) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 14295916693) (lf 3449251)) (node (node (lf 32437539397643) (lf 138554169589866) (lf 32437539397643) (lf 32437539397643)) (lf 66524279136281) (lf 139103053766869) (lf 3162443)) (node (lf 18143888220177) (lf 1581231) (lf 136905372803273) (lf 3539325))) (node (node (node (lf 5033287691) (lf 14630469667) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 1663119) (lf 139104664576181)) (node (node (lf 86321931657363) (lf 136352327729216) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 14430126230) (lf 3490079)) (node (lf 120409073885339) (lf 136901614182553) (lf 9298167940976408625308) (lf 3539291)) (node (lf 123708011454623) (lf 1441187618644951072) (lf 129207851638955) (lf 131951059927056))) (node (node (node (lf 86321394720907) (lf 12215238710) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 15101141137) (lf 1693419987324829752)) (node (node (lf 118207768879251) (lf 133055269191766) (lf 118207768879251) (lf 118207768879251)) (lf 12685058227) (lf 1794139) (lf 3162419)) (node (lf 86322065875085) (lf 12550758555) (lf 860261) (lf 3309929)) (node (lf 811043) (lf 14228750536) (lf 139104127639725) (lf 131951596797976)))) (node (node (node (node (lf 89070240874630) (lf 10603487262) (lf 89070240874630) (lf 89070240874630)) (lf 127005875314855) (lf 15638012041) (lf 1990771)) (node (node (lf 11745222791) (lf 12214640694) (lf 11745222791) (lf 11745222791)) (lf 35737416605713) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 101715631349911) (lf 16107044965) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 51133398229021) (lf 3522881)) (node (lf 720663361889681550) (lf 139100906021021) (lf 1908841) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 138549069316126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 7315628109) (lf 66528306159669)) (node (node (lf 5570453523) (lf 133053390143546) (lf 5570453523) (lf 5570453523)) (lf 132504104607889) (lf 1098999269653364884) (lf 3383707)) (node (node (lf 32437673615371) (lf 136355683172466) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023577) (lf 139103053766813) (lf 3342675)) (node (lf 53328528777233) (lf 1532063) (lf 1117020816129196200) (lf 86871082516496))) (node (node (node (lf 9597722763) (lf 15435874339) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 1974477) (lf 136905641074869)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3227941)) (node (lf 120407194820747) (lf 33539064487979) (lf 1585320401323098144) (lf 3408225)) (node (lf 106113677893777) (lf 12953526433) (lf 129758144315562) (lf 85772107743256))) (node (node (node (lf 918828892453707914) (lf 14362722390) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 1728595) (lf 16712106168)) (node (node (lf 118207768879239) (lf 14630559834) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 1558295504352788506) (lf 3408183)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 7047274595) (lf 3342701)) (node (lf 1859747) (lf 15503794375) (lf 1080994218401956012) (lf 86871887822876)))) (node (node (node (node (lf 2617368583) (lf 102265185058846) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 12175328511995280900106) (lf 1666395641519685682)) (node (node (lf 10035244966473436872712) (lf 133053121708086) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 62126769446929) (lf 1089990970954113170) (lf 3187075)) (node (node (lf 828750302635278484) (lf 128658296356966) (lf 828750302635278484) (lf 828750302635278484)) (lf 828762948696850582) (lf 68725987057741) (lf 3227973)) (node (lf 35736342749213) (lf 139101174472877) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 15906480331) (lf 68727597867061)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 1540279456911474758) (lf 3178773)) (node (lf 50031738707979) (lf 136902151184567) (lf 123709890863261) (lf 3490135)) (node (lf 53330676293657) (lf 864793395251757214) (lf 7315742795) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 16107044899) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 1646737) (lf 1135041812513849524)) (node (node (lf 47832447000599) (lf 16241279043) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 66526426882121) (lf 3162407)) (node (lf 8043618172539944263826) (lf 1414163272302936090) (lf 15101296800) (lf 3539297)) (node (lf 123705863905425) (lf 614467) (lf 68727060930637) (lf 102264782405656))) (node (node (node (lf 1215980696489771014) (lf 15436464230) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 12684992653) (lf 63228026183699) (lf 68727329235005)) (node (node (lf 118209782210711) (lf 133055537627226) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 120960977617098) (lf 3211577)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 6913024071) (lf 3285391)) (node (lf 1417379) (lf 15503777927) (lf 925799) (lf 102265050841116))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155772080156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 98967590600866) (lf 7047028807) (lf 7584194609)) (node (node (lf 9731956871) (lf 16912859260) (lf 9731956871) (lf 9731956871)) (lf 11879702699) (lf 118211795902611) (lf 139104664527069)) (node (node (lf 7896026205551422750854) (lf 128657893703776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828630) (lf 1810525) (lf 3522875)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 14698504331) (lf 133605898215603)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 7852466261) (lf 3293443)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 123709890977997) (lf 3211591)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 132506789404841) (lf 3441021))) (node (node (node (lf 2885787659) (lf 1335363) (lf 2885787659) (lf 2885787659)) (lf 58827831861259) (lf 15906611405) (lf 136905641320661)) (node (node (lf 14161436819) (lf 128655746220096) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3359007)) (node (lf 120407060603027) (lf 106115288604825) (lf 8265136760400524181660) (lf 3440987)) (node (lf 123705863954585) (lf 1441187618913452080) (lf 130307900334283) (lf 123154966773776))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 15101173905) (lf 1693419988130267224)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 7852204085) (lf 66526963769369) (lf 3326251)) (node (lf 85837127663781805736280076) (lf 103916399648939) (lf 133056343859362) (lf 3342691)) (node (lf 319523) (lf 1679561) (lf 132507057873101) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 10847144904496058220550) (lf 15638012103) (lf 16175177905)) (node (node (lf 10671480971) (lf 117659958689846) (lf 10671480971) (lf 10671480971)) (lf 11745419407) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 84628054252200188107210760) (lf 138553498501216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957911) (lf 53332555816989) (lf 3440961)) (node (lf 10671579287) (lf 139100906021045) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 1679437) (lf 133605831098546)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 16443482325) (lf 3482023)) (node (node (lf 50031738724379) (lf 133057014022256) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 121510733455517) (lf 3342667)) (node (lf 35736342732825) (lf 1581215) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 2885902347) (lf 14631067738) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 1630351) (lf 134706483601589)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 118211594469526) (lf 3522847)) (node (lf 102815008776339) (lf 7084382990303170461848) (lf 1843297) (lf 3244381)) (node (lf 88521223381137) (lf 12953559225) (lf 129758144512202) (lf 133050571571216))) (node (node (node (lf 95118293082253) (lf 12483674170) (lf 95118293082253) (lf 95118293082253)) (lf 7315234829) (lf 16174882961) (lf 136905641238713)) (node (node (lf 87421443301511) (lf 136353804124246) (lf 87421443301511) (lf 87421443301511)) (lf 12148170901) (lf 1558296054712647754) (lf 3277107)) (node (lf 103914386186389) (lf 102816351084699) (lf 893029) (lf 3178861)) (node (lf 1368227) (lf 1630279) (lf 130307900154029) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 1663051) (lf 64329148424243)) (node (node (lf 11745353871) (lf 126456051843126) (lf 11745353871) (lf 11745353871)) (lf 62126769446957) (lf 981902380739747986) (lf 1139544861982818492)) (node (node (lf 101715094462601) (lf 16241279077) (lf 101715094462601) (lf 101715094462601)) (lf 12282388647) (lf 68725718605853) (lf 3547567)) (node (lf 1318945) (lf 106115557138589) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 1425443) (lf 40134926016521) (lf 40134926016521)) (lf 12416524455) (lf 7315496973) (lf 68727329415253)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 1761367) (lf 3326217)) (node (node (lf 50029859659787) (lf 138554706460786) (lf 50029859659787) (lf 50029859659787)) (lf 94300641436780481642561560) (lf 139103322218709) (lf 3359063)) (node (lf 53330676293661) (lf 1499311) (lf 1117024664621220008) (lf 10939924496))) (node (node (node (lf 10403029131) (lf 15436374118) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 1679505) (lf 139104664330421)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 8929061901273753084066) (lf 53332287348809) (lf 3260709)) (node (lf 120409073868947) (lf 33539064487963) (lf 193520556802080) (lf 3440993)) (node (lf 123705863938193) (lf 12953460897) (lf 129207784521898) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 14631157850) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 63228026200147) (lf 16712007864)) (node (node (lf 118209782161559) (lf 126458467762266) (lf 118209782161559) (lf 118209782161559)) (lf 16443220149) (lf 121510733439179) (lf 3424567)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 7047274567) (lf 3162479)) (node (lf 368681) (lf 127008023060679) (lf 1135037413930401964) (lf 10940022812)))) (node (node (node (node (lf 2617434119) (lf 105563719991326) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 14698520779) (lf 1666395090623021106)) (node (node (lf 9731956873) (lf 136351656640566) (lf 9731956873) (lf 9731956873)) (lf 11216124826914660876304) (lf 1744981) (lf 3195139)) (node (node (lf 828746454143238280) (lf 131956831289446) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515577) (lf 53332555702301) (lf 3260741)) (node (lf 53328528793629) (lf 139101174472861) (lf 66527500509225) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 13758980237) (lf 112434528969722038816768052)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 12617969311018801217558) (lf 3490073)) (node (lf 87421711769747) (lf 136901614297241) (lf 139103322218653) (lf 3539287)) (node (lf 53330676293649) (lf 1581121) (lf 7315742763) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 1974497) (lf 1135043461982617780)) (node (node (lf 30238650327059) (lf 16643981379) (lf 30238650327059) (lf 30238650327059)) (lf 3825639475) (lf 48934106505241) (lf 3211559)) (node (lf 8043618172539944263818) (lf 1414162721943142426) (lf 1859683) (lf 3162467)) (node (lf 123708011454617) (lf 680003) (lf 68727060930605) (lf 105563317338136))) (node (node (node (lf 87420906365067) (lf 15704899690) (lf 87420906365067) (lf 87420906365067)) (lf 15906349229) (lf 102157552558725185994768402) (lf 1711436585663037532)) (node (node (lf 118209782145159) (lf 136354072559706) (lf 118209782145159) (lf 118209782145159)) (lf 31339772796951) (lf 990912328639266970) (lf 3359035)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 6913024039) (lf 3457393)) (node (lf 1482915) (lf 127008023044231) (lf 876647) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 7047159881) (lf 7584161841)) (node (node (lf 96217938927759) (lf 102266795671606) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 133605361361107) (lf 139104664527037)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 1396146674501730326) (lf 53332555817045) (lf 3350935)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 10134610055) (lf 10604027934) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 15772246155) (lf 134156727894226)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 14832804051) (lf 3326211)) (node (node (lf 50029859676187) (lf 133056611369066) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023607) (lf 139103322218715) (lf 3342663)) (node (lf 53328528793617) (lf 1581243) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 1812062219) (lf 14362001443) (lf 1812062219) (lf 1812062219)) (lf 10994736873683535806474) (lf 15906480269) (lf 136905641320629)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945179827) (lf 14430126278) (lf 3408159)) (node (lf 102814874558603) (lf 136902151184553) (lf 9298167940976811344028) (lf 3473755)) (node (lf 106113677910161) (lf 1441187618913452064) (lf 130307900334251) (lf 126453501706256))) (node (node (node (lf 7453250302387237781643) (lf 16912449571) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 16174915729) (lf 1693419988130267192)) (node (node (lf 47832446984199) (lf 128657222615126) (lf 47832446984199) (lf 47832446984199)) (lf 4094074901) (lf 66526426767385) (lf 3211569)) (node (lf 103914654638235) (lf 12550824107) (lf 133056612294818) (lf 3178857)) (node (lf 352291) (lf 1745097) (lf 132507057873069) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 1908937) (lf 16175145137)) (node (node (lf 11745222795) (lf 119858981978166) (lf 11745222795) (lf 11745222795)) (lf 792729753094504590) (lf 120410953375891) (lf 139104597409980)) (node (node (lf 84122774184073) (lf 15435874405) (lf 84122774184073) (lf 84122774184073)) (lf 12416639143) (lf 68725718605909) (lf 3473729)) (node (lf 10671579279) (lf 103916399599773) (lf 127558852591782) (lf 3375481))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 6241755211) (lf 2007157)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 14832803989) (lf 3514795)) (node (node (lf 32437673615379) (lf 136355548954736) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023605) (lf 139103053766861) (lf 3162451)) (node (lf 53328528777241) (lf 1532087) (lf 136904835670185) (lf 83572547584016))) (node (node (node (lf 5033385995) (lf 15033172003) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 13557612686) (lf 139104933028053)) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (lf 133602945163411) (lf 14430027926) (lf 3178789)) (node (lf 120407194820755) (lf 9150449853405433594024) (lf 53332555800609) (lf 3318163)) (node (lf 106113677893785) (lf 12953559217) (lf 129758144512170) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 12886327360) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 16175079569) (lf 16712106216)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 16443154611) (lf 1558296054712647706) (lf 3309875)) (node (lf 103914386186381) (lf 846779546229620890) (lf 958565) (lf 3244397)) (node (lf 1400995) (lf 12027736542807803314182) (lf 139104396091597) (lf 136349643374616)))) (node (node (node (node (lf 1006706695) (lf 11678236702) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 50032947060747) (lf 1666395641519816786)) (node (node (lf 6420178585566483398790) (lf 128655075131446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416572945) (lf 1089988771796639890) (lf 1139544861982818492)) (node (node (lf 6789122479188201341064) (lf 16643981413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388631) (lf 68725987057749) (lf 3178821)) (node (lf 18144022470681) (lf 139101174472885) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 9740205152083657170950) (lf 1425571) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 1679563) (lf 68727329415221)) (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 48934106587159) (lf 3244303)) (node (node (lf 50031738740763) (lf 138555109113976) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 123709890928797) (lf 3408215)) (node (lf 35736342700049) (lf 1499295) (lf 1925227) (lf 11678122000))) (node (node (node (lf 11476770955) (lf 15704342563) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 1843401) (lf 1135043461982863540)) (node (node (lf 30238650343447) (lf 15704342595) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3309861)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 193520556769312) (lf 3490145)) (node (lf 123708011454621) (lf 869298094524989600) (lf 1941613) (lf 11678187544))) (node (node (node (lf 17043571204107) (lf 15033811040) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 63228026216531) (lf 2072701)) (node (node (lf 118208171532435) (lf 128657491050586) (lf 118208171532435) (lf 118208171532435)) (lf 16443154581) (lf 121510733439131) (lf 3506487)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 7047274535) (lf 3211631)) (node (lf 10773348927599370633250) (lf 15503909063) (lf 1135039063399170220) (lf 11678220316)))) (node (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 15772262603) (lf 134706483716307)) (node (node (lf 97317584773261) (lf 138550679928886) (lf 97317584773261) (lf 97317584773261)) (lf 106114751783085) (lf 5973385299) (lf 3227907)) (node (node (lf 828750302635278472) (lf 133056342933606) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953558581) (lf 68725987057693) (lf 3293509)) (node (lf 18144022437905) (lf 139100905971869) (lf 108807456308923179341512744) (lf 3375485))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 1810637) (lf 112434676543674628493180980)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 1540279456911474710) (lf 3522841)) (node (lf 87421711769739) (lf 106115288703129) (lf 139103053717661) (lf 3293529)) (node (lf 88521357631641) (lf 35738222010417) (lf 7181459531) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 16241279011) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 1843345) (lf 2039929)) (node (node (lf 47830836371475) (lf 119861129461846) (lf 47830836371475) (lf 47830836371475)) (lf 4094074931) (lf 66526426882073) (lf 3309863)) (node (lf 8043618172539877081226) (lf 12685107379) (lf 106993846205060452603936802) (lf 3195235)) (node (lf 7084274890716363292816) (lf 811075) (lf 68726792233005) (lf 10201096216))) (node (node (node (lf 9731956875) (lf 16107552880) (lf 9731956875) (lf 9731956875)) (lf 15906218125) (lf 102158438020455122562727954) (lf 1711436585663037500)) (node (node (lf 6715326495144419672198) (lf 138553095848026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 120960977617050) (lf 3391803)) (node (lf 1302559) (lf 68723570860061) (lf 6912794663) (lf 3359091)) (node (lf 1417385) (lf 1035945575462789254) (lf 201218144944230) (lf 10469531676))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 12101532535098123534344) (lf 1657386792527921200)) (node (node (lf 10671497359) (lf 105565330604086) (lf 10671497359) (lf 10671497359)) (lf 11745452199) (lf 120410819158163) (lf 139104664395965)) (node (node (lf 31338296188951) (lf 133055940280416) (lf 31338296188951) (lf 31338296188951)) (lf 1396146124410372118) (lf 53332555817037) (lf 3375425)) (node (lf 10805829787) (lf 106115557187741) (lf 127558852821190) (lf 3277173))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 129207314768011) (lf 134156727894194)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 16443416787) (lf 3350935)) (node (node (lf 32437539397651) (lf 136355146301546) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136297) (lf 123709890977949) (lf 3424585)) (node (lf 53330676293663) (lf 1581239) (lf 136904835915945) (lf 3506557))) (node (node (node (lf 2885804043) (lf 14362632278) (lf 2885804043) (lf 2885804043)) (lf 129204361732267) (lf 1663175) (lf 139104664576213)) (node (node (lf 10182981059645284720658) (lf 133053792796736) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213615283) (lf 118211594469526) (lf 3440927)) (node (lf 120407060603019) (lf 136902151184537) (lf 9298167940976811278492) (lf 3490139)) (node (lf 123705863954577) (lf 1441187618913386528) (lf 130307900137643) (lf 128652524994576))) (node (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 16175079625) (lf 1693419988130136120)) (node (node (lf 87421443301523) (lf 131955757547606) (lf 87421443301523) (lf 87421443301523)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3244337)) (node (lf 121506840682651) (lf 12550824091) (lf 827491) (lf 3211625)) (node (lf 417827) (lf 1745101) (lf 139104127639757) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1646729) (lf 132506990739632)) (node (node (lf 10671480967) (lf 123157516910646) (lf 10671480967) (lf 10671480967)) (lf 1450033) (lf 133605092909203) (lf 139104597278908)) (node (node (lf 101715094462613) (lf 15704342629) (lf 101715094462613) (lf 101715094462613)) (lf 12416639127) (lf 68725718605901) (lf 3506497)) (node (lf 10671546511) (lf 139100906021037) (lf 127008761233574) (lf 3408249))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 7315497035) (lf 68727597867123)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 16443416725) (lf 3547567)) (node (node (lf 50029859659795) (lf 138554572243056) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023593) (lf 121510733389981) (lf 3293523)) (node (lf 35736342732817) (lf 1532079) (lf 1080992019110232232) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 15033720928) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 1843405) (lf 139104933028021)) (node (node (lf 117108525703317) (lf 14630469699) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 118211594469526) (lf 3195173)) (node (lf 102815008776331) (lf 1531963) (lf 193520556802136) (lf 3375457)) (node (lf 123705863938201) (lf 12953559201) (lf 1062978719843958954) (lf 138548129792016))) (node (node (node (lf 918828891648401546) (lf 1425475) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 1080987069563076752) (lf 136905574121656)) (node (node (lf 118208171548823) (lf 123159932829786) (lf 118208171548823) (lf 118208171548823)) (lf 12685090997) (lf 1558296054712582170) (lf 3359031)) (node (lf 103914386137229) (lf 1548349) (lf 1892455) (lf 3309933)) (node (lf 1466531) (lf 14430052551) (lf 139104396091565) (lf 138548666662936)))) (node (node (node (node (lf 1543626759) (lf 100066161770526) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 58829979607051) (lf 1666395641519816754)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 1089990970819895442) (lf 3162371)) (node (node (lf 720660063086346376) (lf 16912449637) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617327796375) (lf 53332555767837) (lf 3195205)) (node (lf 18144022470673) (lf 106115557073053) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 84122371432583) (lf 12214255651) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 14832738507) (lf 68727597867093)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 47834326425623) (lf 3522833)) (node (lf 50031738707987) (lf 106115288719513) (lf 139103322218701) (lf 3424599)) (node (lf 53328528744465) (lf 1433759) (lf 7315742819) (lf 100065222246416))) (node (node (node (lf 13624254603) (lf 15704809578) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 1974473) (lf 1117027414004367540)) (node (node (lf 47830836387863) (lf 16107044931) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273685835922) (lf 53332287348761) (lf 3326245)) (node (lf 6862900449933387776138) (lf 1414163272303001626) (lf 1585320401323098144) (lf 3514795)) (node (lf 106113677861009) (lf 581699) (lf 68727060930667) (lf 100065759117336))) (node (node (node (lf 17043571204103) (lf 1425509) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 63227757748243) (lf 68727329366109)) (node (node (lf 118208171532423) (lf 131956025983066) (lf 118208171532423) (lf 118208171532423)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3522871)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 57731273252903) (lf 3244399)) (node (lf 1384611) (lf 14430036103) (lf 925803) (lf 100066027552796)))) (node (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 8486322024707295297670) (lf 129207314784459) (lf 134706483716275)) (node (node (lf 11879456909) (lf 105565599039546) (lf 11879456909) (lf 11879456909)) (lf 97318524526737) (lf 7852433491) (lf 3260675)) (node (node (lf 828750302635262088) (lf 136354877866086) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136309) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 35736342749209) (lf 139100905906333) (lf 136905372803303) (lf 3391869))) (node (node (node (lf 1138699) (lf 12885426211) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 1941709) (lf 112434676557187076642734132)) (node (node (lf 12013756563) (lf 12885729344) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 1540279456911376406) (lf 3391773)) (node (lf 120407194837147) (lf 136902151184565) (lf 139103053652125) (lf 3359067)) (node (lf 88521357631633) (lf 35738221944865) (lf 7181459499) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 1974417) (lf 66528306077785)) (node (node (lf 30238650327047) (lf 123159664394326) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 66526963769429) (lf 3244331)) (node (lf 33537319477275) (lf 12685107371) (lf 133606435250403) (lf 3228003)) (node (lf 8265006124671624773776) (lf 630857) (lf 110016382146554406048989228) (lf 117657945423896))) (node (node (node (lf 87420906365063) (lf 16241770610) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488486540) (lf 120410953392339) (lf 1711436585662906428)) (node (node (lf 7896026205551489900690) (lf 15033213024) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11437233557518980268054) (lf 120960977551514) (lf 3440955)) (node (lf 1288047087694594070) (lf 68723839311925) (lf 128108608643271) (lf 3391859)) (node (lf 1482921) (lf 1646665) (lf 1974385) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b249bc48b0989 0x24ee3da89398532 0x21f249ec4090899 0x250643c893f8bf2) (w 0x1c1c4a1c7ab0d85 0x1f924a3c17f128b 0x1eac383494989c6 0x25364a283c69297)) (q (w 0x24b448284e30fd1 0x254609a817e929f 0x23ec41788b3034e 0x25602d809492a7) (w 0x2402388c6af0e21 0x1c3a4a4c91f1292 0x255636483c90d5a 0x1c2c4abc7930f21))) (q (q (w 0x256e09a88a692b3 0x1d4a4aec55f0b0d 0x1e463c8895f8f26 0x258e33389618aaa) (w 0x22aa4b2c1a70aa9 0x1d3a4b3c8f3026a 0x25ae0c189699286 0x1d3a4b6c7ab0f19)) (q (w 0x1eac37d496f8f56 0x15524b9c74f12e3 0x25b437749758376 0x25de21084f892db) (w 0xfa24bcc2350b65 0x1b2a4bdc45308b2 0xfac226497d8d5e 0x2606071895092ff)))) (q (q (q (w 0xdd44044983834e 0x20541268818930b 0x261e07884cc849b 0x26262fb85fb1235) (w 0x69c4c5c1350301 0x69c0d187c2931b 0x1efc1fa87c4931f 0x7bc16780109323)) (q (w 0x1b343cc86e89327 0xc02374c1f50582 0xddc1e14995864a 0x2666178865a932f) (w 0x266e31c83790cf9 0x60a4cec4090999 0xb424cfc1a101aa 0x9c434649a185ce))) (q (q (w 0x25c438349a384de 0xf144d3c355134b 0x18a24d4c1a706ee 0x17842e549ab8c82) (w 0xf1c4a28182935b 0x232c1c388b4935f 0x26c619e8202870f 0xe1c1cd8391113d)) (q (w 0x1e7c3d08750870f 0xeac1d488149367 0x26de0e78822936b 0x1e724dcc31b023d) (w 0x1d5c3aa49bb8d62 0x154c4dfc70f137b 0x1bca4e1c3c71383 0x26ec36146a98d52))))) (q (q (q (q (w 0x27164b485528de7 0x271e3cf87a10e11 0x51c00849c9878e 0x1eac39f49cb8286) (w 0x1c024e7c74f139b 0x1e8437e49d18d5a 0x1d1a4e9c6c50dfb 0x272c45249d193a2)) (q (w 0x212c00849d5907a 0x5240a081451097 0x27343ce49d593aa 0x2766298890a93af) (w 0x42433c8670021 0x213c00848419082 0x20f641e8010909f 0x1b5c1f086a70e3d))) (q (q (w 0x277622a83e893b7 0x15644efc5370a66 0x277629189dc93c3 0x14de29b853307d1) (w 0x13fa4d8c3431361 0x5624f1c52d0836 0xfa20acc15b0016 0x1eac377415b889e)) (q (w 0x279e4b6830493cb 0x1c1a4f4c9590ccd 0x27b618289eb93ca 0x1bd24f7c2b706ad) (w 0x1b2418289f18d5a 0x27d63c9873693e7 0x27e625f89f78d8e 0x1e344fdc7ab0e65)))) (q (q (q (w 0x27fe35486c693fb 0x23aa41cc8390021 0x280645c888b064a 0x226a501c52d07d1) (w 0x2816447888b09aa 0x1e7a503c9fb0e9d 0xd1c08f4a098f42 0x1b2635686c89417)) (q (w 0x24224a5c94b0e65 0x283644788bd064a 0x7d437c879b0d9d 0x1ab43aa85528df3) (w 0xb0c35086ea8d5b 0x211c10146a18da6 0x1c5638a83e0908f 0x1a9e0fa86a70dad))) (q (q (w 0x13f236bc733097d 0x19043384a0f817a 0x284e4df83c69423 0x1bc250ac0bf0021) (w 0xc1c1ab8a178dfa 0x286e32086269433 0x1d0250ec55f0b99 0x288639a8a1f8f42)) (q (w 0x19b2511c45b125d 0x167c4714a258c82 0x168c2c64a2791ce 0x19c2515c20f1453) (w 0x108c27c4a2d8636 0x20ac2fb8828945f 0x28ce23a88f29463 0x28d61bb8375101d)))))) (q (q (q (q (q (w 0x28de45583751009 0x28e640583751161 0x28ee3fa83851105 0x4251ec9550305) (w 0x4944774a3f906a 0x17ac2e74a419006 0x1322521c41d048e 0x10342d84a458906)) (q (w 0x17e449145b18c1e 0x48c4024a478bf6 0x1dea524c8ab104e 0x17dc43d46ab8d56) (w 0x1354440477b90fa 0x144c4774a4b90e2 0x1742526c8031216 0x17d2527c26f04f6))) (q (q (w 0xf9c2374a51887e 0x1e4c3c04a5387ca 0x1df252ac6ff0f03 0x29663838a578f56) (w 0xd3252dc5d50c1d 0xf121a6c1fd0402 0x11fc1f44a5d938e 0x29863d086f094bf)) (q (w 0x26ec3be4a638efe 0x29961fb844c9377 0x422abc7910aad 0xd5a07ac0f701ea) (w 0x1e6434b4791934a 0x299e0fa80030d9a 0x199a534c5910cc9 0x18bc4174a6b89c6)))) (q (q (q (w 0x1dfe3d0877e94db 0x1df6358877d0c2d 0x29be49383251185 0xa536ca6d1061) (w 0xff234cc6990d2e 0x18bc30c4a718812 0x29c6538844c94e7 0x1fb253ac4a50a91)) (q (w 0xd6253bc323064a 0xc944364a79934a 0x115c1f44a7b90d2 0x1abe357870294fb) (w 0x155c381c32914d5 0x7c42b14a6b89c6 0x29fe4b8879c8ac7 0x2a0602f80610ba5))) (q (q (w 0x174a541c4210899 0xf2202ec05b00ba 0x17842e64a85864a 0x2a263168616950f) (w 0x1a3a545c62d0d15 0x1a2a546c62d06de 0xc9440d4a8f8bc2 0x2a4e15e861a9523)) (q (w 0x13e4501c5291405 0x2a5e4f58302952b 0x1a3a263c0e9098d 0x2a6e2818a998c5a) (w 0x2a7634882f30d15 0x13e254fc2bd06ad 0x129c24a4aa1890a 0x2a9630585f09547))))) (q (q (q (q (w 0x1a42553c2050b15 0x1e643964aa98956 0x2aae31686668e5b 0x2772394c7990e51) (w 0x24c51f49dd8a42 0x1084280408f811e 0x2abe326868e955b 0x1a02558c93b10f9)) (q (w 0xca44644ab38bae 0x2ade1db886c956b 0x113255cc48b0a01 0x11540ad4abb87ea) (w 0x2af61f783e882b7 0x1fea291c52307d1 0x279c3324abf86fa 0x2b0655b881a93cf))) (q (q (w 0xad2561c43709f9 0xfdc26742b58402 0x29865308740958b 0x1962563c4a507d1) (w 0x2b26336867305e2 0x1562291c5210a45 0x18b433641898312 0x19c411d85ae9597)) (q (w 0x86c2c44acd8cda 0x1ac43ce8680959f 0xae415d8a668d63 0x1a1c179865a95a3) (w 0x7de0fb801095a7 0x7d256ac46707d1 0xc8c3ea49db93b6 0x284c2a84ad790d2)))) (q (q (q (w 0x15141f385469427 0x644030844c8a8b 0x122c2644ad98116 0x2b76255862495b7) (w 0x1a3a56fc48509fa 0x8ec3384ae18a4a 0x1a3c4414ae38cda 0x1a8635081f495cb)) (q (w 0x15421afc35f0d19 0x2b0c2804ae792d2 0x2ba606b817e9587 0x1b12575c5850ac5) (w 0x274c0c04aed8f42 0xddc0d1835715df 0x13b4530830295e3 0x1632530c475057a))) (q (q (w 0x1892579c40d0812 0x274c1ac4af58abe 0x2be613d868a95ef 0x2bee18189ff0305) (w 0x1a2c177827b0405 0xf1257ec67115c6 0x27a41e24aff870a 0x13ac358873e93d3)) (q (w 0x2c0650385548d63 0xddc44e4b03897e 0x1d065768740960b 0x2bb609a84ef12a2) (w 0x1552230c46115a9 0x2c1e0c08ad592d2 0x27e2584c12302fd 0x2c2e57480d709ae))))))) (q (q (q (q (q (q (w 0x2c363d681970fa1 0x13ba267c3f5099d 0x273c2a84b0f8a12 0x1e0a589c4ed1623) (w 0x2c563a386150eae 0x1caa58bc2390079 0xc20c86a50e0a 0x2c6e2f385ca9633)) (q (w 0xefc3404b1d883a 0x17942d943bf8aa6 0x2c7e32586430406 0x18a2590c1930789) (w 0x27c439c4b23856e 0x2c8a592c30313e3 0x33c3fa4b238c5a 0x2c9e0c9819b023e))) (q (q (w 0x5fc594c9ff0605 0x2cb62f088829657 0x1542597c5e50405 0xc1a39bc73712be) (w 0x1d543ab86f50afa 0x27dc0c1495f81c6 0x2b540bf4b31897a 0x27e64fc817e9667)) (q (w 0x168c2c44b3581c6 0xd6a59cc211166f 0x1a04160837b048a 0x1d5c38087a71336) (w 0x220c28485510eaa 0x1b8437689410bc2 0x37400186a30e9a 0x16d4419886f01c2)))) (q (q (q (w 0x1f524cdc1350baa 0x5e43fa4b3b8342 0x19ec33e851306de 0x2cb65968940967b) (w 0x1eac3a785510a12 0x205443589510d86 0x2cfe1c887f48d87 0x2d06284850b1106)) (q (w 0x1d3c4af87ab0dad 0x14245a08ae48daf 0x1b5c2a8495f8a06 0x1c7c1f046d781c6) (w 0x64c08c87d48e3f 0x154425f831b020e 0x1e3c3a887350cce 0x142433d879f0f42))) (q (q (w 0x18b432384af1106 0x17d41098b36820f 0xbc2c44ae58406 0x2b940fe8b1f0b0e) (w 0x157c312864b0c8e 0xc542644ae587ce 0x1b0a59bc6430c52 0x24fa5a1c8150342)) (q (w 0xeb45a1887508b6 0x116c4a0493f90f2 0x138c5a2c8751687 0x3cc07c87d5127e) (w 0x2cdc44084c901a2 0x2b8c5978acc81f3 0x2684338493f858e 0x132405d893f165f))))) (q (q (q (q (w 0xc1249fc6430c52 0x1ed259bc6650aea 0x25440d28b270072 0xc6c53d83a510d6) (w 0x25042f28203166e 0x1c0c3ea80ef102a 0x1e843c786c50de2 0x20d4284867b0f3e)) (q (w 0x18b443c88690baa 0x191c44180d10c96 0x1bba593c4c9168a 0x25be181855112de) (w 0xf1459bc9c70d01 0x21b25a3c3770372 0x69c4b74b49936a 0xe94434886d14f6))) (q (q (w 0x25042f088830a12 0x14f422f85f492df 0xbac3da87f50962 0xb440d2819b0402) (w 0x20d440a896f0d86 0x21aa4b7c2b707ce 0xeac1d8886d168e 0x25042f088830a12)) (q (w 0x25bc07787d50652 0x2ec06888690baa 0x1d3c2a9496f8992 0x69c18186ef0f56) (w 0x1bbe434886d14f6 0x47c1ea82b10079 0xba42588545039a 0xe9416881ff05d6)))) (q (q (q (w 0x220c28486ef1362 0x20544a085e10bca 0x25bc27187d501de 0x152c26480d10176) (w 0x22045938629056e 0x21cc07c8835127e 0x182433640f9968a 0x15163218acd0563)) (q (w 0x1bbe2a789b30cf5 0x18b432388830a12 0x25be0d286d6927f 0x26c6436837710d5) (w 0x2c9e40a89b50762 0x1d5c3d3868112de 0x1ed4284854f0eaa 0x25042f0845f1106))) (q (q (w 0x21a415b88790baa 0x1b0a5a3ca4b10e2 0x20543da81a51336 0x21ac01f808b00fa) (w 0xbe416682cb0022 0x184441a8629168e 0x292c49f888110e2 0x15141fe844d0baa)) (q (w 0x3e643980f9168a 0x12fa2a2c7570e71 0x9444c946c381a2 0xb4400582528e73) (w 0xd5c53f86809337 0x440aa886b06fa 0x1fd409082b7017e 0x220c31488351396)))))) (q (q (q (q (q (w 0x13e428185290956 0x3e62ea80f90a02 0x2ec4e5c4250021 0x12dc1834b478992) (w 0x13ac43481070aee 0x1cfc16680bb0cc6 0x1eac008878f0de2 0x1e7c3ce84250f42)) (q (w 0x175441a85090cf6 0x18ac15b862d0826 0x191c44186431102 0x20522bbc5c30c4a) (w 0x15dc5a24b4b8762 0x2d122bbc87310f2 0x190c2bb8b4d9496 0x15de43885c30c4a))) (q (q (w 0x15dc2138a1509f9 0x189431584ab168e 0x3e607c85c3106a 0x13222bbc7130ded) (w 0x19c237bc4c5005a 0x942264b4f8676 0x2b1656283f716a3 0x26c61d683a71361)) (q (w 0x1a04593896f10d2 0x1d5415b87570f4e 0x142449f854f0c52 0x292c32182b0927f) (w 0x1ed45628871127e 0x250422d845f10ea 0x21cc07c88790baa 0x1b0c083493f965a)))) (q (q (q (w 0x1e3c39a86630ae6 0x142433d879f0f42 0x220c32188810c5a 0x1b0e43c8b450c8e) (w 0x190c37b8871169a 0x21cc49f85c30c4a 0xd5a49fc0f90baa 0x21ac380896f86fa)) (q (w 0x153c3aa83670eae 0xadc44187f50242 0xac44a04b2d90ea 0x1bdc3148b2d1496) (w 0x148429484ab10ea 0x140427c85030a56 0x24fc210893f01f2 0xdae1b5825281f3))) (q (q (w 0x17d41018b3905a1 0x24fe2af82710e72 0x86a596c30710d1 0x157c58f8589062e) (w 0xc541028b2c862f 0x7f42fa85a30b12 0x1e7c3d086f1062e 0x174c02b8061167a)) (q (w 0x34405d8011127e 0x2b941f385d50992 0x12bc325862d106a 0x220c31582b70956) (w 0x3e42af86250c8e 0x10941668010862f 0x2c7c2e985890436 0x1e7e2af81fd04e2))))) (q (q (q (q (w 0x3443d48577060d 0x292c28481070cf6 0x84422d886910ea 0x161c2c483eb040a) (w 0x1e7c2fa82030b46 0x1754439831710e2 0x18b441a8ae507ce 0x220431582b70c96)) (q (w 0x189432388830c86 0x2852083c0f90abe 0x41c56f84f900c2 0x2b94312862b0956) (w 0x3e641a80f90abe 0x41e3da80871029 0xc5e1f485e31281 0x10fc1f4479f81f2))) (q (q (w 0xdae02f836a927f 0xbc10887391335 0x196c2d385870b12 0x18ac2e982ed0406) (w 0x17ac3cf855f0c4a 0x3e41f484390bce 0x273c2a940f9906a 0x69c4cdc4ed0f3f)) (q (w 0x21ac40a886d026a 0x28561d683b5074e 0x1f5256fc1a71029 0x38c5934ae58676) (w 0x1ccc34084bd163f 0x21a43ab87ab0f4e 0x153c50a87550e9e 0x2cb652585090baa)))) (q (q (q (w 0x120425388710562 0x17842f1888307d2 0x21d407c84711282 0x1ed40d288149673) (w 0x2d36071817e967b 0x2ce44398485062d 0x120449f431781f2 0x144c20986b09673)) (q (w 0x2d4e3fa8a3b0ba6 0x12f218bcb43062d 0x19c25aac75313ea 0x8cc3394b578612) (w 0x80a5acc5a70b12 0x129c32283e90bd6 0x157c5ac867116b7 0x129457e868e96bb))) (q (q (w 0x2bf62f3864107d2 0x153a572cae510d1 0x2d863d58b5f8e9e 0xdac27f4b638e7e) (w 0x10e422185eb0ba6 0xdae2af848507d2 0x2d4a38cc71907c1 0xd7413e886d02f2)) (q (w 0x12941d2836706ca 0x124c16882030952 0x189c061830905ce 0x2ce45ac8b5d16b6) (w 0x157c23885d509d2 0x3e457e8883062e 0x84c0084afd906a 0x13fc2d3805f0b12)))))))) (q (q (q (q (q (q (q (w 0x10e42218b5b0ba6 0x12441b583e90c4e 0x20d457e8873090a 0xdae18b855f01f2) (w 0x2bf6108873905a1 0x161c2c4802f1395 0x7f413885b30ba6 0xb141fc821a9397)) (q (w 0x16cc10185870b12 0x16241fc8afc9673 0x2bf60ff855f0b0e 0x12e45a9cb610e65) (w 0x2bf411a858f07d6 0x157c2e988351672 0x2d761fc858e96b7 0x2d9621280110426))) (q (q (w 0x21c42388b3916b6 0x272c25386271496 0x3e449f84890902 0x20d418b855f06d6) (w 0x1d3c0c9855496b7 0x17c02a87ab02e6 0xfe425c80110e66 0x2bf411a858f07d6)) (q (w 0x2ce45b2855f0ba6 0x2d6c28587f50abe 0x21c452586271396 0x120425484a7094a) (w 0x11c441a893f0912 0xdac18b855f01f2 0x161c4bc858e8e67 0x21cc242893e92f3)))) (q (q (q (w 0xf1a399c0f90e66 0x174c49d823f134e 0x21ac436844708ba 0xdbc1ae83cf0326) (w 0x17d415b868f0ab2 0x129c25289cb0c4e 0x20d449f83e70912 0x25e4399887501f2)) (q (w 0xdac18b887d0abe 0x1cce2cf866c86d7 0x220c22d8b2d10e9 0x21cc39988710bc2) (w 0xfa42428481094e 0x3e4238836b0bc6 0x76c3ea40f9862e 0xc5e4348a7b0652))) (q (q (w 0xd6c1b5c135164d 0x190434549cb86aa 0x2b2e565867a95fb 0x3a4596cb3b1029) (w 0x3d641a801101ea 0x2ce60d281bb1691 0x6ec3da4b3b8f6a 0x2d96316867e96b7)) (q (w 0x12fa5b3c13509dd 0x1c741f04b5396a6 0x2da620f84f88e3b 0x189431582ed0cb5) (w 0x2db653d83c496d7 0x2dbe0d081b91691 0x25045b8c45107d1 0x69c0dd810696e7))))) (q (q (q (q (w 0x29ec0dd83c4820f 0x21aa5bac3b510da 0x2cfe09a8125167e 0x17441288315165d) (w 0x1bdc05d8b470022 0x2b325bbc8350992 0xeb44344b798c86 0x4d436b8b7b90d6)) (q (w 0x2df61e3886c8daf 0x8fc1b289cb10d5 0x28b41e249cb856e 0x26d4593886d145b) (w 0x142432186d716ff 0xc2418188689703 0x2e0425a86710636 0x17442098b0f09d6))) (q (q (w 0x1bd4380873f1396 0x1d3c3ab87ab0e1e 0x1ed459c85530eaa 0x2de415b864308be) (w 0x142407c887910e2 0x2e063ab874696f3 0x104c1ab89d109dd 0x80c4358a4f0256)) (q (w 0xba41ae8ae30fea 0x1a34281853d06de 0xadc321883515fa 0x2e0c5bc88829707) (w 0x2b325bcc87501f2 0x3e45bb8b7908b6 0x2dde5b986430c52 0x2cba5bcc1550a01)))) (q (q (q (w 0x14041b280bf16ae 0x2d2c4354b2f8ba2 0x20d42108b2e96af 0x18a407c8b7710e6) (w 0xc0a597cb730c86 0x1bc0bc4b7781c6 0x49412482510fea 0x5fc1b7886b0242)) (q (w 0x1e9c365867f12a2 0x1d543ac87570e26 0x1ed428481a50aa6 0x1f540dd8a6a8493) (w 0xed4077886d10d2 0x1ed41248815136a 0x2504223845f0ba2 0x220426484c501a2))) (q (q (w 0x105458742498a12 0x1db436b80030bbe 0x1e643c586e90d2e 0x1b4407180e101ba) (w 0x7d45a981a50d9a 0xb842b98b2704d2 0x199c331867f045e 0x1eac3ca87a70e7e)) (q (w 0x1ed43aa874f0eae 0x25042ff845f0a9e 0x9244388a4b0d86 0x184443b883310de) (w 0x22041f380f90b6a 0x12bc3168879165e 0x191c44185090956 0x25dc439424996e6)))))) (q (q (q (q (q (w 0x2d145b984ab0492 0xb860d286d68493 0x20544da8b2716e9 0x17442098b0f05c2) (w 0x1c3c380873f1396 0x1d543a787570f56 0x250422f854f0f6a 0x220443c80f90a12)) (q (w 0x2d5a170c871056e 0x12c220ac1250256 0x292c1704697819e 0x18a45978b4310ea) (w 0x2d8437d42e18492 0x21ac525841506ae 0xdbc1ae88750fea 0x1a3428185330a7a))) (q (q (w 0x3e417088830d16 0x18a415b8b2f16e6 0xf4c0b842e18492 0x116c22f85470566) (w 0x25042d884b10d1a 0xb440ff82eb05d2 0x94402f80550496 0xc545a380110ba2)) (q (w 0xb8426486f70176 0xf9c07c883509d2 0x9243148b2f16e6 0xed410082d084a3) (w 0x17c05f815704a6 0x14ac2e8850106ca 0x1a2a170c9770842 0xb8443943158a52)))) (q (q (q (w 0x2dcc07c883504a2 0xd5a124c2490c52 0x4d42a8825192e6 0x14cc34542e1834e) (w 0x220a2a3c64707a7 0x140c28486c38d16 0x1b5e07188688d97 0x25da39fc4130b95)) (q (w 0x164430747558a42 0xf24334828f12e7 0x29ae4368a7b0376 0xb340fe85b3159d) (w 0xfe44c9801104a6 0x18ac312864312f2 0x9bc1294acf80c6 0x116c567436386c6))) (q (q (w 0x10d41f44acf906a 0x28742af85cb159e 0x2c3a567c0f90492 0x1e743a3867f06d6) (w 0x1bec38087ab0eae 0x14241b289cb10d6 0x1bee1fa84c486d7 0x220c210836b10e5)) (q (w 0x18ac3168a1d0c8e 0x157c2e584130c4a 0x2b3c43a824901f2 0xdae1b588828e8f) (w 0xdaa3d5ca7f0cfd 0x107c21b88730d22 0x2b3c43a874707d2 0xd8c20986250c5a))))) (q (q (q (q (w 0x157c31585cb00c6 0x20d407c8249143a 0xd8e0f885608493 0x86a16ac1ef05a9) (w 0x7ac10f421b83d6 0xdae0f88564843f 0x952129c1ed04a5 0x7b412b425583da)) (q (w 0x8760f5821c84af 0xb4a16bc1ef05ad 0x7bc16842d383de 0x15860f789a085a3) (w 0x23a2b2c3bb1561 0x12ac569408b8116 0x9160f28244811f 0x18f22cec5690b39))) (q (q (w 0xf6420c463d8ada 0x18fe2b6863e8833 0xb0a31dc56d0c75 0x79c16042c383ce) (w 0xafe0f382be8583 0x11f22efc56b0bbd 0xf6c23d447d87b6 0x82e0f1820a88f7)) (q (w 0x15721f6c3d707d9 0x3a4522455d83d2 0x1ba60f386e88e8f 0xa41ac3d91631) (w 0x1a9400146a38d46 0x1a6e34d80028d4b 0xa34ec69d0005 0x1b340fa40038d3e)))) (q (q (q (w 0x1b3636781f48d3f 0x7d2367c6d103e9 0x1b540fa46d18da6 0x1b4e38b83e083eb) (w 0x101a1f0c71b07c1 0x1ddc2fe44078e4e 0x1c5e3ba85fc8dab 0x1afa2fec7730bf9)) (q (w 0x1e4c20346bf8f42 0x1aee3ab86ba880f 0x1ada360c7570d81 0x1c4c35e46b78e26) (w 0x1c4e3cc875a8d7b 0x1b6238dc7990e41 0x1e642fe46d98f32 0x1c863cd875c8bfb))) (q (q (w 0x1b3234dc79b0d35 0x1e6c36946cd8f36 0x1c9e3c5875e8da7 0x1b3a34ec78b0d39) (w 0x1e2c38c46cf8f16 0xe3bc80028e33 0xf82368c7790da1 0x1d3439743e18ef2)) (q (w 0x1cf63a6873c8e5f 0x1c72351c74d0d45 0x1c14359471d8e9a 0x1b8e38286e28d67) (w 0x42352c7050d49 0x7ec00841eb83d6 0x7c60f8801083f7 0x420f6c1ed0021))))))) (q (q (q (q (q (q (w 0x7e400841ef83de 0x1c16421801083f3 0x423a6c8130021 0x217c008475790a6) (w 0x1d7642d80108eb7 0x423afc7f30021 0x215c008477390c6 0x463d980108eeb)) (q (w 0x80a004c0090405 0x3c101400d801a 0x159c1ee855c801f 0x157621f8aa48407) (w 0x56a3bbc1a11615 0xc64434477987ce 0x8641b285608633 0xfe44bc858f0ce2))) (q (q (w 0x129c0f6862708b6 0x10d403183e90912 0x157c2e58249143a 0xd5a1b2cb4301f2) (w 0x4ac4b7478b8dfa 0xc2e18585608f27 0x21ec3ccc5fb10f1 0x1e862fd887a8f37)) (q (w 0x1ece006800903dd 0x1f5440a813515d1 0x1fce0c981cf0382 0x189a409c3750789) (w 0x276a421c4930186 0x20522cac5950b2e 0xed44344597876a 0x1d040c04853902a)))) (q (q (q (w 0x216e35186ec90af 0x12f242fc37706ad 0x38c431c66713fa 0xd5a4b7c869062e) (w 0x272e1ba89a18246 0x2d323c5c78b0d89 0x129456e4a45824a 0x189c253862a954b)) (q (w 0x2b3e22d877a9563 0x2b3a569c1811029 0x9ec2f8436586ca 0xf4e1e98acf8d1e) (w 0x25e256ec3830d4d 0x190c3994b0b87d6 0x2cbe24086fa9633 0x25325a2c6a50ec5))) (q (q (w 0xeb443587f306ee 0x25364ac86688fe7 0x340078009147d 0x2d862388628968f) (w 0x8142c64b73856e 0x4945744b758b22 0x76c0ea87d50fea 0xe9c36b4b838326)) (q (w 0x52443546d7936a 0x2bfc1e287f506ee 0x2e1e1d6886a970b 0x13b25c4ca090cfd) (w 0x288425e4b8b93ae 0x11d426e80d709da 0x2e3e20a84ec971b 0x27341be879d0cfd))))) (q (q (q (q (w 0x10541d284ed10d6 0x2e4e37d88709723 0x2e465c88b9588ea 0x1e744e68b95171d) (w 0x2e444368a3b0cfe 0x14d43fa88830a06 0x18bc2908873094a 0x220c1b2887f1102)) (q (w 0x2d0e5a183e90a66 0x20543ea84dd12dd 0x1b125c7c1c903b6 0x21ac0bf837d1712) (w 0x2e264da83a5032e 0x21b2431c0d910c5 0x19fc1c28b271706 0x1d244e6897d0f3a))) (q (q (w 0x2e0e20a847509da 0x2d0c1f484ab1599 0xe94530886a9723 0x1f5443480d9082a) (w 0xc6c28183470672 0xf0c3018680972b 0x1d244e687110f3a 0x21b451d841509da)) (q (w 0x220c2818475172a 0x19c45c9831b0fea 0x12ac25285331722 0xfa429088730a6a) (w 0x21f45a1836510fe 0xd145a3452188b6 0x1d042764b43867e 0x1f540928ae91723)))) (q (q (q (w 0x64c0e481db102a 0x4ac5c5867e9727 0x25141e24b8b86fa 0x4d45c3896e972b) (w 0x20543ea8b8d09ba 0x2e0c3fa81c1039e 0x18bc23a85210ab2 0xf224b7c36510fe)) (q (w 0xcc406b84bd1296 0x21b43ea881509ba 0x7540e781c11276 0x15644a5c19303a6) (w 0x220c4b785130fea 0x11d443e88810a42 0x2e324b7c36510fe 0x76440a87d5024a))) (q (q (w 0x2e1c18b41c7838e 0x1c441e383c906ea 0x13b4436893b0e92 0x64c0e384151726) (w 0x21f423a894b0fea 0x2d320e3c36510fe 0x21a418b881512aa 0xeb41d8886d1276)) (q (w 0x2e3a5c1c193074a 0xf3e1d383cf1532 0x37407080751069 0x214a54ccb090302) (w 0xd5c2788a99057a 0x1c1c4a18971139a 0x21b449d8375078e 0x10545c1886b079e)))))) (q (q (q (q (q (w 0x71c288845d0f6a 0x15640c9894b0fea 0x16d443e85211066 0x25bc1b2887f08ea) (w 0xfac26041c79102 0x17542e543cf889a 0xaf4595496f8ab6 0xc5c43580d51533)) (q (w 0xe9c1d287d510d2 0xc5e0c981db136a 0x144c1c289c90cfd 0x1bec4a049c98c5e) (w 0x6240bf88149707 0x25041fa84cd01a2 0xdbc1e387071286 0x220c5c184a70d1e))) (q (q (w 0xc5c436893b1392 0x15640c9887d082a 0xe44347418988ba 0x2544317886b1106) (w 0x13342ad80d10c2a 0xfd423884a712f2 0x250c52b89410df6 0x205419883c90e0e)) (q (w 0x704436893b0faa 0x6243fa81d5039e 0xfa42ac819308ba 0xd9443f88810a42) (w 0x6260e3887110fa 0x174c0e3c2710be9 0x158c1c8c5cb062f 0x272626286fb088e)))) (q (q (q (w 0x1dea5c1c5210ab1 0x36425e41898312 0x2c9615e8b24970f 0x1852431c32910c5) (w 0x2e3e2ad8b8d8c5a 0x1e341e28a8d0ccd 0x2e4e39d89fb0e22 0x2e5e2ef871d0edd)) (q (w 0x1d9e36687670b39 0x18525a2cb450405 0x2e6e25c8b998af2 0x1dea0c4c45b0311) (w 0x25bc33e4b9d92ee 0x1c2452b8a090c2a 0x1dec1e384210e0e 0x25be0c9862f070a))) (q (q (w 0x38406e80751689 0x197c0bf81810c2a 0x13fc2fc86070242 0x10844a18a570d56) (w 0x17c4383870d0b6a 0xdbc13d85d5078e 0x25bc4418ae10d16 0x1fd45ce8471094e)) (q (w 0x21b449d87b5102a 0x76c0ec81c3039e 0x20cc43784dd0faa 0xd9443f852107d2) (w 0x28fa32fc19310fa 0x18426486f70172 0x11fc386c4f909fa 0x2e7e29083e9168b))))) (q (q (q (q (w 0xfac0c080730899 0x27ec27f84b90242 0x17c438384211286 0x1a2c1b7827b078e) (w 0x20544b7888315c2 0x76c0e1886d1276 0x252c3fa845d0326 0x2e8643e8b9d08e2)) (q (w 0x48427f84210ef5 0x12f439d897d15d2 0xfac5414ba381ae 0x2e4c13d84b90be2) (w 0x25bc4418ae10d16 0x22c436893b0662 0x1f545d188150392 0x121c4a587f51742))) (q (q (w 0x11745ce8471094e 0x64c5cf88710cbe 0x21fc29083e90ab2 0x21cc440887d06ca) (w 0x2ba20c4c45b0312 0x10bc41a465f833a 0x25be2898b8a9297 0x276a5c5c39b02e9)) (q (w 0x1e4a2edc5db0bb2 0xf1415e870712e2 0x21b4435886915ae 0xec41da8b270fea) (w 0x5f40e081c30392 0xbbc5a341c38326 0x19c4345868f0bd2 0x2e220e4c64d15c6)))) (q (q (q (w 0x144c092862d01aa 0x1f543fa867110d2 0x76c0ea83d1074e 0x1d423c894a9713) (w 0x13b4277868100ee 0x250c4e68a090302 0x4941e387070e12 0x20cc3fa8a3b0a26)) (q (w 0x27244384b9d9106 0x2e7e43f847108ea 0x1a945d0c72507d9 0x130425e812f0802) (w 0x1d44a189fb15d2 0xf2451e870700ee 0x1fcc56b4ba381ae 0x64c419886f1746))) (q (q (w 0x5fa3f9c1cf0faa 0x1bc4a181790242 0x8041c480050e0e 0xd2c1dc80fd0792) (w 0x19c4068830f0636 0x12a424184cd15c6 0x21c44e483f5094e 0x73c4a085f90fe6)) (q (w 0x21b443e893b173a 0x220c0e188151712 0x64c22e87b50b6a 0x116c0e48b9f10fe) (w 0xd945c188730ef6 0xfa40c4852108b6 0xc3e567868a8387 0x48427e43658c9a))))))))) (q (q (q (q (q (q (q (q (w 0x24ee09084fe8fe7 0x250c32f8b4d15c9 0x20544368b850e0e 0x4840c3831b07a2) (w 0x129c27f88830ce2 0x64c3aa84210392 0x11743da8b4510e2 0xf46326868a830f)) (q (w 0x2e0c22d81870ef5 0x6241f485210386 0x6262108390830f 0x13220e1c1211699) (w 0x18b4338439188e2 0x49428984ec8a43 0x18b431786c28cbf 0x1d5617986908d87))) (q (q (w 0x1d0a4e4c2f30cad 0x2c542754acf8f02 0x1a2c4e4869095af 0x11945ad83c69393) (w 0x25d2572c60f051e 0x119438787b5137a 0x21b45a385a315ca 0x19241b7839b073e)) (q (w 0x140c2f686cb0d22 0x284a232c50b0fea 0x2d0434846cb8366 0x8142c449758a06) (w 0xaf433489950b22 0x21a453d886d10d6 0x20541da89b50762 0x8be117859c95cb)))) (q (q (q (w 0xed443582bd10d1 0x14f429f83e88b3b 0xe6c58ac6910a7f 0x66c0d387f510da) (w 0x2cfc58a87f49683 0x156c30d4b5b824a 0x2e2623884ea9707 0x172c5cec41309d5)) (q (w 0x2e7e124855f08e2 0x2e8e32384810d2d 0x1f525d2cb6f0aa1 0x282433d4ba78372) (w 0x2eae50a88689753 0x133426280bd092d 0x177a5d7c3f3175b 0x2ec633d867f04d2))) (q (q (w 0x161a3b6c76d0bbd 0x2eba5d9c3f30b42 0x11c42764baf87ca 0x2ede06884c8976b) (w 0x161a079c0f30435 0xfcc2664bb987e6 0x2ef6206860e9777 0x261a5dfc0ef0999)) (q (w 0x157c5b54bc187f6 0x2f162af85ca9787 0x2f1e32384810c49 0x189a5e4c3f30b19) (w 0x6cc5a44bcb8c92 0x12141244b498336 0x8bc3334bcd87d2 0x50c51f422f8cc6))))) (q (q (q (q (w 0x18542ad8586979f 0x178c20f85ca97a3 0x12340a38a3e97a7 0x1c325eac4f909fe) (w 0x2cb2386c5030916 0x3d607a80f701e2 0x2cb65d883df045d 0x15422cbc59714f5)) (q (w 0x2f6633f8bd79366 0x21ac40a8377034e 0xe9c1d683b510da 0x2f0c1f2824897b7) (w 0x2f7e36e820a97bb 0x3e413883e30be9 0x2f862af8bc50ba6 0x3ac09f807f0321))) (q (q (w 0x6ec3ea87f50f6a 0x20540c98b6f0366 0x16225f1c9b510da 0x15425f2c58f0816) (w 0xdd43654b5596aa 0x2f9e1fd84cc8d97 0xc0a5f4c9c502fd 0x21b25f5c577056e)) (q (w 0x3a451f4bed874a 0x30424a4bef81e2 0x7542ac4bf189fe 0xaf409a885297e7) (w 0xa5c197899690a7 0x2f742098b8897eb 0x140c2ac4b8997c2 0xf942048bac97bb)))) (q (q (q (w 0x2fe6068839097ef 0x27225fdc2030c29 0xe3c5a34bfd8bda 0x30065fc84ec97ff) (w 0x300e2d483e51591 0xf1c340828f14b5 0x1d643a887111412 0x14ac1f44a5b8aa6)) (q (w 0x1694564452f8a5e 0x30163fa852b0a5e 0x301e4da886d0366 0x172c2e98443038d) (w 0x1b3c36f8244838f 0x3de07b8be68dbf 0xd5a52dc59f14b5 0x21a415e8c0986ea))) (q (q (w 0xec41da886d10d6 0x26cc3404c0b8756 0xdf4606c5531367 0xbc10d4c0f8a3a) (w 0x16761d8859c9823 0x30462c48c110b0d 0xd1c3ea4c1396b2 0x28b260ac67310da)) (q (w 0x178439f4a2d8c5a 0x1ccc2538ac88e7f 0xc346084c178b3e 0x30662c48b590ce6) (w 0x172a60dc34710d9 0x16a41f44c1d8bc6 0x308602f8252983f 0x17ae2e585d30bd6)))))) (q (q (q (q (q (w 0x2ee2611c5a50b0d 0x3ec5f34bb98b4a 0x1454268854e81f7 0x309e2558ac8984b) (w 0x3082614c59f0e66 0x66c602436986d2 0xddc516867e980b 0xeb4436886b145b)) (q (w 0x2e3c3364c21874e 0x13e25c7c5a51832 0x293c3484bf197e2 0x179c1f44c2b8bd2) (w 0xda42e94c2d8d22 0x19ca1b4c4ff1856 0xddc1e24c2f868e 0x30ce0a184fc9863))) (q (q (w 0x306261ac377078d 0x107c58d4c378b3e 0x1b6e36d820a9873 0x30ee1f2840d1591) (w 0x1962600cc0102fd 0xe7c3484c3d85e6 0x2e32620c5e9187f 0x193c5a34b8d8406)) (q (w 0x2e9e5d3886c9887 0x61e1f283e7030d 0x1962622c5630b95 0x196656685af03fe) (w 0x311e1ce839f168d 0x1a3a624c3771425 0x140c28587f5188e 0x142c62087f49897)))) (q (q (q (w 0xdcc34f4c4d8a06 0x31466238694989f 0x18aa52eca5d0cfd 0x280c57e4c538922) (w 0x296a62bc0f918ab 0x6cc4364c5986ee 0x2d1c3fa839918b7 0xb4262ec2ef188e)) (q (w 0xb9c05f830906ce 0x317e06a817e8613 0xfa2630c1b90aa9 0x140c3404c63887a) (w 0x21b426b8c6098cb 0x318619d83390faa 0x2d7a633c5031275 0xd045d34b5f8a12))) (q (q (w 0x28a5a1cb471686 0x69c5a54ba780d6 0x31a618d86729697 0x2ffa635c5ef0d19) (w 0x210c3124bff85de 0x31b62af8bb89087 0x2fc202dc05b04a5 0x31be0c481c707ce)) (q (w 0x17ec3bd859f10f1 0x6345694c7190f6 0x12e423885010242 0x1d643a7897d13f6) (w 0x161a639c0730aa2 0x22c5694c7587ea 0x106c5f84ad380e6 0x31e620e83e898ef))))) (q (q (q (q (w 0x20d439283df07d9 0x1341efc0ab0d4a 0x12e427584ed003a 0x27ec4e68c7b897a) (w 0x94a63ec54f0e9e 0x13c1ad4c7f84e2 0xa6c36686e49903 0x320e3268acc8dcb)) (q (w 0xfa4642c53d0391 0x320e1f28c82990f 0x31c42fd8c7510f1 0x1132644c87b06d6) (w 0x12940e44c8b80fa 0x323637d83f5175a 0x2eb41f484471635 0x1f451f4b1b97ee))) (q (q (w 0x3d43cf40838106 0x1134209842509d6 0x120c3998a530106 0x11c45d684cd094e) (w 0x13a443a86fb07ea 0x94045809481eb 0x13ac209844d0b9e 0x131426684710906)) (q (w 0x173c22385ca8b9f 0x154c3a789cd0b9f 0x1ed43048b39191f 0x17545d44c9188be) (w 0x2ea62a98c8f0ea2 0x2ea45b781bb1829 0xfa4648866d0c5a 0x250422f84510f6a)))) (q (q (q (w 0x21d45fb80f50ac6 0xf2c1d04c1589d2 0x268c29e835f05de 0x7242e6868d0ce2) (w 0x220c58d85e10c9a 0x3d460a85631282 0x106207ac4e91912 0x1ed21afc7150e52)) (q (w 0x21b40b881bb00d6 0x1fd41a38b43019e 0xdbc0af867115c6 0x19ec34083e90c5a) (w 0x64c09088831876 0x186c16f863e82bf 0x19341f442df8c2a 0xaf40d38b568797))) (q (q (w 0x31841a3886910da 0x185430d862d0ce2 0xefc60d86708e53 0x176433d86070c5a) (w 0xefe2c8859f10fa 0xefc38b85d91595 0x80c3b087210e3a 0x1aac3c0879d0e52)) (q (w 0x21dc3a28743139a 0x154c612856f10de 0x153c26b87d509a6 0x176626b8ba4877f) (w 0x1c5c39987211719 0x1a323a2c56f10fa 0x2d0c62e89a38bd2 0x1d8410182de9597))))))) (q (q (q (q (q (q (w 0x2c6e1f0871d0f0e 0xf7a5abc10710d9 0x13425c84bd003a 0x72c035817087bf) (w 0x2d1c4368a3b019e 0x19c45718341068e 0x19ec340862d06de 0x10ac21783e908de)) (q (w 0x134426b835f0faa 0x1342ff83df09a6 0x13ac27687450242 0x27ec4e68a571412) (w 0x21bc43b874f0ea2 0x15bc23a88751066 0x18d430c4b8d9106 0xa5c40a86a70b3a))) (q (q (w 0x2d0c4368259034e 0x16764198877068e 0x47c068809b079d 0x26e33884af0232) (w 0x167460885910c0d 0x2d643b1809b18c2 0x17fc2ad820308de 0x295c35587450e52)) (q (w 0x57c3ce87a513f6 0xd7c215842f07d2 0x13b43ea8413009a 0x64c26984d709d6) (w 0x30942a9854f077e 0x21dc4418c3b171a 0x21fc23a887510de 0x2e3c1f4409b8ade)))) (q (q (q (w 0x1fd458d842b190a 0xf7c20a84d309a2 0x273452b84eb09da 0x20cc437887713f6) (w 0x15bc2da84750cba 0x30bc5ab415f8cea 0xfa41f885a5089a 0xd7c3fa842b190a)) (q (w 0x13b4209804d082a 0x16d4437887709d6 0x1fd41a38c5a877f 0xfa43268c850ce2) (w 0x10ac2ad8c19081a 0x1d0c3c08b1b0e52 0x134c26887d5077e 0x1d3c2a9854f0bb2))) (q (q (w 0x15bc04d867502be 0x11d432e886f10ee 0x21d407a887110fe 0xac42e5409b8b6a) (w 0x15e430a815f8c5a 0x57c33d43bf8826 0x12e4269835f085e 0x13b4209804d077e)) (q (w 0x273452b8a0909d6 0x21dc3a7875113f6 0x126c2da847510de 0x13622b845107d2) (w 0x2734441873f09d5 0x2ce42a9874f009a 0x158c4a0845f0f6a 0x21fc23a809b10f2))))) (q (q (q (q (w 0x13643a80f510e2 0x135c0dc87370971 0xcec19c87d510da 0x21e42c38c1307d6) (w 0xdac63885fb0ce6 0x21c423a804d10f6 0x13643f887501ea 0x20540d2896b0aa5)) (q (w 0x1cc041818f0f6a 0x26e0688421089a 0xfd424684cd1912 0x2fc207ac8710df6) (w 0x25da0afca030392 0x20520c7c4ab094e 0x4843fa8b4d1816 0x10844bb85010a5e))) (q (q (w 0xd7e26b8b868673 0x1c445bf8b2716c9 0xefe3a88a090eb2 0x1056260807312fd) (w 0x11c41df80e30306 0x108461088690672 0x1d64357897d0e22 0x1d44504874f13f6)) (q (w 0xefe6028c068673 0x19b4041857f0899 0x129c2438a530312 0x25dc5f88c1707ce) (w 0x30ec19c83bf877e 0x3d421084b31106 0x134439887510fe 0x8cc186821a8673)))) (q (q (q (w 0x16942268673004e 0x154a186c3f115e6 0xc340af8339077e 0x21cc07a84b30842) (w 0x304a07ac875009a 0xfa2186c6730676 0xf9c63b433986ca 0x167c501833906cb)) (q (w 0xefe1b58c190b4a 0x3d41b58c711831 0xfa42558b4481eb 0x10fc5288c3b0562) (w 0x1676206866c8857 0xda450185d98d06 0x172c2e982710856 0x21cc4388c890842))) (q (q (w 0xfa40c782b08857 0x10fc61d8a510c0f 0xda42ec815e8c6b 0x172c2e982710c6a) (w 0xfa20afc5630842 0x1e821e8ca0307a2 0x158c21584b302be 0x13443980f510f2)) (q (w 0x3d62108c6e809b 0xb7a0afc52f09fd 0x741f642df8f0e 0x19ea215c4bd0972) (w 0x176631786630c02 0x18d61f485e71391 0x2b5a355c47518f5 0x113420985c30d86)))))) (q (q (q (q (q (w 0x1294241855b0106 0x11c45d6897914a6 0x220437d83f5175e 0x31f2394c87310fe) (w 0x1ca44388a4b08ea 0x21d4419886f0ade 0x21fc43985b5009a 0x18bc59647299282)) (q (w 0x19ec2178bb08e7f 0x185456b87810f46 0x1c5c3b587210406 0x2a3c441862f0bfa) (w 0x2eb423884a5094e 0x16d42b783f50df6 0x1d162ff887f10e6 0x173a3d1c62f1751))) (q (q (w 0x27343d188830bc2 0xfa459c85530e9e 0x2fdc22f84510f6a 0x21cc44087450ac6) (w 0x295c5cd45cf90fe 0x11d43178b5f13f6 0x295c3908bfa8e8b 0x18bc3a28b5f0e2e)) (q (w 0x31123a2c4750bfe 0x13ac1ef84130ade 0x2ce44fd89cd1626 0x117c2a787b50e9e) (w 0x11d43a288830bc2 0x1ca42e788711496 0x21d4419886f10e6 0x16d443f804d1102)))) (q (q (q (w 0x1334246809a8b9f 0x250404dc3f50df6 0x28244ab85d88e53 0x17662a787510ea6) (w 0x25fa3a2c87d10fe 0x30452984b90106 0x25dc27f863508e2 0x20523d1c4211406)) (q (w 0x12dc2808183031a 0xd20c6c07308e2 0x2643598331065e 0x21b449c87250792) (w 0x12f400e86d707da 0x1cc59c8c73031a 0xfc422c844d0f6a 0x1adc4fd87a307fe))) (q (q (w 0x1d643a7871112fa 0x21c443e856f0a9e 0x108452587451106 0x250443a804d1102) (w 0xd62e788750e52 0x154a04cc09b10e9 0x1e9c4de845f1676 0x1784441862f0cf6)) (q (w 0x2642b185cb0baa 0x21fc026888110ea 0x26601a85cf0842 0x1cfc4418a03151d) (w 0x255c2fe87650ed6 0x1d443a9818f1412 0x114422b854f07d2 0x17fc2da887f0ade))))) (q (q (q (q (w 0x220c31786ee8137 0x158c2e585d50bc2 0xd404c8a4b0136 0x220443a85cf0842) (w 0x294a01ac87f009a 0x1bec5d684830106 0x2fbc3ea409987ea 0xf2204dc4e3099a)) (q (w 0x30720c6c6690c0a 0x2b4c4bf44b7883a 0x11c409080c10972 0x173e210897709fe) (w 0x2b9459c8b5b1801 0x1644331862f1106 0x15dc4e6895718ea 0x1d643a7875312fa))) (q (q (w 0x21fc44088750a9e 0x117c3da860910e6 0x103402683f512f2 0x17f601a836b18ea) (w 0x13343ea800501e5 0x1bea079c4e30136 0x25e422883e908fe 0x8d407985fd081a)) (q (w 0x21d41fa8c750b1e 0xd41b5804d1102 0xbe442982be8bfb 0x9c31886ed0436) (w 0x185430d86a3046a 0x2ac2c78587089a 0x7420985bd082e 0x12f427584ed07d6)))) (q (q (q (w 0x27ec4e68a570972 0x21cc23a854f0e9e 0x7643d883310de 0x220a055c0cb0189) (w 0x198c31786c31406 0x19fa15fc5910c12 0x220c51d86318c5e 0x13e2359ca030a5e)) (q (w 0x11c443686b3088e 0xfac5a984b90dae 0x1dec22b82bf0b0e 0x1d4c4fd8a0912ae) (w 0x742a7874f0ea2 0x21d42fe88711496 0xd41b5804d1102 0x10344bc401d90fe))) (q (q (w 0xd400e879a809b 0xd61f28542803b 0x17f614982970d4d 0x1ace40a81210301) (w 0x1a3a35bc0e30305 0x1fd429886ed8736 0x12e41f58bd08ddf 0x11c42df861a8e53)) (q (w 0x1d1607c8b9e8e7f 0x25723b2c2db0dd1 0x11c412485a507e2 0x104c210887309d6) (w 0x744a0876b97c2 0x2fb23d1c74f139a 0xfbc12447a59696 0x92424483e890a7)))))))) (q (q (q (q (q (q (q (w 0x24e61fc83f1147e 0xe9c1da8adf10d9 0x21d43d1854e92d7 0x2f123d1c8810ef6) (w 0x2f1c07c83e9083a 0x2bf24bfc55f18da 0x315c07c8843154a 0x12e41f5895d0b4a)) (q (w 0x2bd4238897f10e2 0x27ec4a086410abe 0x2b8c5654a3b8e9e 0x190451d85510ce2) (w 0x116459783e89477 0x2b2e59c87b508a6 0xee2569c57f0cd9 0x1bbe0be819b0dde))) (q (q (w 0x22043d18a3b0ef5 0x25723d1c01d10ea 0x1361fa855f009a 0x1e8c32e8a3b8ef6) (w 0x2d8c5c44ad7803a 0x10845f04adf8ef6 0x21cc596c77b15cb 0x1e8c32e8adf165f)) (q (w 0x2b7e4a08875003a 0x11c41f28b0b0971 0x1d12585c6251086 0x198c2c8895d07e2) (w 0x27344ab8b0b0c5a 0x21c43a7875313f6 0x153c2af84e90cba 0x10344ae47458ef6)))) (q (q (q (w 0x157c61c8bcd07e2 0x26545ba86689617 0xadc165886914f6 0x2c2c3bd42cb90da) (w 0x2b5c3a288731687 0x7456f87a310ea 0x1dac3bd47459282 0x1dae440874f139a)) (q (w 0xc023d1cacb0aa5 0x21a408d8acb8636 0x15dc10c802b0046 0x2ac43a48a3f056e) (w 0xfa45cf84a90912 0x1694102824901f2 0x21cc49c895d0b1e 0x2f84572841d084a))) (q (q (w 0x135c3ea877b0abe 0x22043b587a310e2 0x1dae32186248047 0x2f323d1c8530989) (w 0x2502429c45908a6 0x1d1400e88750046 0x210c2528afc8047 0x25fc5858af501f2)) (q (w 0x250432085a50abe 0x7401186410cda 0x292a011c77b1102 0x1d144a0865d1476) (w 0x8e0118875003a 0x29f23a2c45307d1 0x187463a493988a2 0x28ee2cf87330df6))))) (q (q (q (q (w 0x115c3d1848116e1 0x2b5e24784c88f47 0x1e8e43c87a30f41 0x8c00e8a3b9476) (w 0x12f40718baa95bf 0x190c38889fb16fe 0x1d3c59c847110e6 0x9245e683e90eb2)) (q (w 0x114422b854f0f6a 0x1e62572c87108be 0x21ec2288a7d1632 0x7443a8adf15ca) (w 0x24e256fc8830046 0x28ec4404ae58902 0x1a7c05786989477 0xa54181804500ee))) (q (q (w 0x38c5a6818306fe 0x2dfc1e283c904b2 0x15dc434886d168e 0xd1c1a0871112fa) (w 0x2b8c3ac831b0676 0x2ce432185530ce2 0x114422b87b507d2 0x21c426b87d508be)) (q (w 0x21dc4418adf1476 0x7443a883310de 0x922022c0231102 0x2a9219dca8f094a) (w 0xfa457e833b06c6 0x16a439984510562 0x220402286410cda 0x922022c023003a)))) (q (q (q (w 0x1b6a51dc3e90902 0x26541e4869b0446 0x21a453d803f01ca 0x20cc43783ad1326) (w 0xb2a072c86d056e 0xb8440a42cb874a 0x16ec1aa46db876a 0x1bea56fc3770d02)) (q (w 0x1e8e3d18ae595ca 0xc6c07180270631 0x22c3348815012a 0x174422685730c46) (w 0x34420983df0b96 0x12e425e84eb07d6 0x27ec4e6895709da 0x1d3c3a9848910e6))) (q (q (w 0x11442a783e9179a 0x92407c847108be 0x21c4419886f0b6a 0xb42013c65d1496) (w 0x14bc27e409585d2 0x48443987f508e2 0x21ac4c08b09097a 0xe944da86d7169a)) (q (w 0x18a218cc3a710d2 0xeb41658a7b1556 0x2b7c591867e8597 0x21e4165886b06ee) (w 0x1a021efc86d0bf6 0x28542dc8869163e 0x121425e887309d6 0x1d3c4e689fb08e2)))))) (q (q (q (q (q (w 0x15ce2a787511412 0x205459383b516d9 0xa543744aab90da 0x284c31c8adf0522) (w 0xeb44d88bdb10d6 0x2b455580e310d2 0xf7c1f584bf0972 0x1c4430888770ae6)) (q (w 0x27ec3ac86af0aee 0x1d4c4ab87511412 0xc64436854f0e9e 0x11441f4845f0f6a) (w 0x1d3c4fd875912fa 0x117c3da8b390a9e 0x21c4441802710f6 0x1e8c22b865d1496))) (q (q (w 0x114011801d10ea 0x2f1c37d8362804f 0x11441f48a3b0902 0x21cc1b786da87bf) (w 0x191c18a868d14d6 0x2654434457390da 0x18242c682050626 0xb2c15b886b0ae6)) (q (w 0x191c22f87b50c52 0x285453d42cb90da 0x1a3c439836f078a 0xb2c23884a5090a) (w 0x1c44438831910da 0x27ec3ac857712fa 0x15443a989570e9e 0x191c32e83df1496)))) (q (q (q (w 0x165a165c45107d2 0xdbc43983c505c2 0x1d64388868f09f2 0x3022170c86d0aa2) (w 0x14f443987f50256 0x39443582e11406 0x11c40568629056e 0x111c1fc84b9097e)) (q (w 0xc64165886d07d6 0x191c19d879b0ade 0x1abc4fd845107d2 0x1d3c388897d0aee) (w 0x21c452585510eb2 0x1ed2072c65d07be 0x394165cb3908be 0xb862f08bbc81cb))) (q (q (w 0x114013845701c9 0x7600e88750046 0x1aaa011c437158d 0x15443a789fb139a) (w 0x11658c8938804f 0x198a072c59f18e9 0x168c079431392c2 0x3ce1fa8c750b1e)) (q (w 0x2f9c2b185eb0311 0x5241fb844d004a 0x1dec21084ff17aa 0x21cc28e87f50a06) (w 0x21d400e88830a12 0xf7e1fc844c8677 0x51c5298a3f0106 0x13fc5f885630182))))) (q (q (q (q (w 0x1dec4bb842101ea 0x21cc28180f58676 0x7428e87f50a12 0x173a19dc88310ea) (w 0x1d643a7897d13f6 0x7428188750aaa 0x174c2f28252886f 0x292c39985630b96)) (q (w 0x11fc0c78871086e 0x13fc1f48149028e 0x25dc210845108ae 0x21cc28e87f50a06) (w 0x15ce43a801d0a12 0x1644440862f0625 0x21d43cc8c7501ca 0x165e438887b1106))) (q (q (w 0x3ce07280f31101 0x21d443885970f32 0xdac61b459790f6 0x17ae3a785548b9f) (w 0x11c45178bcf09f9 0x16442c3872907f2 0x26f42aa46ab8cc6 0x140c4b086aa8db7)) (q (w 0x1424439851d0fea 0x18bc2f58a5713f6 0x173c4408875003a 0x220c2b9836b0b2e) (w 0x21ec3cc887f0676 0x173e19d88830ae6 0x173c5258c370f31 0x21ec1b585970966)))) (q (q (q (w 0x21fc43a833b0ae6 0x21cc386833b9106 0x21d400e88830a12 0x165e2488c328ae7) (w 0x29f22e7c3f90b19 0x1aae20d85eb890a 0xb02394c4ff09fa 0x2e14375835705b6)) (q (w 0x1d4436800306ee 0x1abc4fd81810632 0x38c06e871112fa 0x2ccc3da87590e9e) (w 0x4c22f84570aaa 0x4fc4358a3f102a 0x1ca40908149028e 0x20cc43784370ef6))) (q (q (w 0x165c2b988710c22 0x21cc28e87f50676 0x140c43a88830a12 0x10dc3d04013803a) (w 0x21cc0228b2c8293 0x7443a88830a12 0x114422b8bcc808b 0x21e44a085fb10f6)) (q (w 0x15cc0098a4b008a 0x220c28488730676 0x1132009c01d10ea 0x1161fa84250132) (w 0x170c0bf8b3f0d25 0x2eb44bc80d1094e 0x11345fb84cd0dee 0xfd43ac897d191a))))))) (q (q (q (q (w 0x4c439801d0a06 0x294c24b8ac48677 0x28fc19d80830892 0x3dc51f4045808a) (w 0x2054045844d084a 0x2dea022c3f5008a 0x1bea07bc98b133e 0xcee1fa84cd017a)) (q (w 0x21d42aa8871008a 0x8c42c640458ef6 0x311c2d1860f0ae7 0x1bea349c5e10d22) (w 0xfa434a8729894e 0x8d462384510c12 0xdac2c785871766 0x4c28180450d26))) (q (q (w 0x74439850b0fea 0x11643883f510ea 0x1e6e06080b9099d 0x2cfc06481cb02e9) (w 0x205407b81810faa 0x12c207bc073010e 0x109412947a38c5a 0x25d44d8c5cb0b9a)) (q (w 0x1e8450ac5e1189a 0x11443c85631282 0x74009887510e6 0x2204212809a808b) (w 0x1a4c04c8c85089a 0x26643a83f5175a 0x158c04dca151281 0x142c3fa80990d27)))) (q (q (q (w 0x74281887510e6 0x86c18886708133 0x129c4bc82350056 0x161c0798bad099a) (w 0xfd437d8baf0b1e 0x26443d836b0f32 0x21d40098871008a 0x18b43c68662808b)) (q (w 0x8d42158c4b13f6 0x163c2c3871b0b22 0x27241ff85c30e2a 0x140c43788770c6a) (w 0x21fc23a85050a0e 0x198a04cc8810ade 0x1c443c783c70c0a 0x185443687850efe))) (q (q (w 0x1a44361836f0736 0xf944bc855b0b86 0x142c3fa85030132 0x11423a8875003a) (w 0x21f4009887310fe 0x166418940999102 0x25d402d85d081e7 0x7241f4405b989a)) (q (w 0x140c226805b0bce 0x10d4643405b90ea 0x197458d83ff00b6 0x4c33a886f10ee) (w 0x142c3fa85050a0e 0x15bc2da8875003a 0xb7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,138553498910752),(14,15033811036),(17,121510196502728),(19,156547503123621811077211596800598703620128),(26,8265136760399987286172),(34,8929233057850399047712),(38,9150679567226556440791),(45,503659280031295984295782538070361580912672),(46,129207784038539),(65,95667310698639),(69,10671505551),(71,136355885326525),(74,851282596369686674),(76,2765621837830583549783401981531092153061277728),(77,626468692756824961649172258907),(85,64383048328715367900954771),(114,1121528813870399703),(121,36574286196927723263828000),(122,623994928667364426272321421469),(123,3189350965702502511080575947260325403938218016),(124,1094505017351143598),(125,127008022913159),(131,783704956753944609),(164,67707926356006484484743200),(172,981886983952629915),(173,1843412),(175,986399382491603098),(195,15101239470),(196,9298240006267967594700),(198,931027628072796158036596424736),(199,134705946779861),(225,10552235715936553009183),(227,9298240006267967611082),(228,9335174026811630330030),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194620672491619),(261,1324114368224616454),(269,819750800968704134),(270,1035927981128999046),(271,1035927981531652230),(279,931039717331005828323848421448),(290,1342130966025822218),(292,1094503916161794222),(294,1058439931279917086),(296,1589803657770450970),(297,837765199746654346),(298,1053944579064430763),(299,1053944578930204810),(344,136905574195437),(346,8855301946026721869968),(351,7626782768499973199968693178490968),(352,11289920813158069854226),(353,11289920815357093109778),(357,132502828884001),(360,837769598330101906),(361,1089973376620331187),(362,1089973376486105234),(363,1089973376620322962),(367,990463861641951598581708914770),(368,1139543212648112304),(388,12416606363),(389,837771247530205330),(390,9187523510829667696793),(391,9335151511563212128460),(393,4464634540575601393696),(394,1139544861982810325),(395,76171182140359338062610634),(396,846837432446869473892313522208),(412,76473745650166570851860680),(413,15503909011),(422,1116998273120780461),(431,12618009843415447429145),(433,15705358563),(434,1089992070801309901),(436,76473229078274415552708782),(437,16242262243),(451,851266649557827642),(456,14429634643),(479,626472924439951530761601597614),(485,1139547611365736648),(487,12618482751613226860566),(488,9335174027361318961352),(489,626471413208890032881827225804),(495,127007150162055),(496,14794739153262386675778),(502,1468229558448218118),(515,15532626932808100134920),(522,12618482721376321060879),(524,1486246156249423882),(533,103375185313602399407587400),(539,71032657030088467705159712),(560,16175079636),(562,42041764588988573802080704688280002648),(573,12470404365078758055954),(574,12470512453668838203410),(603,132506923581645),(611,968389381894381715),(615,127008023134358),(656,16711614581),(657,123709890977992),(663,121510733349021),(667,139103322218696),(671,139103053611165),(674,3514711),(675,1139544312227045589),(683,1697910392007360544),(686,130307832815788),(688,837771247731761298),(689,16242229475),(690,1080959577744744497),(697,1044962120431968425),(699,3547447),(714,20106703344301110340738612848971055138),(715,1094495670428213395),(718,16712106185),(728,9150670557827942449320),(743,127558852329607),(748,37783396492999085485949016),(749,20771479616325677961960456857401491490),(751,13429734148749316948012),(757,1094507215300747468),(766,123616834470152191827386402),(771,75264524669136513130922184),(792,14020088512500852293692),(794,76473708765686172443377864),(797,13724918087124272185396),(798,13724936101522781667380),(799,13724936103172250435636),(812,623997044361407792909817381064),(815,12765709898993713274909),(841,626470808561494742385832992859),(843,9003002017000365203609),(844,14351864145614343323654),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,1094507215300747467),(854,235851754471456),(855,3547451),(856,37782916774058281973399612),(857,10552321323368846721038),(859,10551929453568162258958),(861,3514649),(862,3547417),(863,3416349),(864,3514653),(868,3514655),(869,29319845722916825340444701),(870,14499591230488700059682),(871,14647165183078376472610),(872,14794739135668052885538),(873,14499591248083033849922),(874,217710819360870),(875,106114549735447),(876,3186983),(877,235851754438688),(879,262473513392650549699564290058),(881,3350827),(882,277328793864097631546246447120),(884,282280554095039643588122443794),(886,1139544860908855453),(887,5132053810658595515279968819224607),(889,3121439),(891,14430126215),(892,11548112178695171801122),(893,15503909074),(894,3416379),(897,13872496542762679066649),(898,80273610948675),(902,1094495120404103261),(904,3547457),(905,3187043),(906,14315123807345938333762),(907,215511796105318),(908,14647165200672710262850),(909,3187015),(910,14942313105852063088706),(911,15052993570294320398402),(912,3219811),(915,3252579),(916,134705678311637),(918,3187027),(919,3318099),(921,136905574195431),(923,1544788004676763680),(924,8966176068551625236614),(926,3318105),(927,13651540937295543025707),(928,2842911),(930,14228717713),(931,118211795427475),(934,711649014735487006),(938,1139545411738632373),(939,1035908187906162790),(941,1089951383434608754),(942,1080944184179867760),(943,702641815480746012),(946,282280554205729115229634494482),(947,2271889873848535090615370251567138),(949,1121529913046376658),(950,14610325769466728251436),(953,1116972981198831736),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(957,16108044462),(958,1860050425496748082),(959,3416435),(960,3449203),(965,1292566082363998234),(968,1445688469694595098),(969,11585118278274758623261),(972,15436464235),(973,127008022683795),(975,190771777732640),(976,15704899687),(977,990909030103941237),(978,102816014934049),(981,1418702609883824188),(985,810746350761476242),(1017,120960977616923),(1033,11806208973589243494429),(1050,32039338462675541940060166),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1057,9003105606939157643476),(1059,963869287847886934),(1061,981864992377716826),(1063,1008886590141939808),(1065,1094503916765560977),(1067,1562766664964194318),(1069,11326598117525976858630),(1071,11585118263981107462170),(1073,36574286084332234618626073),(1075,1134987379708313724),(1179,133605361377478),(1180,1974484),(1181,120960977551387),(1182,13557637262),(1183,15906537672),(1184,16108011694),(1185,3383583),(1186,2629919),(1187,1445673074652561430),(1188,9150621011629736509529),(1189,32947139632030936394186758),(1190,1445722007819452472),(1191,9150666047626010296409),(1192,10551947470165694996502),(1193,5801383230797183359292692140400662),(1194,1292568830941724704),(1195,3449209),(1196,3088705),(1197,8264979067335235330075),(1198,1094503917638443206),(1199,9002853376764601409627),(1200,207264452116512),(1201,4464634536726706454560),(1202,1585320401054474271),(1203,8486484160886587252763),(1204,2892063),(1205,100616991678497),(1206,3088695),(1207,4612208486017445355549),(1208,3383611),(1209,132506990280809),(1211,129207382008018),(1212,9150666051479267770566),(1213,1736849),(1214,3547423),(1215,76473745663677920228073646),(1216,86441553801713007995387935),(1217,708131022280062442320593084447),(1218,8855139778499468304443),(1219,118210788794503),(1220,16108011627),(1221,10551947470165694996494),(1222,86441775180659589822799886),(1223,1008885485730537503),(1224,896295497529737232),(1225,1094477525801844870),(1226,11437526296992653131814),(1227,11806479192865622130736),(1228,1135043461982617785),(1229,3579082731498653351962),(1230,14430052502),(1231,10551974489564368805902),(1232,11584825526706189361181),(1233,1139544861915447469),(1234,2629947),(1235,1445688469694595114),(1236,309514328670813196232205615135),(1237,1139547611231568050),(1238,1139543212648317130),(1239,19647258394216945615552526),(1240,8707921672960638042284),(1241,1589839395187032124),(1242,1581086),(1243,5940563246797531381790),(1244,720660062952030265),(1245,3121523),(1246,3514721),(1247,2892097),(1248,176478126571552),(1249,3579082717203525926944),(1250,157786428899360),(1251,3121473),(1252,9335169527061367455956),(1253,11584848044704326213661),(1254,3383643),(1255,2892123),(1256,2842939),(1257,2580767),(1258,707150362641645626),(1259,3121499),(1260,8265136760946588352608),(1261,2028448957264014187371642338213922),(1262,15101305051),(1263,16980386013),(1264,16980385952),(1265,139102919434394),(1266,3383607),(1267,36574286156372784414244886),(1268,36574286084320138514333728),(1269,2629943),(1270,1445686270402805782),(1271,1414228693312036890),(1272,2810167),(1273,1292563883072208918),(1274,3449175),(1275,2810143),(1276,26599578080260235488083990),(1277,3383639),(1278,3088727),(1279,2547999),(1280,9150548936445525671993),(1281,139103053766856),(1282,9150593984536427307062),(1283,2892119),(1284,3416445),(1285,9187347831406638301320),(1286,9150593972441799458873),(1287,990912324880752787),(1288,139104933011640),(1289,29319845722916825407553568),(1290,626470506330021824330029834331),(1291,2580791),(1292,18136064257745605194104854),(1293,1139547611231699122),(1294,1094504467595583658),(1295,3416411),(1296,2842967),(1297,138553565610096),(1298,139104933011688),(1299,9187528005075795230806),(1300,1085494517078237350),(1301,1085494517078286505),(1302,940931153109499728499986358304),(1303,120960977617035),(1304,131957100101662),(1305,8486484121853924925523),(1306,1134992872366907451),(1307,8486340029205837258813),(1308,8929061886975671803965),(1310,19647110820264355939139598),(1311,95667310641286),(1312,8265123215508995563547),(1313,1058470171004756141),(1314,86441553801710807428620317),(1315,16108044391),(1316,8486340030308973068315),(1317,1117010367009792089),(1318,9298167939323382202461),(1319,129206173802669),(1320,138554573168812),(1321,131956429463696),(1322,3039547),(1323,3383667),(1324,3039553),(1325,5050916748228279694518374927663136),(1326,37783211921949166198521888),(1327,986406530055766216),(1328,2332704912893443004169322554933270),(1329,3039543),(1330,118211057139847),(1331,2028404384168011861222355525255174),(1332,1693481561117065272),(1334,9298275992726473170974),(1335,9150639008432972570679),(1336,1035945575596540038),(1337,13651153631026661179442),(1338,9298167940976341516444),(1339,1116976274834137143),(1340,1445688469694529562),(1341,864791195691196473),(1342,16174973132),(1343,3121467),(1344,129207784136843),(1345,129207314727054),(1346,11806461178466844147744),(1347,1139543212648317098),(1348,1666466560019808306),(1349,139104060407925),(1350,139102985822269),(1351,1139544862318485724),(1352,7084261359569871495198),(1353,13651108582383788974135),(1354,1139531116342493384),(1355,1445686270402904086),(1356,284744042757759830836367278102),(1357,139100838338653),(1358,139104060407989),(1359,11585073225236054728730),(1360,1094495670428672202),(1361,1103514963975757970),(1362,133605831188693),(1363,1044962122311188519),(1364,1139545411738575036),(1366,129207314825370),(1367,1139547609688088764),(1368,133605831123122),(1369,14020088508102268911676),(1370,9150449786876590481433),(1371,12886204480),(1372,1094495120404332698),(1373,127008023068814),(1374,118211728736455),(1375,7084252354570109820987),(1376,12885426206),(1377,120410617782426),(1379,121510196510920),(1380,1135044011537268948),(1381,1396217593001820198),(1382,1121530463741853896),(1383,3039579),(1384,16616688732438838669006218255830958086),(1385,1121530463137849543),(1386,157786428866592),(1387,133605092409491),(1388,891800697821118603),(1389,133605361377430),(1390,1012672734756945604285477224482),(1391,940929335145896711482962829362),(1392,1139544861244612796),(1393,16712106153),(1394,133606837903575),(1395,1292586425544015904),(1396,10551929440923711389721),(1397,133056142303399),(1398,27808651491856696322809878),(1399,1418651476888338446),(1400,309504657042854804172140847118),(1401,15503794342),(1402,1099011915513651410),(1403,1292566082363932698),(1404,1139544860908822701),(1405,16926990841650492131688462),(1406,1139547611231781084),(1407,11806479192865420607517),(1408,188572754444320),(1409,3579064714900315308054),(1410,9297978704020017471542),(1411,3579064684661128249358),(1412,10551803340134145040406),(1414,5756068777307792465944),(1415,12765709902292852490266),(1416,1562802403186245664),(1417,29319845736440270149648410),(1418,1139540461520126109),(1419,900821639964467334),(1420,1121529914053157077),(1422,139103993348301),(1424,1441240395807162424),(1426,12654984380961251581974),(1428,1292563883072307222),(1429,16926990841650492131721238),(1431,9298253519815963951194),(1432,26599578134303431016497166),(1433,3579064684661128249366),(1434,26599578080272879938953242),(1435,1445724207111176252),(1436,95664021446673),(1437,95667176087585),(1438,783713206245531681),(1440,76473265854643675704074271),(1441,9335147007963383423150),(1442,990912328974901422),(1443,98967724851368),(1444,95664021446685),(1446,10551929453568162258970),(1447,136905573720217),(1448,111063963197575),(1450,29319845722928921511723030),(1451,864786795564113953),(1452,136904701657257),(1454,127008760971399),(1456,134156727500883),(1458,1711502556964552764),(1459,12765561280205473407007),(1460,1058466873409683661),(1461,9298276039463033012434),(1463,95664021446681),(1465,134156726722611),(1467,11437373169657520209951),(1468,986403780672577675),(1470,11806780993964106711072),(1472,3514715),(1473,1666456664415027250),(1477,76472675527300427052957844),(1480,1292583676697788442),(1481,849303339624973870246088081440),(1482,1292568831210225696),(1483,2271899778577775247328590166507564),(1484,13651113095330674655303),(1486,1558357077675171922),(1488,1837524727892598790),(1489,76473524199155247959220377),(1491,53199119357155448965939336),(1494,1089990971021230278),(1495,1089998118048161993),(1497,1085494518957662409),(1498,1558361475721682970),(1499,14430126103),(1500,1121523315976626377),(1501,127008023060630),(1502,132506990485680),(1503,118210788843673),(1504,127008022667399),(1505,76171477315286115515269330),(1506,1094504467595583690),(1507,1139544311555875029),(1508,1044962121573015718),(1509,1139544311555596466),(1513,1085496717980950733),(1515,1715924790516842528),(1516,37783211944482009621430304),(1518,15100805213),(1519,1819510327235371014),(1521,8080457604843490779166),(1522,127008761258150),(1523,127008022642823),(1524,3579082699059637731350),(1525,1950157048700657686),(1528,8929215044004330766538),(1529,123709823656093),(1530,96718677800186443045756969),(1531,133055538454729),(1532,14429085719),(1534,76473708765689470978261197),(1535,9334903784443359903912),(1537,1135044011537342665),(1542,4612172460519632371744),(1543,4612172460517417549853),(1544,8560329705972183711912),(1547,9298280542513911357651),(1551,1121528814004502732),(1553,1121523315976511686),(1555,9298280544163245916381),(1556,9298280542513911357661),(1557,1139539913106604205),(1558,9335110968169972957372),(1559,136904768495769),(1560,11806479192865622130720),(1562,11806479192865622065184),(1564,1139539913509396685),(1566,1135041812513849533),(1567,1139540462862180509),(1568,1139539913106366621),(1569,9335174032306101125288),(1571,1139514621251879069),(1572,309514329667067985550121500704),(1573,76473560885451966210875483),(1574,76473228844061388218015835),(1575,960671696029296940649682370594),(1576,76473561164703735578165405),(1577,1094498968963268755),(1578,9335174031210750632136),(1580,5050916748228279694518374927654944),(1583,10551785325735635533849),(1585,14832795848),(1586,1711489362825150524),(1587,120410079993883),(1588,16712007737),(1589,1139544862318100653),(1594,127558852821207),(1596,129206845006024),(1599,1067455377946534026),(1600,11584893080700599877643),(1601,1139547611030405333),(1605,111063963148427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c04386b301ed 0x1c6c215408780e6 0x26422640f78e2a 0x140c31a8a53010e) (w 0xffc009850b0fea 0x14142b789fb01ee 0x21dc437801d0a0e 0x25f43a78a5700b6)) (q (w 0x21cc02284750eb2 0x16e43a855510fe 0x21e1b7839b16f9 0x2661f58b010971) (w 0x11423a887500b6 0x1e0a02dc87310fe 0xa3c04343118a8a 0x168c3c2860f0e22))) (q (q (w 0x1a443168c470c2a 0x28542f08a8f0ab6 0x142c3fa850300b6 0x11423a8875003a) (w 0x1a4c009887310fe 0x21cc43a801d0026 0x167c04c858680b7 0x16661f38bfc8133)) (q (w 0x161c108860918a1 0x18b436b8a7b0b1e 0xfac20186690cc6 0x255c25e84b901ee) (w 0x15543a7875313f6 0x22042b7886f10ee 0x17bc5a346358132 0x312c1f486910ca6)))) (q (q (q (w 0x140c2d185a1188e 0x1dea349c50b0fea 0x141c00985030c6a 0x7428587f50a0a) (w 0x21fc022847510ea 0x1e6402d836b10e6 0x19ca02dc05b10f6 0x1ace2d386358692)) (q (w 0x1b0e6268c431895 0xdac186859f0ef5 0x21d400e86b30d86 0x21d404d8012861b) (w 0x21e42b187a1003a 0x292c26b87d5061a 0x21cc02284b300b6 0x2f9a022c01310ea))) (q (q (w 0x113402c8a3f004a 0x25dc210848d09fe 0x16e1fa801d0a06 0x278c51f80590899) (w 0x13341f4802b0836 0x163c2068b450676 0xfd402d836b18ea 0x4c022801d0a06)) (q (w 0x2fc40e48a4a80b7 0x140c43a8421086e 0x21c40098045003a 0xfc4611409b80b6) (w 0x167c22385868393 0x1dea186c1c90672 0x258415f44378136 0x21fc43a85870b42))))) (q (q (q (q (w 0x13e420d830d1102 0x140c04d836b08e2 0x1140098437003a 0x11423884f9088e) (w 0x161a186c01d0a06 0x26422b8881057e 0x255c25c877b07d6 0x15543a7875313f6)) (q (w 0x16c438804510ea 0xc3443f809b06d6 0x2641df8a4a8133 0x4c43a805b0136) (w 0x10841b4405b808a 0x158c00980450a06 0x21e43d0801d00b6 0x25fc026404580b6))) (q (q (w 0x161c11a8b46809b 0x18941f88be505da 0x16e2af82490c56 0x157c57e81c901f1) (w 0x26e58080f68133 0xffc07980f91515 0x11c404c88810136 0x21f4026887100b6)) (q (w 0x21dc2b7855f142a 0x1414283850310de 0x21d4439801d189a 0x92202dc013008a) (w 0x2854547861d08ae 0x16c4a0409b8a06 0x4c02288730136 0x1dea02dc875003a)))) (q (q (q (w 0x26e022805b15ca 0x38406e80750d31 0xed440a89511316 0x22041968a7b0d3e) (w 0xf14148831b0cde 0x21bc43b831910da 0x884435897d1066 0x312c4af836f010e)) (q (w 0x191c38889fb0d1e 0x1ed41f487590e9e 0x21c422f84570aaa 0x1dec23286930136) (w 0x1fd400980450a06 0x21d400e88730a16 0x16c43d879900b6 0x2640268a4a80b7))) (q (q (w 0x4c022805b0ef6 0x13643a801d0a06 0x21e3208ae31895 0x21c5258ae50099) (w 0x74009804510e6 0x2502026c87500b6 0x1343ea8ba31272 0x21c4408a4b09c6)) (q (w 0x1fd402280130a06 0x21d400e88730a16 0x1c3400e404d80b6 0x4a02dc04d008a) (w 0x21e02680451686 0x2d1c1fc82191451 0x2fc1748a3f05a2 0x28bc27e862906c2)))))) (q (q (q (q (q (w 0x1a3c2f785ed0bd6 0x191c49c40998d16 0x7428180870132 0x21e022804d0026) (w 0x13402d814910e1 0xe82026c08710f2 0xd041a38bff04f6 0x19c43ea868f188e)) (q (w 0x135c3208afd15c6 0x16c02688711496 0x140c43a8013008a 0x117c07a4013803a) (w 0x4c2818b390f6a 0x14743fa850910e6 0x11643a801d1106 0x21d400e8509165d))) (q (q (w 0x2cf2026c883008a 0x13202dc0830116 0x13643a80130596 0x2ce43da88530f41) (w 0x142443980450026 0x21e443a801d1106 0x11d425e4045809a 0x5ec034815c809b)) (q (w 0x21b4067839b02ea 0x5f40d081a70faa 0xfd45df40878326 0x2663d186188117) (w 0x45410285771595 0x13c401b80310e92 0x2b642098121147e 0xfac068844d0322)))) (q (q (q (w 0x26204dc4b9097a 0x11d404d87350efe 0x205404588710932 0x21ac04380cf057a) (w 0x2dbc3d288690faa 0x15340c9805b12d6 0x11641f4850310fe 0x21cc28587f508a6)) (q (w 0x21d40098045003a 0xee409d819080b7 0x174a043c0d10dae 0x8142ad858f088e) (w 0x15dc3bf83070c36 0x22e25e873b0e6a 0x22c36b8b57010d 0x11d43bd8c4d04a6))) (q (q (w 0x21ac3a382bd10e2 0x2dbc3d288690faa 0x64c02d800b12d6 0x11641f4887f0a9a) (w 0x21cc28587f508a6 0x21d40098045003a 0x16e43a80131676 0x2502043c4750971)) (q (w 0xe7c2f8405b80b6 0x191c345868f01f2 0x1fd4229845907d2 0x140c02288750a16) (w 0x4c02d8b3b003a 0x4c165887510e6 0x9f42f8405b90ea 0x2d04377817b031e))))) (q (q (q (q (w 0x25ac0c989b50736 0x2dbc3ea83e9019e 0x39c2118a3e8117 0x4fc0c88be309fe) (w 0x22c43683b9034e 0x25ac0c9845308b2 0x16c5b787d50f4a 0x4c00e8503008a)) (q (w 0x3245c5408b90ea 0x41c041886d0286 0x64c00e85030116 0x4c5b787d5008a) (w 0x2d243fa887500b6 0x2cec22f88750026 0x27a2009c01310ea 0x123c262401d8c5e))) (q (q (w 0x11d4598404587de 0x2884260405b81ae 0x27441ac408b89d6 0x26e3088c028133) (w 0x3ce24583ef0989 0x4e009818702b5 0x1a3a07ac64f0ce1 0x10ec03740f78c92)) (q (w 0x41e09584ec81f3 0x7aa08ac55f12f1 0x312209fc02b017a 0x93c2e841498a12) (w 0x92609d88388433 0x226a15fc6291131 0x3bc3eb42cb8662 0x152c44d8a0509c6)))) (q (q (q (w 0xc662af85d2861b 0x1332198c37d0d01 0x4f4124436187ee 0xda659b8c348493) (w 0xafe316862f057d 0xed609681310d49 0xefe196837f0789 0xdfc1e282e30cfd)) (q (w 0x4bc09986a285c7 0x14e429a83e8886f 0x119628586ca8877 0xcae1b8832b0789) (w 0x20e229cc53d155d 0x2c4a2f5c00f001a 0x242f546938a16 0x1b0e1db88688bd7))) (q (q (w 0x153a365c08d0899 0x281c4b246d78a12 0x1c3636188168ddf 0x19f238dc61115d5) (w 0x30427c47998b76 0xe7434747a189fe 0x221c1d588168f47 0x1ed610785888f4b)) (q (w 0x10a23fac3770039 0xe4c2f54833886a 0x2cc0bd4853872e 0x9dc34840b382ee) (w 0x8d410e486b84e6 0x2f142af831690e7 0x20e44c98c52862f 0xb1c322862690eb))))))) (q (q (q (q (q (q (w 0x5d413c806e90ef 0xd0c2f5487982e6 0x4940c0487b867a 0x22061f883e890fb) (w 0x13f24afc1b10fe1 0x309c33649619406 0x25d615e861692d7 0xc1232cc6591591)) (q (w 0x18b418d861514c6 0xa324bcc66d0ce6 0xe840fe8273043a 0x131409f84cc92ff) (w 0x7f415085b09327 0x285653c83c693c7 0x7ba4f6c9ed0791 0x12946314a298176))) (q (q (w 0xb4251dc50109fe 0x28fe315862505da 0x18aa525c48b0c55 0x29ae245862505da) (w 0x122c53582d10c55 0x27b619189ec94d7 0x161c2c782350435 0x2a2e0dc87e094f7)) (q (w 0x2aae1ba81af078d 0x172a562c0c90231 0x163a565c5d318fe 0x102451d4ad987ea) (w 0xfcc1f44aeb889a 0x2c4e1fa8a7a9617 0x186a58dc4210ba5 0x295430c4b1f88e2)))) (q (q (q (w 0x2c9e15e86189647 0x104c596c5d50ba1 0x2cde21e846e965f 0x133259cc2bd0601) (w 0x159c5334b3b87ea 0x102c2664b3d87ba 0x1a1e3438c3c8817 0x11ba596c23f1659)) (q (w 0x12144b04b3f95e6 0x167c2c44b4187d2 0x2d1629a815a9687 0x1ecc2f4838f0d19) (w 0x19c4571856105ce 0x190431386250186 0x173421c85d29693 0x2d4e07184bc9697))) (q (q (w 0x22f440d81a50f75 0x20ac091880896af 0x17942e64b5b915e 0x2bee0718afa96bf) (w 0x15845b1c3af0025 0x19c431386250186 0x34004875a96db 0x34004883c96df)) (q (w 0x343a64b71801e 0x21025bac00f0012 0x2dee004800d001e 0x17ce307843f0be5) (w 0x21022abc5570ccd 0x163a0a5c14b029e 0x157c2c4414f8abe 0x2dfe252849296fb))))) (q (q (q (q (w 0x278a32bcaa90cad 0x17a42e64aa98bde 0x195c32a4b85848e 0x1424285880e8cab) (w 0x229c28587f88caf 0x2e262f0860e970f 0x23f25c5c48307d1 0x195e32b88010a3a)) (q (w 0x1c239bc7370099 0x17c2038c0a30882 0x18b45b044418886 0x195e32b8a4c8887) (w 0x110634684410d1d 0x118e231846907d1 0x293615282a116e9 0x10f429b8a030a85))) (q (q (w 0x2d7a5b0c4ab0a7e 0xec08b4b8d848e 0x1ca63948938971f 0x1d562f08755151d) (w 0x17bc5de82a11029 0x1a345b086909737 0x2e7e2cf860e96c3 0x1ca440f84d50625)) (q (w 0x1a2c41785b10c5a 0x24e4228852907a2 0x183c2c8845b1046 0x170452788288e53) (w 0x27341ac84ef0826 0x154c3ac874f0d5e 0x1ca4410850b0256 0x1ec40d7845b1046)))) (q (q (q (w 0x1fc4139836f03fa 0xe3c40c881b073e 0x17bc5cd8b610732 0x293e03081568e53) (w 0x1a32394c45f0e51 0x20a25cdc64f0716 0x1ccc5d2c8270bf6 0x2ea65cd85e10c9e)) (q (w 0x24e25d5c64f0cd9 0x2efe5718bb18c9a 0x1a3a5d4cba916ea 0x27041e24bcd8a6e) (w 0x14fc3f88375179f 0x208c0dc868f0a06 0xd0440d87d3179a 0x193c18d82ef067e))) (q (q (w 0x17843464bcd8b52 0x2eac5e6867097a3 0x20645df8b750c9e 0x293440a4ba99752) (w 0x2f365048734949b 0x2b2a5eac5091041 0x84410782d10016 0x2f6e21f8bc48423)) (q (w 0x2f6a5f0c5a70b11 0x93c40a4be3883a 0x12243a684250ba6 0x8442c44bed8abe) (w 0x9c439c8b750b46 0x157c5e285d3062e 0x18943258647088e 0x2f8c1f48ab117da)))))) (q (q (q (q (q (w 0x8462af83f907e2 0x1ce65ba82471029 0x2f8e24884270e99 0xfa2431c4dd10c5) (w 0xc5a2d0c5e30b42 0x19242d085b307c6 0x189c558864517db 0x2f1453d8b75058a)) (q (w 0x14031824f0496 0x25742af858f046a 0x85c3a6424b8422 0x189431382530186) (w 0x94a162c64510ee 0x30c163874d042e 0x2fb2163c6250c4e 0x2dd416282c70c96))) (q (q (w 0x163c11a82710b8e 0x92c108895d0abe 0x8541d6825290ef 0x1fc44db8174842b) (w 0x13ac09585030a12 0x76c40d43ad89e2 0x135419281191046 0x1d0c4ab86630cca)) (q (w 0x207c43187d3075a 0x2f8c24780c11042 0x205410b824d0e9a 0x11c409f8215102e) (w 0xbd43248b6b1062 0x18b432582f305e2 0x80416282c7105e 0x25742c8855f0b1e)))) (q (q (q (w 0x2f14209824b0422 0x163c11a873910ee 0x856108895d0abe 0x205410b84250e99) (w 0x8542e982110b1e 0xb24558424b8abe 0x8d45af85a116ea 0x1734108895d0b1e)) (q (w 0x936125855f042a 0xb161f286430229 0xb145b585a507d1 0xb243128b750bd2) (w 0x25742c782350186 0x8545a585cd0422 0x92e126824b0abe 0xb165ba85e90cb5))) (q (q (w 0xb1410086490be9 0x189c55883e90b4a 0x17345a5824d0496 0x25742c78235042a) (w 0x22a108c55f0422 0x13743ec408b88ea 0x10342d942159166 0x135426e87e28497)) (q (w 0x1fb426b8908849b 0x138c3ef424d849a 0x138c3e942c591be 0x188406182d4858f) (w 0xb1447542d585da 0x135c3f342c5849a 0x135c48342f39206 0x111403742f58fd6))))) (q (q (q (q (w 0x5ec3488053075b 0x84441645a182ea 0x134188861a8cc7 0x65462f473988ea) (w 0x1cae371872a902b 0x263c3d881bb1045 0x263e2f3869090ef 0x26de15482ad0bd5)) (q (w 0x47a5afc5270ab1 0x194c3d14be3819a 0x2fbe32983e897db 0x15625fdc3a910d1) (w 0x270a5fec6710956 0x5c24e1c3750366 0x2f8c08b82ef0316 0x3ac41c418b819a))) (q (q (w 0x9dc2ae4be381ce 0x1a1e25586868abb 0x2fea07cc05701f1 0x2240414bff874e) (w 0xcde19b887a8107 0x2f8a43dc87716ad 0x191c18a40ed81da 0x1ece00787b2862b)) (q (w 0x62a0f4c1e91679 0x15ac2ed418b837a 0x16562b48594837b 0x3fe07f80070201) (w 0x3fa080c53d1745 0x1e20e2c1c503ae 0x189a03cc69d0d6a 0x55a2edcab10cb6)))) (q (q (q (w 0x13f234ec005000e 0x108457546b58a06 0xbc2c18872967b 0x18c1388256805f) (w 0x18c53845838b8e 0x2d5e0d687fa90e7 0x2e8e2c48be50b65 0x2f8e048808d0e99)) (q (w 0x30062e68b4b0be9 0x24006800f0ee5 0x23a431788ec980b 0x197c4eb867e980f) (w 0x30262e2860e93af 0x31aa30ac4750c29 0x7c2605c5ef0caa 0x304e004800d001e))) (q (q (w 0x226a60ac00f03d5 0x2441ef4c198c5e 0x306e245862487bf 0x174a60ec48b0ded) (w 0x109c5bc4c21884a 0x308e32a868c96f3 0x1732612c64d0ce1 0x1ad2613cc0104ee)) (q (w 0x26ec3184c3388e2 0x13b4221867e9377 0x30de2fc88268887 0x30ee41682111051) (w 0x1f5261ec2bd0605 0x2be43474c43876e 0x11c4591835a95f3 0x2c8e27f84f90242)))))))) (q (q (q (q (q (q (q (w 0x3c00680090ee9 0x3c00481ec988b 0x19bc342860e988f 0x312e2d586729893) (w 0x19341f485ed16c1 0x16a633985a90ce2 0x3042626c1231001 0xea45a34c118b3e)) (q (w 0x16a41ca8399168f 0x314e3c086c698a3 0x3122626c1351899 0x16a462882af0b56) (w 0x16a629b8558855f 0xd1419f85ef168d 0xcfc5a34c49855e 0x31aa19fc2af068a))) (q (q (w 0xaac157860f0cd6 0xabe624833f0732 0xcfe07180d50fbd 0x340078009109d) (w 0x4ac09a87f0868b 0x2d1e09287f88cd7 0xcfc3eb80d71115 0x6740d087c29893)) (q (w 0x2dbe0078b6e98a3 0x205262bc0e30609 0x25145a64c5b8246 0xc8c0cf83c498bb) (w 0xd5c025824498bf 0x11142fa4c6186aa 0x3a407881ec888b 0x31be2fb890498db)))) (q (q (q (w 0x1b42a04c719206 0x2c9a036c17502e2 0x2c168454188ea 0xe1428989d6964f) (w 0x26604c84ee93af 0x31ce4458c491531 0x239463bc5f711cd 0x31f662085ef18f7)) (q (w 0x1c723b7c76f0bbd 0xdfc56e4c7f8a2a 0x146428a871e86ff 0x31fe28c8c7e95bb) (w 0x82a5aec21716b9 0x2ce400d8c6103e6 0x25c44f28c3d057a 0x321e00d820a990b))) (q (q (w 0x3226193831f0d4d 0x25d2646c06902e1 0x238a4bac8e9180e 0x1b641054c8f8abe) (w 0x324e00d8c918d3e 0x154a64ac2471439 0x10843d04c978a12 0x326e3528adc9933)) (q (w 0x1c0264ec2010bb5 0x4d41ac8c9f8d5a 0x32860d383770a12 0x238a651c1310d31) (w 0x19ba652c55f0bf2 0x17e44734ca78b3e 0x4d457588dc9953 0xf14383897106b2))))) (q (q (q (q (w 0x32ae45c81a71402 0x26a4656c6711401 0x2f743184caf9172 0x19c45eec8e911d6) (w 0x1e7465788df039e 0x25c43838c5f0fbe 0xddc47482bd06aa 0x19ba658c88b1172)) (q (w 0x28042fb85fb144e 0x2baa659c8b91352 0x23741ac81210512 0xf143838ca112e2) (w 0x32d60d3823f06ee 0x172465a831b1959 0x32b645c88e50c4e 0x37c18280190305))) (q (q (w 0x27944b88359076a 0x13843838add1286 0x28044f483c514ba 0x211447088cd11d6) (w 0x22e40d383771116 0x2f861078be0996b 0x32944734cb78abe 0xfa421f89390b96)) (q (w 0x23742108289127a 0x190c472823f1942 0x22e4656862d196a 0x1b3c3b64ca1847e) (w 0x99c30185190edb 0xf1c316867d0cfe 0xc74383879d195e 0x26a44b8831b0642)))) (q (q (q (w 0x328447482bd06aa 0x222c42288e1034e 0x328611f88b906ee 0x32a6471845b1951) (w 0x32b647286270abe 0x2e8a65cc45b11cd 0x32a42af828708c2 0x7fc322864b11ca)) (q (w 0x157c65b85da9977 0x19d465d88471952 0x328446f8cad048e 0x2f72656c8e5103e) (w 0x2c8645c8a011642 0x2c845eec3410ce1 0x1e745718b209977 0xaf41aa89710e0e))) (q (q (w 0x222c45c837711d2 0x32f465d8846997b 0x1c1c62f87df0f3a 0x23a415e835512e2) (w 0x32ee44588b906ee 0x15643018193078d 0x2c842c48a27197b 0x19fc2ad8503050e)) (q (w 0x32ec31686170cfa 0x1c1c3ce8ca90ade 0xd5437f89710f02 0x237c65688e9057a) (w 0x22e41bb888b1942 0x2394123823f103e 0x32ac35588dc9643 0x17dc090813511ce)))))) (q (q (q (q (q (w 0x1c1c144897106b2 0x8fc1bb8a01078a 0x17ca355c8b9034e 0x239c5138b9f04e2) (w 0x1ccc4734ca18ade 0x32e2355c6ab0bee 0x1aac655c8df0bee 0x18a42da8363103e)) (q (w 0x1aae4518b210c4e 0x211a656c5fb11c5 0x239c65082a50542 0x32d43228cad0bee) (w 0x18b42da823f0cea 0x207c59086ab1956 0x16dc33e46ab9146 0x19d44758975180e))) (q (q (w 0x32ae44588b906ee 0x289c65082810b11 0x16d433a85fb11c6 0x1e043ce8cab0bee) (w 0xaf41aa86ff12e2 0x16d435588e906d6 0xddc445823f1642 0x2c3a140c8a31172)) (q (w 0x104c21088dd026a 0x237424289388d57 0x18b428486291643 0x17442ea867d0d02) (w 0x1c244e68a090d56 0xddc0d383c50e0e 0x32ae22d88de9943 0x32ee40f8ca19942)))) (q (q (q (w 0x239c6528c9d1801 0x22e433a8a011976 0x17e465088e6993b 0x10742e84ca191c6) (w 0x307a65dc5e3194b 0x32ec33886730c86 0x17e44738ca10636 0x3286472881f11c6)) (q (w 0x2d2c55881c907d1 0x22e464e8ca10abe 0x32a446f4c9d91ca 0xd5c3808b810d56) (w 0x174c21088dd026a 0x23a415e83770ac6 0x80c1da87629943 0x30f41ab89750036))) (q (q (w 0x27944b88a57132a 0xddc33a8845119a 0x2e5a4bac8e9057a 0x128420284310c06) (w 0x1994318867d04ce 0x1e343ce89970cce 0x280460389750e0e 0x19d447088cd11d6)) (q (w 0x222c47488b906ee 0x1cc423d861a92eb 0x36c2c483b50ab6 0x30f41ab82050036) (w 0x27944b88a570602 0xf1428a85090e0e 0xaf41bb81a714b6 0x21144668cab0b3e))))) (q (q (q (q (w 0x1b84642451591d2 0x36c02586a30dba 0x30f4603c3570036 0x1c1c4f289710602) (w 0xddc0d389a9078a 0x301c1aa4c85857a 0x27944b88301187a 0x31942ac4c07857a)) (q (w 0xf144cb81930c06 0x237c60387070f3a 0x233428a88e7190a 0x15bc4748377108a) (w 0x174228ac8e51942 0x19ca2f1c5e3083e 0x2c7c2804c078b3e 0x4d42e988dd0ab6))) (q (q (w 0x295c1ab86ab0242 0x19f2355c971139a 0xf1c3018b1f8a42 0x239c35587070f3a) (w 0x1aae1bb81a7180e 0x4d42388aad11b9 0x295c1ab86190242 0x140c65e4c6592e2)) (q (w 0x1c1c3ce867f0cfa 0x19c4513862d18ca 0xc6c35588df0ce6 0x32842b789750a2a) (w 0xaf447288b906ee 0x207c28ac88b11d2 0x19dc2a946ab993a 0x14245904677834e)))) (q (q (q (w 0x18b431486770d02 0x19de2fb88e706ee 0xddc33e85bb1969 0x28244de86771172) (w 0x69c1e287090e1e 0x239c65588b906ee 0x11743df49758bee 0x2c860d381a311be)) (q (w 0x24e4090848509f9 0x19f2632c5bb06b2 0x142446e8c650cee 0x2c841bb8a5b0a06) (w 0x17dc47385fb11c6 0x28244de8cab12e2 0x1c1c384870f12ea 0x239c5908377078a))) (q (q (w 0x24e233bc8b90bee 0xc6c5008ca70c86 0x17ec47388e30cee 0x14d423146778bee) (w 0x19dc40f45358ab2 0x18cc23d46778d56 0xed430b861b0e62 0x36c06f85bf026a)) (q (w 0x295c61e835506ae 0xf1438389e512e2 0x19ca319c2bd06ee 0x18cc18d8a01144e) (w 0x211446685f71642 0x15bc44588e91172 0x1aac33b8633995a 0xa0640f88a30502))))))) (q (q (q (q (q (q (w 0x19de3158ab10925 0x110a140c3b70501 0x154a221ca09143e 0x327c1ab46ab8a3a) (w 0x31962848975826a 0x32161ac89d30309 0x1742140c3a90501 0x17544728c9d8842)) (q (w 0x32861bb868115be 0x5d40bc809d01f1 0xb4410082e905d6 0x3284281859709fe) (w 0x4843848a090506 0x48c3ff813511ba 0xf1c383897106ae 0x22e41bb828f1642))) (q (q (w 0x2764518281056e 0x145407cc633103d 0x25c41aa809d047e 0xa3c59083c70e0e) (w 0x22e41bb8281056e 0x25da04ec81f1146 0x174c3118aad02ce 0x138464d41678842)) (q (w 0x2b7c33480db01be 0x25c450489570606 0x1c1c384870b13ca 0x289c4758a01078a) (w 0x23342ff85f30b22 0x19d4445884511c2 0x23942fd88b906ee 0x23941218c770c67)))) (q (q (q (w 0xb9c657823f02ce 0x319446e820105da 0x59e15b88b906ee 0x23942fb845711cd) (w 0x50c2cb8aad0a5e 0x23740b382d10186 0xadc45c837718ca 0x59e0e788df1146)) (q (w 0x19cc14c856f144d 0x237c0ec87bf1952 0xf1c18d8a010d56 0x25c44de8707078a) (w 0x1ffc09183570e02 0x22e41bb82b702ce 0x2a5c62f41679146 0x222c3ef8c490646))) (q (q (w 0x31de59088b895bf 0x25dc64dc4570a5d 0x8fc2e986231943 0xadc17682e7195e) (w 0x50c5564ca78842 0x329c16880c31953 0x32ca653c2811146 0xbb417386330486)) (q (w 0x18ce47282b70402 0x18cc1688c9b0b2d 0xddc63288dd194e 0xa0415b8c771172) (w 0x2f6c18b46339146 0x17e447288e30842 0x19d431988e70bee 0x22e41bb8c6511ba))))) (q (q (q (q (w 0x228c14082b718ee 0x1aaa319c81f013a 0x48c1ab8701137a 0xddc31987ff0d57) (w 0xadc40f8c771172 0x299a319c8a30502 0x36c190831d0522 0x1c1c0bf83c5078e)) (q (w 0x25c403b80750d92 0xddc1ab8af10e02 0x4d45af88dc97b7 0x233429a87bf17b6) (w 0x118a5afc84511c2 0xf1418d8a0117fa 0x2f6c4b887bf0e0e 0x2d7c3ff812306ae))) (q (q (w 0x31dc0b3863311be 0x222c42288e1119a 0xddc40f8adf013a 0x228c14082b71172) (w 0x237c0ec8118813b 0x6645ed87bf195e 0x8fc65887ff0246 0x2d417682e70a2a)) (q (w 0xb5c16980f90176 0x23844668adf013a 0xa0415b888b108a 0x207c45188b906ee) (w 0x3e606f8698813b 0x8140b3c23f0519 0x60c17f835500e6 0x1c1c4a189e512e2)))) (q (q (q (w 0x2761db809c8503 0x2fa217fc37d0d55 0x145609a84638a12 0x238a04ec3a90139) (w 0x17dc2fc88e516fa 0xa9411b823111ce 0xe741cf88468463 0x1aae2d588e68c67)) (q (w 0x14fa56fc5a31711 0x2d7e2f78691177a 0x239447185e91929 0x2d7c47385f70bf2) (w 0xc6c5088a0097b7 0x29a63168a6897fb 0x1a2c30788eb1402 0x2ed43144c6595fa))) (q (q (w 0xf2409a8707139a 0x140c298831b11ba 0x1924066868f05ee 0x18cc14782a1108e) (w 0x9d40b84bb58462 0x83c2af8be498ef 0x2ef45014c9591c6 0x23b41188632994f)) (q (w 0x190438188ea9957 0x14c4655868f0c5a 0x250c4ab895111ba 0x237c1e487070e16) (w 0x1c0e147832311da 0x238c2af8a1b1745 0x239c2fb85f911ca 0x228c1428231176a)))))) (q (q (q (q (q (w 0x207c45c809d11da 0xfa422b85f09747 0x1a2c31384390b86 0x164c3da88e28be3) (w 0x319433288e70b22 0x1904342861d11d6 0x13f424285f10c5a 0x48409a88dd09fe)) (q (w 0x2e242fd88e48be3 0x8d447185f911ce 0x1cc0b34b89841e 0x25c44a1818106b2) (w 0x17c429888dc82cf 0x1c2c4ab8167026a 0xe7c45c83c50e0e 0x17c65fe86331712))) (q (q (w 0x238c2fd842111c9 0x13fc27e861d0b12 0x59c090813511ba 0x211c3328b890b22) (w 0x18b4320864911d6 0x140c2a9461d8d1e 0x255c4de861d176b 0xf14383870b0e1e)) (q (w 0x22e42f88bfd17b6 0x17ec57988e28be3 0x17b42f083e911ca 0x239464a8c2c8c3b) (w 0x187447385f70bf2 0x191c32488471712 0x2392616c68f0d22 0x239c2fb85f9192a)))) (q (q (q (w 0x19243418847177a 0x18a4238899a8d07 0x14fc46e81350d06 0x2f6c61685030a62) (w 0x15622f8c5f106de 0x237c341c53b039e 0x13fc46e45f18be2 0x17c24cdc121026a)) (q (w 0x23b440f88a31746 0x3dc42345f1813a 0x12140ad40f78c66 0x8c407b4ba389fa) (w 0x1c0c29d80f790d6 0x8c6445881f11da 0xa34031842104ad 0x25444cd807311ba))) (q (q (w 0x1c1c4a18167133e 0xe7c3198c5f1712 0x27447688a306de 0x18e44587df1892) (w 0x2372381cbdb1859 0x59c4a881211746 0x2e2446f87071286 0xdbc319806318be)) (q (w 0x23b444588a30e06 0x18e62487df013a 0x18a435c64115c5 0x1f7c40f8c490462) (w 0xb12031c8a3013a 0x13b42a884711356 0x1b144a18a1f0e9e 0x237446f813512a2))))) (q (q (q (q (w 0x18c28185310a76 0x22e445185f11892 0x18e04e88ed103e 0x2392162c50b020d) (w 0x17c62fb85f9191e 0x1c1c46e89cd0589 0x2ff449c83c5090a 0x189c23885f111ce)) (q (w 0xb1645c83750c52 0x1c54063851b02c1 0xae402386990d72 0xd5c1ac80db01be) (w 0x25c435f8b090302 0x137c38387091286 0x28044f483c509c2 0xb14316864111d6))) (q (q (w 0x222c42288e1119a 0x41409188b906ea 0x189c2f88cb8818f 0xb14323815a858b) (w 0x23b43ff80c711be 0x207c03188a3013a 0x48c4a18814818f 0xb143838c5e858b)) (q (w 0x207c3ff87df06ea 0x228c03180c71172 0x16fc30b40639116 0xb1624f863e818f) (w 0x137e1b7868f11d9 0x30f42ba82271925 0x23ac5008665132a 0x23a415e884511c2)))) (q (q (q (w 0x22e41b883731116 0x17dc62088e48c7f 0x162411b8a27108e 0x156c102857b11c6) (w 0xd6c02381808d73 0x36c06f81e90262 0x1ae459c83070642 0x18b430b863f0c9e)) (q (w 0x25c452b895709be 0x1c1c385894313ca 0x222c47482bd11da 0x137e45c837106e6) (w 0x31ea35cc2370ce5 0x211a40ac2a11882 0x1a3c32788150d72 0x137c1e4831b1402))) (q (q (w 0x22e41b7828f11da 0x239235cc81f09bf 0x237421084fd0e7e 0xd5409081351336) (w 0x25c452b83570e7f 0x1ae414783c70e0e 0x23a415e881f1172 0x16ac30746b99116)) (q (w 0x211a40ac6330d0a 0x23944718c410d66 0x59a513c5f70bf2 0xaf44b88a570e7e) (w 0x289c355416791d2 0xf1418d8a010cde 0x18cc5c481670e0e 0x22e444587a30d1e))))))))) (q (q (q (q (q (q (q (q (w 0x11c427e88dc82cf 0xd5c30c8121026a 0x1872319c97114ae 0x1a445af88471712) (w 0x193451388e7102a 0x1c1c1e28a010c9e 0x23b40b3862d0c66 0x23a415e88b9013a)) (q (w 0x1df20b3c8a31116 0x19943b1878d0406 0x28041e486050bfa 0x22e442288e111d6) (w 0x80a319c5f90bee 0x1c4c47385f70bf2 0x8845c4869f0c3a 0x18fc327864d108e))) (q (q (w 0x279452b89570c2e 0x211447087070e16 0xdcc44588e9057a 0x18fe31688b906e2) (w 0x30f400d82231921 0xdc41b982bd132a 0x161c223899a8d57 0x19942df859106b6)) (q (w 0x1bf43bf878d0c2e 0x238c35586f113ca 0x1784472836b0bf6 0x280431983c911ce) (w 0xaf442288e111d6 0x22e41b8888b11d2 0xdbc347862d0d22 0x17e435988e28c67)))) (q (q (q (w 0x211c5c4861d11ce 0x18fc319864f0c9a 0xdbc347869118fa 0x27447688a302ce) (w 0x18ce1a48c4a8c3b 0x27445186b90c39 0xa6a30ec063103e 0x1b9c03a88e50bee)) (q (w 0x9bc36781e90b9a 0x238434883a104b2 0x211a0f4c55b108a 0x80a14dc6330bde) (w 0x17e42fe86338ec6 0x7a414d88e70bee 0x19c4316864f0c2e 0xc8418e80db01be))) (q (q (w 0x2c240c0831b1402 0x211447083c5078e 0x1bfc3c0809d11da 0x1c0436489710e0e) (w 0x222c47482bd06ae 0x22e43ff83750246 0x207c30e81e99146 0x3dc35c461d80c6)) (q (w 0x25c41ab81230ffe 0x23b414783c70e0e 0xb4207bc81f1172 0x23743818597073a) (w 0x1c1c4b88357026a 0x23b44518a01078a 0x18fe15b88b9013a 0x30c47385f10c49))))) (q (q (q (q (w 0x1a3c1ce82d10536 0x59c31f864115fa 0xf120b3c09d11da 0xd5c4b8870717fa) (w 0x59c3ff81e90246 0x27447688a301ee 0x187415b881f1172 0xba4176868e81ef)) (q (w 0x1a540e583ac82cf 0x804176817502f2 0xb4c00580bf016a 0x9f41d641e985ae) (w 0x2d40ba81790396 0xb5451f800b017e 0x7a434786910c3e 0x3dc1b783750ffe))) (q (q (w 0x27447688a30c3a 0x18c47440f79172 0x222c45182b7057a 0xa3c54b83c080c7) (w 0x1f7c191881f1892 0xa0462f41e99116 0x1f7c4458c490646 0x316a0f4c81f03d2)) (q (w 0x137a140c1230f16 0x1f7c40f8c490462 0x22e40f483750ffe 0xdbc38188ec8463) (w 0x22e40f483750ffe 0x27403180f70462 0x1fcc63942319146 0x1a3c316861908e2)))) (q (q (q (w 0x1b243bf895111ba 0x23a461e86f50de2 0xc8c0f4836f0462 0x228c07b87df1892) (w 0x22e404e88ed1116 0x237a07bc063103e 0x14c429d88dd12ea 0x1e420f4c503103e)) (q (w 0x10434c42318246 0x2c240c080db01be 0x58c132869f0246 0xd5c38086c10d92) (w 0xf1c1e28321063a 0x222c42288e1119a 0x8c409185031172 0x10640f81e90ffe))) (q (q (w 0x1241ad89d116cd 0x36c06f8699008e 0x7a609a817f0302 0x13b42a8847309cd) (w 0x1b144a18a1f0e9e 0x1cf450888e903d2 0xc94190869f03ea 0x2384466831b1402)) (q (w 0xffc082888b108a 0x239a118c8b9026a 0xa5414b87bf08d6 0x238446681e90d3e) (w 0x8c41e489c5108a 0x14ec46e88df1382 0xdc43ff85310a7e 0x222c020837306ea)))))) (q (q (q (q (q (w 0x106281881f1172 0x237c0f4c13517d1 0x140c298853b11ba 0x1ffc1ba82808463) (w 0x1043ef8c490462 0x222c451806301ee 0x207c45c809d11da 0x10645c881f1642)) (q (w 0x1a3a031c62d151d 0xedc020409d8c82 0x1c1c4b88a9e8083 0x8c649e8b3681ef) (w 0x9963ac86af153d 0x328a020c3a90081 0x36c07c4281825a 0xa6e389820281f3))) (q (q (w 0x186a020c04110e1 0x1e241018617058a 0xb1634f86a70e26 0xb4216ac55f1691) (w 0x191c34742d78186 0xf06624881e875b 0x110a239c5250ab1 0x102221c509026a)) (q (w 0x2baa26fc8710766 0x139e2e9805d00be 0x110e09a89ef0885 0x9de13682770ba1) (w 0xd641aa80af0ec9 0xbc4177868c8be3 0x19a4251863c8c33 0x11ac58a44a38cca)))) (q (q (q (w 0x7660ec85588c3b 0x2c8440f83b710e1 0x18f620781168c3f 0x18fe4c48a471231) (w 0xb0a34ac3250fed 0x142447d42c390b6 0x19e433346ab926a 0x17aa33cc78d078a)) (q (w 0x6021c4c389071a 0xf6c260438d928a 0x2bc16146b987ae 0xa541e440af83ce) (w 0x30da360c3210587 0x846518882b0422 0x1b3e0718b291699 0x2d4a373c5090cfd))) (q (q (w 0x188c5b6470393f6 0x9cc5cf46238c42 0x17dc47b473d84f6 0x1d96208803c8e7f) (w 0x16323bec4750cbd 0xb2c3eb478b8b4e 0x2ad43ed42cb94ee 0x3643e9478d94ee)) (q (w 0x311a3dfc4b31892 0x193c5ee47df801a 0x1ffe2f38ca48fe7 0x2056522850b15cd) (w 0xd12422c42d1069 0xfb21c5c38f0716 0xc943db48478e46 0x109c2e8485b8f9a))))) (q (q (q (q (w 0x222e5ea883090e3 0x237e4048385125d 0x23ae404812511ed 0x237646e80e31119) (w 0x9fa0bbc06b02ed 0x4d4442497586de 0x5de1cf81769337 0x1eba4f7c5e11735)) (q (w 0x19c2500c1b30376 0x19a2513c3410c8a 0x45a53bc32509aa 0x1a544064a97895a) (w 0x17ac1928c048d2b 0xd242d3866e956b 0x24007875c8cdf 0x11d430d4ae7801a))) (q (q (w 0x235c4ed4b15857a 0x9fa4edc8591222 0x4f43ba427f80d6 0x183c13d85f29643) (w 0x24a428488f49653 0xe8c13c8172966f 0x189c061856084f3 0x4e43514b498c4a)) (q (w 0xd246094137826e 0xe1e1c387fa8273 0x1fea199c6f90665 0x142c3fd46f98336) (w 0x2e8e0a288409713 0x19da5eac3991815 0x1eba5edc7b3001e 0x11025eec19b034a)))) (q (q (q (w 0x19da1cac201072a 0x257c3d846778f66 0x66c584495f97ba 0x2ff60cb880297bb) (w 0x2052559c79d1565 0x6843ed48158336 0x6e43e94c2d834e 0x304c33b4c37834e)) (q (w 0x244254677801e 0x1f42623c00f001a 0x1fc2625c1a10336 0x6b662587d3035a) (w 0x6de0d281b70fa5 0x6dc3d881a10f59 0x74415483d4836f 0x316e2108aca9897))) (q (q (w 0x3196090807315d5 0x2f523d9c7b31435 0x17844d84bd58402 0x1344fb89509363) (w 0x312e1cb8c4a98e7 0x31ee45a813511f9 0x322a63ec44709f5 0x92c63a4c8b884a)) (q (w 0x1bec2538bac991f 0x2460a4c9187ea 0xe644d1400d801a 0x2e1e5c388a49347) (w 0x200260ac5a30be5 0x174a649cb0912a2 0x135c4734c9583da 0xbcc4724ca38fd2))))))) (q (q (q (q (q (q (w 0x1f6426b88a285e7 0x111613e844491cb 0x1efa049c09317c5 0xabc5ea47bf85f2) (w 0xf4e29983d297ab 0x2e5a5f1c2011815 0x15ac3b64b978ad6 0x302e0e585348edb)) (q (w 0x2b4217fc19b05fd 0x191c1e94ad183ce 0x2d7e1cf8b5e87a7 0x1a4a138c2710fbd) (w 0x9841aa46938256 0x32ae0ce87ae994b 0x2022586cb0d0fa5 0x32aa656c82b032a))) (q (q (w 0x2332655cb0d032a 0x13544534caf8d72 0x17ec48e48a39146 0x17ec4904cb1924a) (w 0x2ff44114cb39252 0x23b24afc95f0f86 0x22aa476c90b09aa 0x201a5fec8ad0bf6)) (q (w 0x23d265ac8050bf6 0x1fa265cc8f30bf6 0x6544014cad995a 0xd5c5b98106997b) (w 0x323a65fc971139a 0x31d663a8ad9046a 0x2682647c48b09f1 0x2eec1f449a186fa)))) (q (q (q (w 0x1fc40d487b09983 0x22aa0d4ccab161a 0x2402586c8af0bf2 0x25da655c9050bf2) (w 0x2412661c4710a06 0x331649688e709aa 0x23ea663c8a31165 0x31344104cc98a16)) (q (w 0x6942aa4ccb8cd6 0x333e2fc891e999b 0x7b46004cd1925a 0x30b461b881a99a7) (w 0x335e1d9801299ab 0x33663ae85f90ead 0x6f642a88d50379 0x2f5e2848bd70dcd))) (q (q (w 0x336e21081c70f41 0x2e8a646c1cb1919 0x206c0cd87fb0282 0x140c5aa414b8296) (w 0x2d5628084ff08e2 0x5dc0ba839d001d 0x32401c803b0a7e 0x1be637c881a82ef)) (q (w 0x18a25d1cc210c7d 0x72c0b84c218902 0x1c444ab818c99bb 0x6362aa87590ea6) (w 0x1fc25c4cb891175 0x6ce37c81b3034e 0x209a37cc53109f9 0x1d3266fc8c1034e))))) (q (q (q (q (w 0x52c0a08ce1834e 0x3384420414b8366 0x338e175817899c3 0x2304672c5fb1185) (w 0x1d5c2fd877499cf 0xb0e19782c28eaf 0x26c4543826f17c5 0x7bc54385da9363)) (q (w 0x176e0f881ed03f6 0x2f62674c5e513c5 0x1a246534bd98c5e 0x329e0e581188d13) (w 0x33ae465851d0ff5 0xe82676c3b70025 0x3043154cef85de 0x69c5bd4cf1817e))) (q (q (w 0x6cc0a2814a99e7 0x1fec0d887ba8297 0xe8434741b19402 0xfe42b14a0195f2) (w 0x142108a831596 0x5960b28ae09597 0x1322570c6471841 0x33d60ad8c218902)) (q (w 0xb36166848f0c55 0x2b6267bc4a9022d 0xfd419d899303e2 0x33e623f815a8677) (w 0x2a7a67dc3a90025 0xac2c74a5594aa 0xf025f3cbe707f6 0xf4c0ad43c18f7e)))) (q (q (q (w 0x71a1e9c45b089e 0x71e5528b6b0046 0x334a0dec5d70379 0x18bc52e47bf83f2) (w 0x7c43df4b6b870a 0x24de58589368f7f 0x1562585c43b0ab1 0x10fc2e54cd38a46)) (q (w 0x28d43c883c299fb 0x1e363c688868787 0xa601480250999 0x1e460d181990f5d) (w 0x1d043d7c13509d9 0x31444114cff92a2 0x230a0dbc1b70fc6 0x22ea628c903034e))) (q (q (w 0x20a2680c821034e 0x65440d4c5198a2 0x1f42681c7fb0fb6 0x2a2c45d47d1833e) (w 0x317c06a89469517 0x341668088ee928f 0xc12683c5ab188d 0x1dd2684c327040e)) (q (w 0x2ec1854d0b80f6 0x343614c87c48617 0x1b14221c6fd0885 0x19b42bf86249a1f) (w 0x69c3cf8b669a23 0x1f460cc87d08f3f 0x2c460d38b1116cd 0x22f440181991045)))))) (q (q (q (q (q (w 0x2ec3154d138366 0x5fa68ac4c9147e 0x3a408b49f393e6 0x1e242514d178192) (w 0xd61f180349a33 0x2c2268dc32d0d3d 0xd5a68ec375172a 0x26144624d1f8cd6)) (q (w 0x348616583c8930b 0x19ac68f8b7309d9 0x1d3c4e687590d5e 0x22b42fb88ae96e7) (w 0x1f4c0d587f09a47 0x30523e8cd030fa2 0xebc4414c1583fa 0x83c3c54883916a))) (q (q (w 0xfec10b858e8f17 0x1fc40d787b09a07 0x24240d3882e9a4b 0x223c0d388169a4f) (w 0x34ae2f08b609a53 0x34923d9cc130f65 0x29fc31847918f22 0x8141464d2586ae)) (q (w 0x60c182828f00e6 0x1c444be85770792 0x34be158868a9a5b 0x231c698c3a910fd) (w 0x31241e088169a67 0x210c3228bda8783 0x210e15080128c8b 0x2625edc2830025)))) (q (q (q (w 0x27dc26040998256 0x34d64e8810693ef 0x2d1e0bf8951168d 0x2b6269bc3a70081) (w 0xfd4210836b1326 0x34ee14680129a73 0x34e269ec3b71059 0xa419d4d398846)) (q (w 0x34fe03481728053 0x21fa5fccbf909e1 0xd2a6a0c82d076e 0x1c1c61a4d4385e2) (w 0x48c1c68aaa9a8b 0x2b160e58ac4871b 0x351e1f4865116dd 0x60213ec27d02f1))) (q (q (w 0x12342674d498246 0x353632687329a97 0x5fa6a7c5e5173d 0x5fa6a8c2810d92) (w 0x2a606981090152 0x34e69981a71a81 0x156204fc09f02f5 0x6646a04d538a76)) (q (w 0x34c4838c0b1016 0x5ea069cd31118e 0x11162fa844504f6 0x34c3e581a31a81) (w 0x34f2069cd31118e 0x231c06987eb033e 0x5ca069c87f1a62 0x1542698c069027a))))) (q (q (q (q (w 0x2443ad4d3d89c6 0xdfe111837e9a83 0x11326aac19d0fb5 0x287c27548339066) (w 0x356609186ce9aaf 0xaf43674d5b857a 0x4d409283869abb 0x357e23a84f0870f)) (q (w 0x193c33882ef0d1d 0xc4618884c09ac3 0x13c252aca550a81 0x9bc3ef47418e82) (w 0x9be33882ef15c6 0x95c002808d10e5 0xd043ef425584aa 0x4d436748738692))) (q (q (w 0x274c5a64d63857a 0x9a413083589acb 0x1e36165878c84d3 0x15626b3c50309d5) (w 0x35ae29d8d6983a6 0x7646b6c4690a6d 0x35c666b88869adf 0x13122d4c4670b51)) (q (w 0xac26b9ca8f094e 0x17bc61f4d758c9a 0x4d43a0898a987f 0x35366a689389aef) (w 0x1a3a6bcc47509d9 0x2e346724d7b9406 0x1d3c65f80130ac6 0xe3c1c38553113e)))) (q (q (q (w 0x230445d87fb117a 0x21ec33a881b16f6 0x17ec41a438786de 0x5c03a8067014e) (w 0x21f40b1816116ce 0x1f0c52088a7168e 0x23bc48088031046 0x26f42a9884d0716)) (q (w 0x1c3c4a189cd0d7e 0xe1c1e287070e12 0xf44326836f10f6 0x116c22884571272) (w 0x19b2053cd4d08be 0xd120b0c6090d0a 0x29c1cf8b7b179e 0x117c43d816106de))) (q (q (w 0x309449c40a788b6 0x200a053c0a70636 0x58645e88a71026 0x115c5b08d751271) (w 0x24e429f8aae870f 0x29c1c3438b88ae 0x2d1c45240a7977e 0x193c1778670870f)) (q (w 0xe1e64983868d0b 0x193c1c382b11735 0xac62a9875912fa 0xe1e06884c90781) (w 0xdd448189ef114d 0x1f8c52089470bf6 0x22f44808803111e 0xd0419a83870562)))))))) (q (q (q (q (q (q (q (w 0x35ec3478671094a 0x2ea449c86850716 0x115c05382010c9e 0x353422f845b10f6) (w 0x140c5d88d2e814f 0x17ec48140a7814e 0xcd667680a68563 0xe1e06a819f13d9)) (q (w 0x9121c5c19f128d 0x10b420cc4190e56 0x1ebc278825d009e 0x1abc5c0835b06ae) (w 0x4d430d87850f06 0x1a160cf8ae884bb 0x187c45c83a51a6d 0x1cae2338b0a8c3f))) (q (q (w 0x45a43ec5090aa1 0x2d8c0204947804a 0x19b46a186728083 0x27be16e86a093db) (w 0x1102520c50b09dd 0x1182220c2010c9e 0x8b43b345338a66 0x1cae0e7872a8ecf)) (q (w 0xd9e310836709f9 0x129427a80c10925 0x1a042dc84ee89eb 0x30f433085408b73) (w 0x1d242bb80e316a6 0x11d43a1878113ea 0xcc459683588c43 0x134c38f433186fa)))) (q (q (q (w 0x4ac520474389a2 0x2abe3aa889c9483 0x299a4b7c62f12dd 0x8ac00a826305ca) (w 0x42c1e480a90212 0xa5468d40158306 0x2a61e383c50522 0x42627c8a4f09f9)) (q (w 0xf12085c1991025 0xc9444f4015802a 0x34c35b422b9166 0x22ba131c899105a) (w 0x22f2172c8f7026a 0x1e641aa4a4f985a 0x16c23ccc6fd1412 0x26822d8c1fd0bde))) (q (q (w 0x27ac61849a193a6 0x11c42784a67987a 0x4d436286fb143e 0x34e406888f912a2) (w 0x34c55d8b3b0826 0x20b41d788b10112 0x4d45fc4b0b876e 0x17e448e4b2d92a2)) (q (w 0x117c4954b0b9616 0x11f2585cb0b1737 0x127625f84c1093a 0x28e25d4c64d0961) (w 0xf143f589070e56 0xd3c19284dd09aa 0x23a2463c8c701a6 0x7a406880e3099a))))) (q (q (q (q (w 0x24741f883b31132 0x241c47c85f910fe 0x24cc29d853f0a62 0x20b40698a3906ee) (w 0x7a628188b119da 0x3445d8cb3b11d1 0x20b406989511302 0x1b2c0144bbf99da)) (q (w 0x98a5fcc3f51576 0x2fe44748b4d18ca 0x22645df88f90842 0x249448e89430766) (w 0x17dc2fc870710fe 0x20b406981e9078e 0x5fa0f4c8b119da 0x48423883eb13ee))) (q (q (w 0x98e27f84f9089a 0x2fe621085f71249 0xecc44c80e304c6 0x4c676882d01a6) (w 0x2fe43d04c2d83d2 0x21fc04680910eb6 0x35025fcc1e9185a 0xfd43d08abb0d96)) (q (w 0x21fc492891d0842 0x2fe447485f70bf2 0x1acc5b74bf983d2 0x1fac4988c410fe6) (w 0x24cc19183251472 0x1c1c61a83c9078e 0xecc44c8bbf1286 0x17e443f8925123a)))) (q (q (q (w 0x23e445880d30bee 0x7d20f4c1e917f2 0x2cf447c491d86e2 0x33b44168121026a) (w 0x98c5da89069473 0x224069842108ba 0x226458588e901c6 0x98e676882d0766)) (q (w 0x202c5b7c0cf1751 0xbd4498893308e2 0x145426085030a16 0xfac2a9896514ee) (w 0x1174226890712f6 0x23a4071808901a6 0x20b41d988991616 0x2dbc4bd4ba999da))) (q (q (w 0xbd449889331016 0x259453b85151482 0x255c07180d30a96 0x140c4a1874f0d8e) (w 0x287c676882d16ce 0x11744834a418d8a 0x104c27884711482 0x1d3c13188f91752)) (q (w 0x250c50f895713ea 0x28e45a686c50d8e 0x2494585808911d2 0xecc44c85f70c0a) (w 0x7a414c887f0f96 0x22c4676882d01a6 0x24c2131cb9b03d3 0x249618d8325180e)))))) (q (q (q (q (q (w 0x290606880e31761 0x32c452089251479 0x2c2e676882d01a6 0x16442cf84a31261) (w 0x81436885890f0e 0x30c41e2830506e2 0x255c3548707124a 0x29040c186c71286)) (q (w 0x20b4069885d1226 0xa541488cb119da 0x16261b5892b1616 0x1b4606989250791) (w 0x2b641f5849d11d1 0x249418282050b1e 0x5fc09683b50e62 0x250c4f289fb177e))) (q (q (w 0x2904069885d11b2 0x1a7a3c3cced105a 0xc0c1b886f51aa2 0xa444928ad1078a) (w 0x1e1c38386c10da2 0x1dc03a8cb11482 0x217448988d90b12 0x24ac676882d01a6)) (q (w 0x4c1d9889906d6 0x98c3e581e91162 0x1e1e22b815e8b13 0x48409184211016) (w 0x34c4c5818111f2 0x1c1c4a18ced105a 0x2cb442287ae9017 0x11c41f4847f11f2)))) (q (q (q (w 0x12dc26684c907de 0x36c52088e90ac6 0xecc068889901c6 0x1d451c887f02fe) (w 0x2734405807300ee 0x34c42e87071286 0x202e2da8ced105a 0x2116212824f0ba5)) (q (w 0xfbc1f487470eb6 0x158c1b084b7099a 0x35452088e90fd6 0x34c0bf8b4d01a2) (w 0xecc44c8ced105a 0xe2c1958c4e9483 0x2943a386990fd6 0x244c46c83f70eb6))) (q (q (w 0x33b441680d310ba 0x21cc30486728657 0x24c417a85d30b96 0x12fc463845b088e) (w 0x211419588e901c6 0x20b425b8b8d07d2 0xecc44c83bb19da 0x28e452086c713ea)) (q (w 0x302414642f587d6 0x16142bf86d1051e 0xcae1d988990ac6 0xbd6195845705e9) (w 0xcd447488c71261 0x25945878933098a 0x104c278890708e2 0x2a0c22688f908b6))))) (q (q (q (q (w 0x287c3a782f50b0b 0x1b0452086c51286 0x1d443f83b31132 0x33b441680d300ee) (w 0xbd651c880b0776 0xeec67685851059 0x16161d988991472 0x24cc11f83771909)) (q (w 0x24c422383350ba6 0xeec07184bf118e 0xecc44c86c713ea 0x1d3c2c2832b07d6) (w 0x6043628a1f1286 0x34c676882d1472 0xdbc69589328da3 0x1fac191838b1862))) (q (q (w 0xfbc3ad83e90e8e 0x211436888e907ee 0x22642c2832b096e 0x1b1450f880b0766) (w 0xbd40c089430e9e 0x7a449582630f96 0x20b445885891472 0xbd600980d319da)) (q (w 0xcae2f084490ba1 0x2e3460185ab1a8d 0x24c42b186730ce2 0x30c418d8325124a) (w 0x226465d832b1266 0xbd400983b30512 0x98c3e585891016 0x7a449588b101a6)))) (q (q (q (w 0x13242f18a5e81a7 0xc041a883c483d3 0x34ca131c2230452 0x63c54740d381a6) (w 0xbd622b89391406 0x283a195c42109cd 0x72c5c743518172 0x204106828c89cf)) (q (w 0x836210893c8103 0x35451e458580e6 0x5040b845898646 0x27e050809e8283) (w 0x16ae07189f70d6d 0x140627f8a750a01 0x208c368c19f149d 0x1b9a3adccd50fc6))) (q (q (w 0x35a23e5c3c7138e 0x328c48247eb8876 0x125e25384969017 0x217646288df078d) (w 0x4a439c88b1045 0xa7c0094899848e 0x10d621a844c9163 0x1b9a463c9a11611)) (q (w 0xd5c373c7af0c26 0x1b1437e8a1f1412 0x2366284898b026a 0xd9225cc4710971) (w 0x255c53b43658a5a 0x16b62d6863491d3 0x18d61f2864d1af5 0x155247cc4d50aa1))))))) (q (q (q (q (q (w 0x11fc4b0490789aa 0x244009492587ca 0x191c24286289257 0x259637c8d129263) (w 0xf52381c4710e05 0x1eea4d0c2ad0686 0x1e443fd881b032e 0x271e32086248f23)) (q (w 0x1b4219ac2af0669 0x75c4d046d1820a 0x1666296859883af 0x2020dfc1bf1a61) (w 0x67c2c440818546 0x1b7e0f286de8b13 0xe324d0c0c30991 0x15a43b3438d8332))) (q (q (w 0x1d9e1f2897a8ad3 0x224d0c0bb1341 0x12f2004c343067a 0x13542ab4a0f9726) (w 0x290654888169473 0xf14527c9bf11f1 0x24fa53ac81b1046 0x4ac4014a91927a)) (q (w 0x2cb623a8cfe9617 0x303a5b7c47514e5 0x27543fc45d78bae 0x13a4281851d09fe) (w 0xc2e1858628971f 0x1f8a5c9c6431a21 0x20ba0d6c1ad197a 0x1ed25cdc8231a7a)))) (q (q (q (w 0x215c27645a38b46 0xddc687898c8f6b 0x564029817a90af 0x9e40ba405382ba) (w 0x94e593825284f3 0x18aa593ca8102b9 0x23225d4c48f059e 0x29044174bb19a4e)) (q (w 0x8ae1158884976b 0x225c46283251259 0x27413d8afc977f 0x2fe61928c3084f7) (w 0x22d2601c1df0239 0xe1651a87f9070a 0x5d251ac6490f45 0xddc1b4405380a6))) (q (q (w 0x56c4ee8aa086d3 0x9c42e94aa18842 0x27441ad42718b96 0x302623a82bd09e2) (w 0x27c618389f10981 0x303e46285f91181 0x24bc616c5f91241 0xddc15e893298cb)) (q (w 0x209a499c35906b6 0x4a642c89301c6 0x33b43ad4c93970a 0x22f40d787c29963) (w 0x21ea0d7c1b11006 0x7c431541b18752 0x132427e8a290172 0x323c24586f7084e))))) (q (q (w 0x30405f89aa997b 0xb8c133869e997f 0xf1c1e282290d02 0x12c12d86de99cb) (w 0x347a025c35706aa 0x2dd2687c7f106ea 0x1d6a688c29f0546 0x3240a04d1b8752)) (q (w 0x347e22d82108283 0x2a7a693c4a502b5 0xdf4335810713a2 0x207c5b184751032) (w 0x140c69387f10df6 0x205c21d85231042 0x20c466b8d1f105a 0x1078a6e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,869296444452053127),(6,98967590600871),(7,98967590600851),(8,657604719695413264),(9,174),(10,239478555724302879372056982676053456799775627191435274),(14,309521584070535900715876286496),(17,121510196502728),(19,156547503123621811077211596800598703620128),(20,127008022585482),(23,128106460790951),(26,1008927827197239452),(32,14362787926),(34,133605092827283),(37,6368939089060312379133258705018920),(38,12618090910408166268950),(41,4462669911486872350414054800654482),(45,284753715345052483775252078606),(46,129207784038539),(49,1139543212648267893),(54,41875225666782005104206695762565955729),(56,435806883542358030672054009992),(60,19948530483311984024567814),(64,788223404620783751),(65,9799082127),(67,12618090910408166268998),(69,34760011924705551143452694),(71,136355885326525),(73,96217066496030),(74,851282596369686674),(76,27808651491857247890653213),(77,1135044011469906035),(78,1139547611231649980),(79,8117414166479464726673),(83,1139547611097202846),(84,7870367244415686452791706793541649),(85,64383048328715367900954771),(87,282270278373146871828672757766),(89,8117414157133615882380),(99,13651113095330942828587),(105,16241868914),(114,1121528813870399703),(118,716156463526002742),(121,133605361377481),(122,139104932528309),(123,11843327642267988451354),(124,117570471175457090184601610),(125,127008022913159),(127,963870386419859607),(128,9335146994218279608473),(131,8523409193479429144606),(132,66499000698567076326113426),(133,11806208973589243486237),(138,74962367014719950362837190),(155,122407096840672632358789126),(156,9187500967539676381337),(159,116009685147786),(160,56826413324833400894414988),(164,309514329630174497402702397472),(165,58035339135439730027274273),(167,1094503917571063974),(172,981886983952629915),(173,1843412),(175,986399382491603098),(176,792349332072929274772731658272),(178,76473561115163589048770715),(179,139102986346675),(187,626446022704158281875865084041),(195,15101239470),(196,9298240006267967594700),(197,6678437513345541177480),(198,36574175444400737622622240),(199,134705946779861),(212,711654513233231905),(214,8264852999535111446559),(215,1008911880117420065),(216,1008902534402801697),(217,864778000343506977),(219,1008893188151312417),(222,579393721486876025016562384936),(223,8117283551094550700171),(225,10552235715936553009183),(226,7896075758342134489233),(227,623996742166846378499186073800),(228,136904701657289),(235,869298093518168209),(236,123709823328401),(244,72846451587902580582596758),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194620672491619),(261,1324114368224616454),(262,129207314751630),(264,133606770196510),(266,9150422813659485626426),(268,1062978718233125003),(269,819750800968704134),(270,1035927981128999046),(271,1035927981531652230),(277,9150449853955188408377),(279,931039717331005828323848421448),(280,8855446083206707806350),(290,1342130966025822218),(292,6715331001493094449206),(293,136355549880488),(294,1117015863091470423),(296,1589803657770450970),(297,56221766037669437796352171),(298,8634112172070593200299),(299,1053944578930204810),(302,284758249185828961997027688479),(305,6491138615640113003696900110884896),(306,13023919262985399754778),(308,1414190210337841178),(311,136905573769387),(312,1058470170803470504),(315,129206173704365),(316,5111711971772808855189187672096916),(317,1139547611231649965),(318,71636972226331059042861204),(319,71333560125763489681875089),(320,117570471193471488694116358),(333,213862125977699),(343,139104932995265),(344,128657893679200),(346,8855301946026721869968),(351,63475320946320323218677814),(352,11289920813158069854226),(353,11806461178465904492561),(354,4125806661722910743014263376384913609589063714),(355,5829855740962542395422),(357,1116992773347090489),(358,1094498968694874259),(360,837769598330101906),(361,1089973376620331187),(362,9335174031210683621558),(363,950361788171845811),(367,990463861641951598581708914770),(368,1139543212648112304),(369,114859759342597481028821024),(370,8855419042361449373723),(377,8634085150470546735193),(378,139104396075227),(383,4612122900030191558685),(388,12416606363),(389,9003105598140916899991),(390,74960116147105199498666038),(391,9335151511563212128460),(392,1670883296013762582),(393,4464634540575601393696),(394,1139544312226996437),(395,76171292834334579537576138),(396,1094503917571096746),(405,129207784661131),(408,7708093146764150929878369727389722),(409,2434136759790973803798492227059736),(410,16980582641),(411,869296444452053046),(412,76473745650166570851860680),(413,127008022544518),(415,963853886832238615),(418,1008905284121591904),(422,1116998273120780461),(424,120960977133715),(431,12618009843415447429145),(432,14429634695),(433,15705358563),(434,1139543761330290893),(435,9039999091788108751027),(436,37782916774043986778521632),(437,16242262243),(447,1012672734756945604285275889698),(450,1135009371148263485),(451,2398324453952576544793),(452,6973711533059362496566),(453,2398346975798534291481),(454,19647221500728248306376718),(456,14429634643),(458,9335151511563211907253),(470,1139544311153205436),(474,123615100291544634567647238),(479,11806479223652350337056),(480,963870386419859479),(481,623968930305139101836910133274),(485,1139547611365736648),(487,12618482751613226860566),(488,9335174027361318961352),(489,139104530284769),(495,127007150432391),(496,14794739153262386675778),(502,1468229558448218118),(515,15532626932808100134920),(517,128107534688406),(522,12618482721376321060879),(524,3911052058432744284170),(533,103375185313602399407587400),(538,13758939278),(539,122407096840658888262115334),(541,123709890822301),(544,9335174029561348718773),(545,1032515439619671655611281924127),(546,623994324093756131316914692244),(560,16175079636),(561,37782510941152621719928854),(562,29319808829428677921341469),(569,139103322202272),(573,12470404365078758055954),(574,12470512453668838203410),(587,1103514964244193426),(590,846853145309220564801958363154),(593,931043344219167655751412285492),(603,132506923581645),(604,1540347076943732806),(611,968389381894381715),(615,127008023134358),(623,14362820694),(627,7416298266895443984529),(634,121510397894811),(640,76170591763467142023053466),(650,37782510941167465194053654),(656,16711614581),(657,123709890977992),(663,121510733349021),(665,139104395993309),(666,123705796829329),(667,139103322218696),(668,1139547609218121885),(671,139103053611165),(672,111829918476942290041921591),(674,3514711),(675,1139544312227045589),(683,36574286124867380446691360),(686,15906717873),(688,837771247731761298),(689,16242229475),(690,1080959577744744497),(692,277330306866150144393750085666),(697,1044962120431968425),(699,3547447),(705,130305752514731),(706,129207314751503),(708,2398324453952106733582),(714,2454431560583041301546289728946210),(715,1094495670428213395),(716,9335169527061702992077),(718,16712106185),(720,626464157735231702525732356240),(721,1085494518957334697),(724,139104395993248),(725,26297162157928485549760526),(726,136902687924377),(728,9335169526511208628397),(732,940939006552453628518105317402),(743,127558852329607),(747,37783101309056310470508573),(748,37783396492999085485949016),(749,74962367019223544285446278),(751,13429734148749316948012),(753,1085496717511073962),(757,819754099772031030),(760,52174511276858908223245567086349860904),(761,9298244509318241452204),(766,123616834470152191827386402),(771,75264524669136513130922184),(778,13651113095330339184727),(780,139104060121269),(782,9335137998562219237521),(783,14362001441),(784,859166961513258265664530341919),(785,1121529912039489715),(792,14020088512500852293692),(793,224307486441571),(794,1139547609620979900),(797,13724918087124272185396),(798,905311496300576916),(799,16108044518),(802,616567590146571189319584022696),(810,9150688575525389566132),(811,1135030266030686301),(812,76171514204273412018962632),(815,12765709898993713274909),(817,1058472916629209118),(821,711654509138894875),(823,1121530463137374361),(827,8966099522201434030248),(828,8357145076113027251948350610014240),(833,139103321694361),(834,10551929459065653248025),(835,134706416558269),(836,9335137990317962666160),(841,29319808829438023770046493),(842,9150404801458388541468),(843,9003002017000365203609),(844,14351864145614343323654),(845,14499438098204019736582),(846,837756402579759239),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,9298276025712023183453),(854,235851754471456),(855,3547451),(856,37782916774058281973399612),(857,136904701190297),(858,120410617364573),(859,10551929453568162258958),(860,188022327369750),(861,3514649),(862,3547417),(863,3416349),(864,11806208971389213605905),(865,12215115830),(868,3514655),(869,111063963394187),(870,14499591230488700059682),(871,26296202859679909463449626),(872,1008911871862104089),(873,14499591248083033849922),(874,217710819360870),(875,1585335794821455960),(876,3186983),(877,235851754438688),(879,32040223802813787805122570),(881,3350827),(882,277328793864097631546246447120),(883,517286689366230118061172669833153459150879),(884,282280554095039643588122443794),(886,1139544860908855453),(887,1544788004408139807),(889,3121439),(891,14430126215),(892,1139531116342124698),(893,15503909074),(894,3416379),(897,15237960912789815353375),(898,80273610948675),(902,12214255646),(904,3547457),(905,3187043),(906,14315123807345938333762),(907,215511796105318),(908,14647165200672710262850),(909,124807925784691),(910,14942313105852063088706),(911,15052993570294320398402),(912,3219811),(915,3252579),(916,1139543208487010334),(917,132506251927705),(918,3187027),(919,3318099),(921,136905574195431),(923,284755528881373903497283764246),(924,34760233285634986286137366),(926,1121528813870096557),(927,131956025942106),(928,1292583126337929242),(929,123314123386405015691821122),(930,14228717713),(931,118211795427475),(934,711649014735487006),(938,1139543212648267957),(939,1053968766440915078),(941,1008911880251703329),(942,1080944184179867760),(943,702641815480746012),(946,1049431081818857606),(947,1646737),(949,1121529913046376658),(950,277331515939561726010775109666),(951,14905473674646081077292),(953,1116972981198831736),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(957,16108044462),(958,104576695600647841765384221),(959,3416435),(960,3449203),(963,1085487920276807834),(965,1121523314097250473),(966,1116998272919207993),(968,864778000343892001),(969,11585118278274758623261),(972,126035128903319903525101618),(973,127008022683795),(975,29319845736432572427624479),(976,120960977551507),(977,1139544860908757149),(978,100059853537310),(981,1418702609883824188),(983,12765561280206010277919),(985,9335174031206992150696),(986,27808651527870649867649038),(991,9298240006262598221958),(997,309520072249192106574746091552),(1000,864778000343957537),(1007,98967590625448),(1013,123708481183889),(1017,139104932503705),(1018,309521584070535900715809177632),(1023,139103993176234),(1029,8855446079355061403737),(1033,11806208973589243494429),(1034,29319808829440772280672285),(1049,1053962172860842122),(1050,32039338462675541940060166),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1057,16174686381),(1058,129207784300683),(1059,1765467133854670854),(1061,981864992377716826),(1063,1008886590141939808),(1065,7121294492848293650486),(1067,601676641603635984366515249166),(1069,9150404794861318774800),(1070,792357796324581029851909455904),(1071,11585118263981107462170),(1073,4464634531228745654297),(1075,1134987379708313724),(1077,139104933011625),(1080,1062978719373934731),(1081,9298167939323516395550),(1082,601707171482019217629267410998),(1083,1008893187613794337),(1084,544755278406032920444406988938),(1085,1008911880251637793),(1086,12987070831177367224352),(1088,127007821758663),(1089,16912449594),(1093,9298140884736309698590),(1100,15772000427),(1105,8265105217604838694970),(1112,11879686289),(1123,37781108803955435071840278),(1132,2535585955985303143781221217329166),(1134,8043744286519219970071),(1135,9298239962829606625341),(1138,7896044216647773003834),(1140,127243907094933251748798519),(1141,8855419025868774957083),(1142,9298167937122211668057),(1148,12987052816778924843040),(1155,1585333595798167584),(1166,1000285777286429109445917474850),(1170,1139531116678127770),(1173,1171591),(1176,1139544311086096562),(1177,777502515926371432365142917146),(1179,8966158071747718054092),(1180,1974484),(1181,120960977551387),(1182,13557637262),(1183,15906537672),(1184,16108011694),(1185,3383583),(1186,2629919),(1187,5903647235703502340231),(1188,9150621011629736509529),(1189,32947139632030936394186758),(1190,1445722007819452472),(1191,9150666047626010296409),(1192,10551947470165694996502),(1193,5801383230797183359292692140400662),(1194,1292568830941724704),(1195,3449209),(1196,3088705),(1197,8264979067335235330075),(1198,1094503917638443206),(1199,1008893188419747873),(1200,1139531116342476954),(1201,4464634536726706454560),(1202,626465367804920604102992543777),(1203,8486484160886587252763),(1204,2892063),(1205,1135044011537268957),(1206,3088695),(1207,37783396492986989851140125),(1208,3383611),(1209,132506990280809),(1210,8707655931444491026493),(1211,129207382008018),(1212,616564261504849560192244039702),(1213,1736849),(1214,3547423),(1215,313091682872998208164800610350533086134406),(1216,86441553801713007995387935),(1217,708131022280062442320593084447),(1218,8855301932278463569979),(1219,118210788794503),(1220,16108011627),(1221,10551947470165694996494),(1222,86441775180659589822799886),(1223,1139539913106628796),(1224,896295497529737232),(1225,118210788909194),(1226,11437526296992653131814),(1227,11806479192865622130736),(1228,1135043461982617785),(1229,6863008500583537827867),(1230,14430052502),(1231,10551974489564368805902),(1232,14429872275),(1233,1139544861915488429),(1234,2629947),(1235,1445688469694595114),(1236,309514328670813196232205615135),(1237,1139547611231568050),(1238,1139543212648317130),(1239,19647258394216945615552526),(1240,626472622208528154501192302766),(1241,1589839395187032124),(1242,1581086),(1243,7121262966551994310710),(1244,720660062952030265),(1245,13688047119174080364604),(1246,3514721),(1247,2892097),(1248,176478126571552),(1249,3579082717203458818077),(1250,157786428899360),(1251,1139547611231699154),(1252,9335169527061367455956),(1253,11584848044704326213661),(1254,3383643),(1255,2892123),(1256,2842939),(1257,2580767),(1258,707150362641645626),(1259,37783211917454912755327005),(1260,8265136760946588352608),(1261,594245071879327059109264850984),(1262,15101305051),(1263,16980386013),(1264,16980385952),(1265,9150670557827942441133),(1266,3383607),(1267,36574286156372784414244886),(1268,36574286084320138514333728),(1269,2629943),(1270,9187523489386238115992),(1271,2312442301262406305528384630046738),(1272,26297162157928486757777430),(1273,16926990787607296603275286),(1274,3449175),(1275,1292580927314640918),(1276,26599578080260235488083990),(1277,3383639),(1278,3088727),(1279,2547999),(1280,76473561092630749182853276),(1281,139103053766856),(1282,9150593984536427307062),(1283,2892119),(1284,3416445),(1285,9187347831406638301320),(1286,9150593972441799458873),(1287,42041297796418856933272514776873041942),(1288,139104933011640),(1289,29319845722916825407553568),(1290,19647258443765338347929626),(1291,2580791),(1292,18136064257745605194104854),(1293,1139547611231699122),(1294,1094504467595583658),(1295,3416411),(1296,2842967),(1297,138553565610096),(1298,139104933011688),(1299,136905506594969),(1300,98416425255046),(1301,1085494517078286505),(1302,940931153109499728499986358304),(1303,120960977617035),(1304,131957100101662),(1305,8486484121853924925523),(1306,1139544311152943261),(1307,8486340029205837258813),(1308,36574286124867380379582496),(1309,120410080870554),(1310,19647110820264355939139598),(1311,8966135548799832473746),(1312,7084369466306188484638),(1313,1058470171004756141),(1314,86441553801710807428620317),(1315,16108044391),(1316,8486340030308973068315),(1317,1094498968963571890),(1318,1085466478122352670),(1319,11843354684208932642848),(1320,138554573168812),(1321,131956429463696),(1322,287236849089221411937397956634),(1323,3383667),(1324,3039553),(1325,5050916748228279694518374927663136),(1326,37783211921949166198521888),(1327,986406530055766216),(1328,2332704912893443004169322554933270),(1329,3039543),(1330,118211057139847),(1331,309519768837001462063827255318),(1332,1693488165703065656),(1333,73450582456316567458594962),(1334,9298275992726473170974),(1335,9150639008432972570679),(1336,1035945575596540038),(1337,13651153631026661179442),(1338,37222278495847171376844260680000602142),(1339,113643491624268673533354039),(1340,1445688469694529562),(1341,8523413684433464967302),(1342,16174973132),(1343,3121467),(1344,129207784136843),(1345,129207314727054),(1346,11806461178466844147744),(1347,1139543212648317098),(1348,1666466560019808306),(1349,8043645190835213647905),(1350,139102985822269),(1351,1139544862318485724),(1352,130306356625550),(1353,13651108582383788974135),(1354,1139531116342493384),(1355,8154420235271450837128),(1356,284744042757759830836367278102),(1357,139100838338653),(1358,139104060407989),(1359,11585073225236054728730),(1360,133606435201243),(1361,1103514963975757970),(1362,133605831188693),(1363,1044962122311188519),(1364,9335169526511208620205),(1365,11806208973588706598929),(1366,129207314825370),(1367,72846451592388036992663606),(1368,133605831123122),(1369,15200680128819680215100),(1370,74960116241692341310070841),(1371,12886204480),(1372,1094495120404332698),(1373,127008023068814),(1374,118211728736455),(1375,7084252354570109820987),(1376,12885426206),(1377,120410617782426),(1378,6789108968389319221393),(1379,121510196510920),(1380,1135044011537268948),(1381,73148683042790293212610695),(1382,1121530463741853896),(1383,3039579),(1384,2028404386284037923462673126735878),(1385,1121530463137849543),(1386,157786428866592),(1387,133605092409491),(1388,127008761372838),(1389,133605361377430),(1390,123315045737123898500644930),(1391,9335137998015349260457),(1392,1139544310817661106),(1393,16712106153),(1394,133606837903575),(1395,1080962878159519856),(1396,10551929440923711389721),(1397,120410080493710),(1398,27808651491856696322809878),(1399,1418651476888338446),(1400,309504657042854804172140847118),(1401,15503794342),(1402,1099011915513651410),(1403,1292566082363932698),(1404,139104597278893),(1405,26296202859679909463449614),(1406,1139547611231781084),(1407,11806479192865420607517),(1408,188572754444320),(1409,3579064714900315308054),(1410,9297978704020017471542),(1411,3579064684661128249358),(1412,10551803340134145040406),(1413,8264843959346414444571),(1414,131956831895610),(1415,12765709902292852490266),(1416,240188176272918688670088126495),(1417,8523413693779313803398),(1418,111829881506892948957519927),(1419,900821639964467334),(1420,1121529914053157077),(1421,129207784661162),(1422,139103993348301),(1423,14020646993489933729852),(1424,70728027219221609805037674),(1425,544759813427198308464242081834),(1426,12654984380961251581974),(1427,71032730812567764683939986),(1428,9298244509318241558704),(1429,16926990841650492131721238),(1430,284754017687187866718277197846),(1431,129204025663563),(1432,26599578134303431016497166),(1433,3579064684661128249366),(1434,26599578080272879938953242),(1435,9298212975316300472413),(1436,11437499272096421175334),(1437,15503909014),(1438,129207314366606),(1439,8855477610053501239440),(1440,9335146996416699236506),(1441,1121528813870399654),(1442,15101304989),(1443,86445058993852977741291542),(1444,9003105606937009922230),(1445,129207784546474),(1446,10551929453568162258970),(1447,136905573720217),(1448,111063963197575),(1449,12617969311018801094687),(1450,542278793642921171429886263318),(1451,7084252339176946802713),(1452,136904701657257),(1453,8855274911783164182555),(1454,127008761045127),(1455,1139543208688459933),(1456,139104060244156),(1457,187),(1458,1711502556964552764),(1459,12765561280205473407007),(1460,1058466873409683661),(1461,309521584070553915114117136413),(1462,1121530463943147702),(1463,111830250545370408986271794),(1464,837768498281513018),(1465,7160294778276284340555670570369083),(1466,810742502202261534),(1467,11437373169657520209951),(1468,1058466323049701515),(1469,864790096045736000),(1470,1094503917638443174),(1471,995415378779332754),(1472,3514715),(1473,1666456664415027250),(1474,1139539913509036205),(1475,8265123232005697019962),(1476,8043645193034236928064),(1477,968389932053233811),(1478,1085496717980590253),(1479,542278794823679445675146977338),(1480,1292583676697788442),(1481,9187573050424696651975),(1482,1292568831210225696),(1483,277331515939597768003812868140),(1484,13651113095330674655303),(1485,871584749322576784880501506073),(1486,1558357077675171922),(1487,1121528814205984944),(1488,1837524727892598790),(1489,1080990369574109323),(1490,128658296782878),(1491,53199119357155448965939336),(1492,1094498968694907027),(1493,139104932921525),(1494,1089990971021230278),(1495,1089998118048161993),(1496,9150593972440189042721),(1497,1085494518957662409),(1498,9150449851754554531870),(1499,14430126103),(1500,1121523315976626377),(1501,127008023060630),(1502,132506990485680),(1503,9150666030035837517881),(1504,127008022667399),(1505,76171477315286115515269330),(1506,1094504467595583690),(1507,1139544311555875029),(1508,1044962121573015718),(1509,1139544311555596466),(1510,3121495),(1511,3579082717203525992480),(1512,1139544862318485692),(1513,1085496717980950733),(1514,1139543762806513837),(1515,37783211944481459865616416),(1516,309521584070576447957808676896),(1517,1450155),(1518,10551974491763392094230),(1519,1819510327235371014),(1520,1121523315976298665),(1521,9335169527061702738093),(1522,127008761258150),(1523,127008761372807),(1524,3579082699059637731350),(1525,1950157048700657686),(1526,1139531666299461789),(1527,1139545409590984885),(1528,8929215044004330766538),(1529,123709823656093),(1530,96718677800186443045756969),(1531,133055538454729),(1532,96718677800160054364004384),(1533,12953501750),(1534,128658297012282),(1535,1581110),(1536,9298240006267967209642),(1537,4543735175809477337035644383395976),(1538,1116991675178483832),(1539,136905372786872),(1540,284753715308100463677694885914),(1541,123705595469969),(1542,4612172460519632371744),(1543,131956831944768),(1544,75264524642109965081100456),(1545,124806650757288),(1546,9298244509318174343337),(1547,9298280542513911357651),(1548,9150404784419448447030),(1549,1099011914909573335),(1550,133605361377415),(1551,1121528814004502732),(1552,133605092925590),(1553,9335169527061367193780),(1554,139104932765880),(1555,9298240006267967250602),(1556,9298280542513911357661),(1557,1139539913106604205),(1558,138553901154417),(1559,136904768495769),(1560,11806479192865622130720),(1561,120406858768467),(1562,11806479192865622065184),(1563,711652310518341665),(1564,1139539913509396685),(1565,1040418382992457758),(1566,11437499272096421175318),(1567,1139543211641249949),(1568,1139539913106366621),(1569,10671554584),(1570,1053941280395296874),(1571,981883686357368922),(1572,963870386016215063),(1573,869295894763380881),(1574,981870484633411611),(1575,960671696029296940649682370594),(1576,8634085138376321482785),(1577,3039519),(1578,9335174031210750632136),(1579,11437373169657520111647),(1580,5050916748228279694518374927654944),(1581,8670987648568281907338),(1582,11843201538727830872090),(1583,11806208974138932191257),(1584,94911671576630870917136428),(1585,14832795848),(1586,138554573111420),(1587,120410079993883),(1588,16712007737),(1589,1139544862318100653),(1590,968367938397724810),(1591,131956428595296),(1592,131957100642400),(1593,284753715345052498618726211606),(1594,1117024664487215319),(1595,56826044448500371395133588),(1596,129206845006024),(1597,9298140900131283918875),(1598,990912328639242394),(1599,122408351372412926619615298),(1600,11584893080700599877643),(1601,1139547611030405333),(1602,8486322015906839584791),(1603,1324114368224616471),(1604,123617129618052973334986786),(1605,129205905006731),(1606,56825306493165181198278795),(1607,1094495670428688586),(1608,1103514965116666071),(1609,139103993348269),(1610,8670987639219748421766),(1611,1585335794821455904),(1612,129207382007955),(1613,132505984000157),(1614,129758144454826),(1615,173179591688224),(1616,1085496717511114909),(1617,8855401009271242760281),(1618,11585046203638290464813),(1619,6789108968389319229585),(1620,1058466323049455763),(1621,131956832206944),(1622,8855148809893817745441),(1623,188030850195478),(1624,123158188458017),(1625,138554170458236),(1626,128658296766492),(1627,9187573052624927580329),(1628,128658297274458),(1629,132506923409578),(1630,1094503916833038551),(1631,1139547611231117459),(1632,1040449725651320982),(1633,129207313866835),(1634,9150666047630171045977),(1635,9150593984536695742522),(1636,9150566911255912357917),(1637,981871590654828571),(1638,1585320401054195729),(1639,136354877866097),(1640,136355549855864),(1641,123709756604576),(1642,864778000075071521),(1643,183),(1644,1080990364205138054),(1645,9298240006267967594643),(1646,56825306493165181198278796),(1647,8486367051903113371681),(1648,58034269170230913495998497),(1649,66497856869826268782346380),(1650,64475265903537215234865257122017591328),(1651,128658297061440),(1652,9150670557278186627245),(1653,9298023790046486437952),(1654,159),(1655,7084401006901038776476),(1656,133605830647955),(1657,58035080944080237218766879),(1658,133605764030614),(1659,7859263322892843270280),(1660,123709756727507),(1661,193),(1662,129207784546506),(1663,27808651527885493341773846),(1664,8043645194133748531233),(1665,1040455773166362759),(1666,8265123235304366096417),(1667,75264524651112766155096154),(1668,11437526317883373985814),(1669,70728027169676516144496746),(1670,8486150854381987700785),(1671,777474102996887604790609461278),(1672,6641625099887354978334),(1673,1008911880251736097),(1674,8966135551550222188726),(1675,7932820613957418115208),(1676,1010272715659251607974130942004),(1677,1008902534402867233),(1678,19647221536757595215470614),(1680,96723215973969593341706272),(1681,131957100331066),(1682,309521584070553912365539541018),(1684,8264961087019841667105),(1685,1139543212648104124),(1686,8782716688776668839248514517295126),(1690,11621863147636018077725),(1693,96768433111182),(1695,66496823744058005491163275),(1698,15200680102428179562528),(1700,10551803340134145040398),(1701,1040451924875460755),(1703,9187564045425672847533),(1705,139103321718941),(1706,7084234306634415071249),(1707,1878051628255952970),(1708,215419400557778545337688121373),(1709,284752505349182113926925770781),(1710,284752505349182113926925770778),(1711,12765664862997775466522),(1712,139104932823221),(1713,284753715308032908034016804895),(1714,11621840609843316252698),(1715,1558366973212639306),(1717,139103321694353),(1718,139103322218641),(1719,139103321661585),(1720,12885426230),(1721,76473450479735696445317318),(1723,27506087995559712257204238),(1724,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20aa40fc47510c5 0x209c416c5f908b6 0x17e44154107820e 0x12ac2304863904e) (w 0x34362fc8d0c9a3f 0x2782693c3b3112d 0x35bc3e84d2f8326 0x1e42698c53b0752)) (q (w 0x4c29d8d310752 0x225454289269a63 0x6641e44a859186 0x49433587f89a67) (w 0x5fa092cc4d114a 0x169429b466b9722 0x2a7c54685409723 0x22ea546c77f0dfa))) (q (q (w 0x1eda626c7e10646 0x223269bc8870346 0xa9456f499b9336 0x20ac0cc880895bf) (w 0x20bc26e87d29a73 0x34f621f8b9e89bb 0x19c26a0c3e71271 0x190c24286290612)) (q (w 0x108422b89391476 0x21ac17787b28613 0x33c2435c09d1422 0x29e40854cf18abe) (w 0x14f41d6410b86ea 0x29e65a48670875b 0x208a5a4c1ab1005 0x227a6a1c88f0d9e)))) (q (q (q (w 0x1d642aa4d47875e 0x15dc61e8d469a9b 0x23242718d4d01aa 0x152c368878d110e) (w 0x2102368c0130fb6 0x227a6a3c0e901e2 0xa240094d4d96c6 0x1eae3d583588513)) (q (w 0x2ab402c81431081 0x2340094d519256 0x354424888411ad3 0x11a42914d519256) (w 0x21042488aac9aeb 0x344a6bdc92b1ad2 0xcc44654d7d9542 0xcc647c88c9066a))) (q (q (w 0x303c1988aa11179 0x250c37e8a090e9e 0x140c6be8d490d8a 0x54c44f842112ee) (w 0x48402c88410922 0x1cc6a887fb1af6 0x15bc55b881b1256 0x12446788aac8663)) (q (w 0x23042af805d1082 0x2b6a02ec92b0662 0x35ec02c88410172 0x17602e88b91256) (w 0x4a198c45b1179 0x9ec43548b98112 0x1d9611e876490d7 0x23143e481a31055))))) (q (q (q (q (w 0x2ade69b88169543 0x34de3dd872b1aa9 0x67c0d1872b0f59 0x18843d74d379a6e) (w 0x10943654d5188ea 0x35ee19d83f51aab 0x6426bec62f0a81 0x25da03fc07f01d6)) (q (w 0x2cf4242869d0a5e 0x4d427840eb87ca 0x244c30a88e08d3b 0x159e2b6856711e2) (w 0x1f3a30ac4d5010d 0x23863e087cd16de 0x2402489cb450ab1 0x238e471891f120e))) (q (q (w 0x2dbe618894512a1 0xf241e2828f12e9 0x35fe1d9894092eb 0x4a6c0c6cb0025) (w 0x109410c4d83908a 0x2f405c8aac8433 0x334e2348cd29b0b 0xd526c3c5f7100d)) (q (w 0x7fc15a4a17942e 0x104411e85b2856b 0x27ec3888678847b 0x117468944118e76) (w 0x180c60646798f22 0x2540478628981b 0x36264df8c30811f 0x362e3e382991185)))) (q (q (q (w 0x36360068c131685 0xfa26c7c23f06b5 0xc2c3384d91886a 0xc2e24086430992) (w 0x338a6c9cced19bd 0x3642671c2d1012a 0x273c2754d9187ea 0x2b4e56984c4939f)) (q (w 0x3e1c98397001d 0x3656262857f1a29 0x13146ca857f1751 0x365e5c084ea9b2b) (w 0xa026ccc5f7124d 0x366e0c1817f00ee 0x316a069c3af01a5 0x34c43f4c5b8656))) (q (q (w 0x21fe194830481a7 0x9142ef86e30ee1 0x10c03385bb048b 0x177e0b1868104be) (w 0x97c02180670831 0x287c0b1835909de 0xbda021c6bf0dfa 0x76c2ac40678682)) (q (w 0x10661708d2a84bf 0x1b8e1fb80910899 0x1b6c38747718842 0x15ca6cfcc351b3b) (w 0x10bc1224237846e 0xda42778261009e 0x91661a8707139a 0x21b2130c47504b9)))))) (q (q (q (q (q (w 0x1fea2b9c3a70766 0xf9449c486d8256 0x12ac25286289b43 0x21ac5c88a249b47) (w 0x1f946bd80129b4b 0x369e2fb85f90fce 0x156c3f082bd04b9 0x340c3b884710fae)) (q (w 0x1f9400986f701f6 0x17dc2fc8da70fce 0x1f4c22d80fb8fd2 0x1bde3ec80d31886) (w 0x1f94009855f1a05 0x17dc2fc8da70fce 0x2d8c37b845b0fd2 0x310e253830e8def))) (q (q (w 0x13b20a7c14f01a5 0x1c5225ac54d096a 0x30da38ac5050a0e 0x1f563ea87e3076e) (w 0x34a525ca4b01a5 0x154c48444438886 0x1fa406c8896986f 0x1f4c3a78b9a9b4f)) (q (w 0x2cd625f8b3513f6 0x13f25cdc0d50ded 0x18ac0694da98a4a 0x2d865de8b608c57) (w 0x33fa6d5ca8d0d89 0x34a546ca8d0a06 0x2e6c19f49ab9356 0x81c1048ad0867f)))) (q (q (q (w 0x2b5e56b80d29737 0x230c6d6c5f71189 0x1e440c98cd29b5f 0x16cc11d811e99a7) (w 0x41c0ec423b847a 0x28242dc410788ce 0x1f543ed423d943e 0xa8c6798d108b67)) (q (w 0x68c46042a3853e 0x99c3b645b98f8a 0x1ec40cf87ac8fab 0x6d40d187d28f5b) (w 0x4d442f47ad8f5a 0x2f0c3258af490bf 0xaf418e804a9787 0x66c2eb4cf38452))) (q (q (w 0x287650e80d28baf 0x34a163c2c7105d 0xb24069448b8916 0x192e32580d28593) (w 0x34a324c64901a5 0x189406946278c4e 0x18a631480d28c4b 0xdaa2afc55f01a5)) (q (w 0x1904069436b8c22 0x191e32380d28c83 0x34a240c48101a5 0x12240694485890a) (w 0x125630884948913 0x34a24cc6110931 0x123c06944918922 0xb4e30882d2891f))))) (q (q (q (q (w 0x34a321c64301a5 0x2ae406942cf859e 0x2a8e3088aa29573 0x2b222b1c6110ac5) (w 0x2bf40694ac98c22 0x151e2a380d295fb 0x2eb24e4c6111391 0x2c640694bad8c22)) (q (w 0x2f1e5e380d29633 0x34a4aec95d01a5 0x2a9406941018202 0x2ac655880d2954b) (w 0x30a218ac31501a5 0x2f140694c298c22 0x2ebe3088bae978b 0x2fda5f8c61117e1))) (q (q (w 0x4540694bf78c22 0x11602280d2822b 0x34a079c0f301a5 0x29ac06945978b2e) (w 0x2db65b680d294d7 0x196218bc31701a5 0x2d0406946598c22 0x21d643a80d29683)) (q (w 0x1a1a4b5c61112d5 0x184432a46878c22 0x286e50d80d28cab 0x34a60ecc1d01a5) (w 0x18445f14c1b9836 0x2f2e5e580d297c7 0x34a611c6111845 0x31540694a3f947e)))) (q (q (q (w 0x2b6e56d80d298ab 0x34a04ec09d01a5 0xb540694a119422 0xc6618c80d285ab) (w 0x34a65bccb701a5 0x2bd406942118422 0x32463088c9095eb 0x34a5eac61117a9)) (q (w 0x71c06942cd859a 0x2b8657080d2838f 0x16624d8c6111361 0x176c06945998c22) (w 0x33d667a80d28bb7 0x34a565c6111595 0x323c0694d119a2a 0x2dce5b980d2991f))) (q (q (w 0x34a49bc93701a5 0x184460b46238c46 0x19de33b80d2982f 0x34a322c64501a5) (w 0x289406949c7938e 0x2df65be80d2944b 0x34a1b3c36701a5 0x18441b243d387a6)) (q (w 0x24c649880d286cb 0x34a24bc611092d 0x1dac0694b939726 0x9ee13d80d28ed7) (w 0x34a65fccbf01a5 0x32f406947b38f66 0x28d651a80d2997b 0x34a499c6111265))))))) (q (q (q (q (q (q (w 0x2ea406943098612 0x215e42b80d29753 0x34a572cae501a5 0x33c406943ad875a) (w 0x17602e80d299e3 0x159a047c08f01a5 0x21ac06945678c22 0xc2e18580d28c23)) (q (w 0x34a435cc2101a5 0x3ac0694a7994f2 0x30866ca80d281d7 0x34a68acda301a5) (w 0x289c0694d959b4a 0x34e5e180d2944f 0x76242dc85b0f75 0x26144574bc39aea))) (q (q (w 0x332666489089aeb 0x1e4a5b5c32516d5 0x279461e47939a6a 0x17b45f74d358e0e) (w 0x23ea2f6c6910d1e 0x19f25f7c8ef09aa 0x23d253fc35514fe 0x17dc44b473f8e7e)) (q (w 0x66c4144da3912a 0x84c2c64da5900e 0x2fec443421387f6 0x107c2968bf09b63) (w 0x34a46d84db387ce 0x6840dc87a49b63 0x6ac0ca87a49b6b 0x35bc6d841958fee)))) (q (q (q (w 0x21604288688357 0x1f5a0d5c6c30355 0x223a0cac1ab032a 0xeac44381b91ad6) (w 0x36de0ca81ab0fae 0x205c0d08d53111d 0x6ac3eb81951b6e 0x2ffc55b41958326)) (q (w 0x1c320cac6c3032a 0x1fdc5ff88870332 0x2ffe0c9811e8357 0x2ffc6dbc0cf12f5) (w 0x9441c4bff8356 0x34a26dcc0590172 0x2fc3144dbb9816 0x5a403f88389b7b))) (q (q (w 0x64c07681170192 0x221c6dd81ab00d2 0x2ffc0d5806b066e 0x6ac0c9853480ff) (w 0x337413983a282d3 0x4f405183b10316 0x5a469480ed00f6 0x6ac0ca81930776)) (q (w 0x1ee5ff810f00fe 0x214c0518db902e1 0x64c19e8343136e 0x221a087c10f0356) (w 0x1fc5ff810f00f6 0x1ec6db811680f7 0x34a203dc1ab0326 0x302c5fd8887010a))))) (q (q (q (q (w 0x302c0d5407f8356 0x23c3218c62810b 0x132047c0950c52 0x226c1868631179a) (w 0x2dfc04786870ce2 0x6fc281852f111a 0x3bc07680e70082 0x6440688113021a)) (q (w 0xe244438d290492 0x22740c9836f10a6 0xdc01d81ab032a 0x223c03f807b0072) (w 0x3234076408f810a 0x64c1248191021a 0x1fc03d80370356 0x1ee0428db1011e))) (q (q (w 0x2fec03d86c3156d 0x6740da87a480f7 0x156421d84690f6e 0x1ec3eb81ab0326) (w 0x1fc6da888e80ff 0xf0203dc07b0fae 0x266a03fc0d11676 0x48403983af167a)) (q (w 0x1fc0bf8a3d010b 0x348444987071286 0x205c14c85f90026 0x1e340e088971b46) (w 0x2fcc2ac845b110e 0x2d1422e87b700f6 0x224c2fc8896811f 0x1062073c45b012b)))) (q (q (q (w 0x2140bf40ed86de 0x244c0e7807f0306 0x39c361881700f6 0x250c22d88691b46) (w 0x30d4301867c810b 0x309458240e786ee 0xf241d7831b110a 0x221c0478299078e)) (q (w 0x1edc0ad81d5039e 0x214383845d1226 0x1ec22d889710d2 0x1c24504867c810b) (w 0x4360e7891281df 0xd74168408f811e 0x28e2087c1670d1e 0x44e45988a70456))) (q (q (w 0x24e20b3c2730b61 0x2f8a0b4c5ef062a 0x59e0b4833502ce 0x64c2d483b71a25) (w 0x2a7c6b280408317 0x258408481210f36 0x62c1db872905f2 0x280c57c89c9094e)) (q (w 0xe7c1c7836f17aa 0x59c13985ef177a 0x4c0b4833517c6 0x18b466389e88213) (w 0x129c0c5845b0df6 0x1a241f4801315f2 0x424459889f0456 0xdbc2cc8bd505f2)))))) (q (q (q (q (q (w 0x17bc5de839f071e 0xcd45f1816704e6 0x298c61e410982d2 0x33b468941678a82) (w 0x8041c78c228317 0x6562c08d3a8323 0x6ae2f782ab16c1 0x62a0dacced10f5)) (q (w 0x64c2d48399073e 0x7060c985a8837f 0x2f8c34686471271 0x21ea0dfc1bf0bde) (w 0xabc0c5424988be 0x14fc61f418b837e 0xabc0c581b508d6 0x30420c5c1c1037e))) (q (q (w 0x6fe0fe8b9f0542 0x6aa0e0c84316bd 0x205440c41ab8732 0x1fe445288a71146) (w 0x278a155c2f90082 0xabe2f78013066a 0x22ea186ca0d02c1 0x119c01a431590da)) (q (w 0x1cf41b58d2b0d22 0x229a01ac5ef037e 0x1a2c28185330aa6 0x255c4de86650c5a) (w 0x227c1e2870b0e1e 0x183c2c888b30456 0xd7658588ee866f 0x25c44de8a9f0aa6)))) (q (q (q (w 0x9921c4c7070e1e 0x22ec3fd85530256 0x5861c483c502c2 0x1a54192812b11f5) (w 0x1d643578a9f062a 0xbe40b08a0d0aa6 0x9cc19b85030a66 0xd40c88be306de)) (q (w 0x6ac15781090382 0x4ae17c85ef0316 0x58633289590789 0x23ec45d88e911dd) (w 0x99654f8a550dfe 0x1041328ced1995 0x2be4316845b1922 0x183c2c883370256))) (q (q (w 0x2f8c0c8836f04e6 0x17bc17c82af006a 0x6ac0e0818b0212 0x4ae1928160806b) (w 0x154c1db864716e5 0x33240b0c0131272 0x5820c8c80d11f6 0x64409588bb1712)) (q (w 0x6ac0e0818b0212 0xd42f7860f0b22 0x242409588bc82c3 0x17bc307859102c2) (w 0x210c19a81ab0316 0x4ac421897282c3 0x62c2f78b631166 0x5840d58d4d02c2))))) (q (q (q (q (w 0x8ac5e74161866a 0xe3c44f88a7066a 0xd5c53b831484cb 0x1d4c0c886af12ae) (w 0x140c13285530eb2 0x18a415b818b0356 0x1043078591094a 0x10f42a185b115ca)) (q (w 0x1a2c63582730382 0x58431681090bde 0x350a0c8c2f9006a 0x644506835d19da) (w 0xadc2d88ae50082 0x10f42a184a50c52 0x704084826504e6 0x31ac2f7868b0a06))) (q (q (w 0x6ac01a81610c5a 0x28420b0c2f90316 0xcd40b0418b8636 0x6462a3846082c3) (w 0xd601a81610bde 0xdbc3488d1f0d19 0x150a0b0c5ef006a 0x1a342558161087a)) (q (w 0x70401a836f0d22 0x2a5a01ac5ef0212 0x5862568119162e 0x1b341bd85dd0d01) (w 0x7c1f687230da6 0xc020d5c2270806 0x224a0e0c303190e 0xdc08f42658bf6)))) (q (q (q (w 0x66c3af40098012 0x6940084273909e 0x11a40d44011909e 0x6b429b817d035a) (w 0x33ec3ad41a982fa 0x26d40be81a90a76 0x14ec67d8cb08353 0x6e60dc8b48855f)) (q (w 0x16cc0dc8b571179 0xabc67687d08373 0xeac4af41a98352 0x35b46768d31035e) (w 0x6bc67d8d12835f 0xabe6d48964835f 0x24414685830899 0x292c05d8ada8603))) (q (q (w 0x99444a431594d6 0x292c1b38c1a84cb 0x2de41324337862a 0x2b0c60e89371072) (w 0xc5452582cf0916 0x55460e8874859f 0x2a94167435d862a 0x2b6a167c33706ba)) (q (w 0x307441c83378172 0x122c64784fd00c2 0x5445f4881686bb 0x2ab46c281211072) (w 0x1bec2918363111e 0xb3c245807b01e6 0x34460e835d0a06 0x1da411742cf95b6)))))))) (q (q (q (q (q (q (q (w 0x22244488c7f1832 0xb4a117c9571136 0xd045b8435d85d2 0x2ce45318b1486cf) (w 0xe3e4dd8d7c8713 0x36321ccc6ad0f05 0xa84603873305e2 0x299c47e42a1854a)) (q (w 0xbc645d8a8b189a 0xf121d1c6ab1211 0x17dc3f343b1864a 0x240a233c3230fd2) (w 0x11ae2fb8929181a 0x12b61c28abf1195 0x1c44299c79d1459 0x150e52783b08a6b))) (q (q (w 0xf222ccc9e51671 0x13540c645a9937e 0x338442745b1864a 0x12f44fe86688bbb) (w 0x180e4e785528bdf 0x18c60c981730f21 0x1a1e4a881350e81 0xfa2158c2b11201)) (q (w 0x10d41b58af3090a 0x1a26012858f1506 0x18c2361c4290899 0x5ca318c05900a2) (w 0x229a366c05700c2 0x1b32369c8ef0d0e 0x72c69f4729839e 0x1d7e0d388c48e83)))) (q (q (q (w 0xf1a3b4c4130d0d 0x116c31f45658aca 0x40c012802d1506 0xac3448cd7017a) (w 0x335c05e8103005a 0x1fdc091810a8f4b 0xc6c0888a6704f2 0x339c2b08bfd00ce)) (q (w 0x8fc137867110f6 0x183414683a9075e 0x2e9465980130cda 0xac068846f066a) (w 0x13cc27b87a51506 0x9421a80ff089a 0x2a8c66b8103005a 0x2f424a84a907ca))) (q (q (w 0x2041d7825480cf 0x4c33685af03fa 0x2a8c1f2806708be 0xb40128a83092a) (w 0x19e66b80bd0206 0x20624289390c7d 0x940168a8300ce 0x19e66b80bd0206)) (q (w 0x202085c8ed1269 0x40c012802d1506 0xc02040ccd7017a 0x1a2c2ae8013075e) (w 0x30d44df88e284df 0x32cc67385fb17fa 0x278c12a828d051e 0x9e62ae830084ab))))) (q (q (q (q (w 0xc062568385113d 0xac1d7827904a9 0x9bc0098025005a 0x20424a8aa314a6) (w 0x11342798a830056 0x2f40818025005a 0x1e9443d806719ae 0x135458084bc8103)) (q (w 0x9be493890304ab 0x11c4068887b0102 0x940168a830082 0x335c05e81030f4a) (w 0x18fa033ccfb00ce 0xb4541806708be 0x335c05e8103004a 0x20643c895e80cf))) (q (q (w 0xb4015868900cd 0x19e66b80bd0206 0x9e647b85f911e5 0x15640c983858d0e) (w 0x8444a083af161a 0x10a40a7841308e2 0x940688b7f089a 0xac002849307ce)) (q (w 0x40c01680670932 0xf942378cd7017a 0x2f4033849307ce 0x154c26a86aa892b) (w 0x250c4fa874f097a 0x254c46444ad8d8e 0x956256825509ef 0x29e430685c90519)))) (q (q (q (w 0x104c36982550cda 0xebc1d4844d10f6 0x94016802b01a2 0x2060c9808084ab) (w 0x10423882550025 0x129c24a8a8f08b6 0x19c24c8b7f0926 0x95666b80bd0206)) (q (w 0x9401680050d85 0x11342098602895b 0x2042d7c025005a 0x208400983af02ba) (w 0x2a3c12a88231116 0x11c424a845b095a 0x2dfc66b8103000a 0x124c25384a907ce))) (q (q (w 0x12f2040c0bd00ce 0x125626a82558dde 0x12b64a083a9181d 0x69c12a8687198d) (w 0x3444a084ad075e 0x10a4015814f0422 0x104c002849307ce 0x117c012802d089a)) (q (w 0x10407f808103b2 0x18442388cd70206 0x2f40338b7f0932 0x7144d180088c07) (w 0x23bc24a88ba8d13 0x17e4482449591f6 0x12543018caa8d87 0x12a406886110d12)))))) (q (q (q (q (q (w 0xac0a78211094e 0x1424983e70852 0x117c012802d089a 0x126407f808103b2) (w 0x40c020806716fe 0x180e2388cd7017a 0x1a2625e8a070dad 0x17e448f892109aa)) (q (w 0x7144dc85ee8daf 0x23ec24a84d50b26 0x10406886d711e6 0x3314344892e838b) (w 0x34465581c511ee 0x8443018acd0082 0x11c42268429029e 0x84016802b000a))) (q (q (w 0xf9c1f28499004a 0x117c24984a70952 0x19c0408b7f03b2 0x335c05e810301fe) (w 0xb4240897a805b 0x35ec2af8a7a80cf 0x2342ed8cd88103 0x3c40408013017a)) (q (w 0x3fe66b802d0986 0x104c36285091aad 0x1ecc2e9818310ce 0x7e4427884b0022) (w 0x2340f681f703e2 0x34407f80130126 0x3c403380bd08e2 0x7ea049c073005a)))) (q (q (q (w 0x3c405e80931ad2 0x24e466c4093805a 0x204049844d084a 0x130c66b80bd01e2) (w 0x16ba040c02d0902 0xe1458640938a12 0x104c00983af0422 0x940a7844d1272)) (q (w 0x20407e81b70056 0x11c4068848100ce 0xb42618cd7017a 0x1b4c0928be880cf) (w 0x20641918a668103 0x206c40b88310fa6 0x78443c86570102 0x3441d7815d0752))) (q (q (w 0x3f400281b708e2 0x2f424b8a8f0826 0x208444585ae81ff 0x3fc00941c59046) (w 0x3f4012844d14a6 0x12a41f380bd19ae 0x130c0338bad094a 0x7340b940ff805a)) (q (w 0x219c28a883c82e7 0x2d8c0098d55109e 0x7de6aa801283c3 0x1d320f0c1e11096) (w 0x5ca0f0c1e103ee 0x1094226805900a2 0x144008874c80a3 0x294a008c87b12be))))) (q (q (q (q (w 0x3c400881e1151e 0x2f424b80d101fe 0x19c5d684a50952 0x3362008c02d0986) (w 0xdbc3584051951e 0x174c1b685d50826 0x33fc090883d0b9a 0x14443385090cd6)) (q (w 0x28a419d884f1096 0x3c4636874d03e2 0x2f424b847101a2 0x130c0338bad094a) (w 0x24c4414051805a 0x1b4a02cc0d10d0e 0x34402c809396c6 0xea417888a480b3))) (q (q (w 0x22344778013075e 0x11c406881c500b2 0x94226841300ce 0x2f466b805101fa) (w 0x1a2a02cc02d0986 0x23cc07fcad90b86 0x320a0b9c44d0bf2 0x5cc47b41c581fe)) (q (w 0x634368881a82e7 0xebc1d4878d09ee 0x23120f0c0d10026 0x4cc1d28329002a) (w 0x21643f482e5125a 0x20ac44b891111ae 0x1af44e684f103c2 0x1d643a7871112fa)))) (q (q (q (w 0x25220f0c0d10aaa 0x253c22685f901fe 0x5cc226841303c2 0x24c41140ff804a) (w 0x104c02c81c501fe 0x3f4012845f089a 0x335c23880d100a2 0x2eb425280bd092e)) (q (w 0x4401684c300ce 0xe6c0384051827e 0x944d1868f079a 0x64c07e875b0042) (w 0x9cc3768ce08043 0x84078874d109e 0x3c422f87be8043 0x129400880510042))) (q (q (w 0x19c24b84c3175a 0x8605e8cd7005a 0x16640c81a10fb1 0x1d6c4da81a101f5) (w 0x1c41d2805880e3 0x44010845f0eb6 0x166016806700a2 0x4d454f89d109e1)) (q (w 0x2d8c02988a706de 0x16441188ef035a 0x3f4012844d0826 0x1440c9807b0042) (w 0x12a466b80bd08e2 0x130c0338bad094a 0x130c0088c8b005a 0x7c42e94011805a))))))) (q (q (q (q (q (q (w 0x108401281f703da 0x130c05e80111506 0x2b6431f4011805a 0x122c1b58021827e) (w 0xb423f89390022 0x14601684c31b02 0x82029c3af1141 0x441b580510846)) (q (w 0x11fc49c802d0916 0x944194021805a 0x166209844c80a3 0x3642033c0111749) (w 0x1c609f802915e6 0x4424089391461 0x299c4184093805a 0x1a2c43d881b176a))) (q (q (w 0x18241d789b51032 0x2c4c51880e508be 0x129456c85870056 0x24c5d6849706d6) (w 0x2f4068881700ce 0x4401684c319ae 0xc9453340678042 0x24e34388fb1176)) (q (w 0x22cc115862f13cd 0x1a1c45a40938126 0x1a1c44240fb91fa 0x3ec04980ff911a) (w 0x104c1d4868b10f6 0x164430486cb075e 0xdac2c38b1301ca 0x1a1c65c409388be)))) (q (q (q (w 0x104c0d880e597fa 0x24c10f83af0d96 0x24e4c9820508be 0x2045c386870e7d) (w 0x3ee589821e8103 0x344a0b9c02b075e 0x3ec0b980810752 0x113420980610e82)) (q (w 0x3f40498a5300fa 0x11c406889930056 0x2f424b806719ae 0x1294254801106d6) (w 0x8401684c3175a 0x64c3668d128057 0x1b2c1d4841301ca 0x19c23880d10026))) (q (q (w 0x130c5d684a50952 0xb40158ad90042 0x1d5a03ec01106d6 0x2f403e842916a2) (w 0x842618bad07ce 0xdac016802b15b2 0x348a015cb630022 0x1b2c209873f0d0e)) (q (w 0x4c240893908e2 0x4401080d116c6 0xb4261802b00ce 0x25ec67d887a80cf) (w 0x19c016802b0902 0x2f4028875680cf 0x1c400880210986 0xb4015848100ce))))) (q (q (q (q (w 0x9401487568023 0x20ca010c02d017a 0xb4261802119f2 0x11242e940218022) (w 0x2f401281ed03e2 0xcec66c40298042 0xb4008845b017a 0x218c4f58c5e8057)) (q (w 0xdbc5868c0f187a 0x309c500868f011e 0xea4146878d056a 0x2b342b183af0dee) (w 0xaf450b8c3c80a3 0x23c0bc836f161a 0x15641d481dd0f1a 0x14411f824700de))) (q (q (w 0x8c22d845d159a 0x120425384a908aa 0x92a028c3af02b6 0xad411b834b0ce2) (w 0x2b642e483a9051a 0xebc0ae80510b1a 0x117421a844d1506 0x4c0ad84a708b6)) (q (w 0x84014802b01e2 0x335c05e80d1027e 0x86008802d0986 0x18c43c887290899) (w 0x28c41d780e48053 0x1564088867118ea 0x129c12f836b0052 0x116c01184810952)))) (q (q (q (w 0x104c22a845d02b6 0x4c6aa86cb19f2 0x44010800501fa 0x34466b802d0986) (w 0x12ea008c0bd08e2 0x42010c555140e 0x36443f401199da 0xa631686288047)) (q (w 0x3472015c9451611 0x1842016c19901c6 0x38c65740518a06 0x4459d4067919a) (w 0xedc40e406f8df6 0x1f61a98b7680e3 0x2061918c5f0d0a 0x69c5a683530789))) (q (q (w 0x2ddc3fe872b11a2 0x22dc04087dd005a 0xc9460388da811f 0x25f42bb808f0636) (w 0x38c35c873b0e22 0x24e14780ec811f 0x39619283c90762 0xdbc29f80630255)) (q (w 0x183c20c82e10b22 0xf7454940638bc2 0x23c46640ed87b6 0xea402988b700de) (w 0xf6c1ec869c811f 0x23e047886e81f7 0x23c40e83b710dd 0x3f62458ca0811f)))))) (q (q (q (q (q (w 0x2cf44508981119d 0x5fc0398121075e 0x38c1ed83d70b56 0x29c407589388223) (w 0x228407d88cf0842 0x234209fc81d075e 0x2243de81a508b6 0x25f450f8111027e)) (q (w 0x38c657873b0e6a 0x233404783b7103a 0xf645db86868223 0x2fa209fc81d07b6) (w 0x57628184c901a2 0x25dc46888770242 0x207422f845b155a 0x5ce1d488b70916))) (q (q (w 0x24e443b8481027d 0x5cc467845f08b6 0xebc45083a9116e 0x1c2088c111076e) (w 0x4846c740fb81f6 0x4fe2108a3b0ba6 0x2e0422b80fb119e 0x3b43c287830d5e)) (q (w 0x158c1d788a1057a 0x446437808f0222 0x23520b9c6430ce1 0x23c46981110bf6) (w 0x10840798a94811f 0x19c03840f38916 0x17e4469407190de 0x2ab2088c08f11ae)))) (q (q (q (w 0x19a0ccccf10922 0x233c26780fb1442 0x3ea0d6caad0176 0x19c4678735143e) (w 0x19e437848f0922 0x207403381ad0c55 0x2d743828cf1076e 0x21bc076855f108a)) (q (w 0x17dc46a87830222 0x21bc029808f11ae 0x14c2a2807080a7 0x2222029c11100de) (w 0x14e43780530766 0x452033c4850ed5 0xf94558862308b6 0x85c00940718abe))) (q (q (w 0x1daa076c14f011f 0x116c12580fb8912 0x44611a81eb02b6 0x2c51f80710925) (w 0x25740a783af0222 0x1bc076855f14f6 0x111c18c407199ae 0x93c0c340ed80e2)) (q (w 0x191c57a848903da 0x3b41fc83f107d2 0x31e2088c0710bce 0x4442a38bc507e2) (w 0x111c5e2411180e2 0x116c18b407180e2 0x1c42e3811107ce 0x24fc038411581da))))) (q (q (q (q (w 0x118418b4187822a 0x1c42e3811107c6 0x1c60c3811501da 0x232a076c5a513d9) (w 0x25c446288c31566 0x5fa088c3570786 0x25540c04115972a 0x6242108cfc830f)) (q (w 0x13fc3d081568313 0x6c62108ab8835b 0x1322055c4830155 0x2bdc0bf41c594be) (w 0x1eec0ce881a83bb 0x7720f0c7ad0fb6 0x16a42a941f7826a 0x189a0ddc1bb03f7))) (q (q (w 0x157c5f3421f94d2 0x24b45fc88ae846b 0x8de49788c5112e 0x4a123c86b1981) (w 0x157c1238b4b049e 0x86c0fe82528497 0x18ac5be82c9050e 0x123c5d482cd1842)) (q (w 0x2d2c11a824b03da 0x2bd210dc55f048e 0x9fa069c0d30c92 0xbfc4024235873e) (w 0x91e4808921104e 0x2f62125c4d70aa9 0x2d52129c51d06fa 0x24142598da71016)))) (q (q (q (w 0x9fe2b288c484e7 0x462166c40b1791 0x3240e78d170472 0x84e2d382128473) (w 0x237c0c086f30d01 0xbc6497882b1a72 0x58c17184330ed9 0x1afc46f885905e2)) (q (w 0x2bfc11486c51412 0x1c1c42e8809125e 0xeec41581811286 0x1c1c42e82f104ce) (w 0x20ac1dd81811286 0x9ac351876e85e3 0x2b400b842f0092 0x197c27781630d02))) (q (q (w 0x273435f8a0902fe 0x144c38387091286 0x35bc3e440ad80a6 0x32b40cd8197120a) (w 0x225a0b1c8091056 0x352c31f426b99ae 0x23146ba838a862f 0x2d3426488e68677)) (q (w 0x34e44e587010d92 0x2e409083a9118a 0x20240a6882b0182 0x54c45782bd0286) (w 0x2d34473434b912e 0xd6c0398aee86a7 0x174c2e5823f1522 0x10844bb81630a52))))))))) (q (q (q (q (q (q (q (q (w 0x304090863f19b6 0xaf40a6882b0286 0x335c44b8153115e 0x2f0c3e441638ac6) (w 0x32b40cd8197120a 0x177a0cbc8091056 0x77436286bf1412 0x239c0718b4d0337)) (q (w 0x24bc3e48ad706fa 0x2e4090852508ba 0x20240a988af1056 0x25dc2818cd7112e) (w 0x58c0cb863f0182 0x24121b6c14d0286 0xcdc4734385938a 0x140c1b68385169a))) (q (q (w 0x58c0cb863f12ee 0x3040908cd7112e 0x58e0a1814d1056 0x24b44628d750761) (w 0x50c0a98cbf0752 0xd621b6c3b3112e 0x24bc1be867d0b76 0x1bf4504870706da)) (q (w 0x225c5a686c51286 0x18a41d988e70c5a 0x33c4491877b062e 0x30405f80b90242) (w 0x54c457814d1056 0x54e0b181431012 0x54c00983b30695 0x5360a68143032e)))) (q (q (q (w 0xf1c1e282290be1 0x20aa0a9c7110d5e 0x149c482416399da 0x8a641581970342) (w 0x18a4255804507d1 0x13f45618adb0176 0x1dea022c491029a 0x2044628aad0752)) (q (w 0x1d642bb897d0e22 0x1fa4651855102c6 0x12440a684fd0a06 0x225c02288e7115e) (w 0x241428189c48103 0xd1c61888c4862f 0xc5c27e434b8636 0xd2a18bc491029a))) (q (q (w 0x24bc01d811f0e22 0x14bc06481cb0eb2 0x2d345ad85530df2 0x20ac4578503062e) (w 0x13f402288e7120a 0x339218bc491029a 0x169461788c506ee 0x1be42978d9b125e)) (q (w 0x2d6c388897d1412 0x154c5f487590ea2 0x22bc281891110b2 0x2ab431f80531056) (w 0x20ac07183170f92 0x13f4482808119da 0x1144738491029a 0x2d943144081912e))))) (q (q (q (q (w 0x231c36282b71412 0xc5e1be80e31612 0x1c441d583b704fd 0x1674316867f0f52) (w 0xdf418b882b08d2 0x36a42918809125e 0x13f428180810a4e 0x239c4578491029a)) (q (w 0x282a040c897008a 0x69c3e488c50076 0x1fa448280c9034a 0x65c114852f0a4e) (w 0x2040c98ced1056 0x206248814d09fa 0x47c05d89990c51 0xec06481d109ce))) (q (q (w 0xf54153801283a3 0x19a42be81aa84ff 0x28244ab8023097e 0x18dc31c857713f6) (w 0x1d643a787510ea6 0x8a419488f91472 0x38c281891110b2 0x2e82011c0531056)) (q (w 0x1adc25f8077076a 0x25f44fd8a47169a 0x154c3ac874f155a 0x1fa40e887c9034a) (w 0x14bc49783ff0046 0x140c42c86f90a56 0x22bc248814d09fa 0x239c41580e3125a)))) (q (q (q (w 0x14c0228cc5120a 0x7464b488f88357 0x6ac40481971612 0x53427e8503120a) (w 0x38c49688af0922 0x6ae02288e71056 0x20240cb8317125d 0x22bc28185271b52)) (q (w 0x1be449742299056 0x69c2a18d7506ee 0x8a448281ab118a 0x53427e85031056) (w 0x11447388af0922 0x1be46ba4045925a 0x225c46282370a86 0x24b447c87590e22))) (q (q (w 0x20467680448357 0x1165b18cd7112e 0x2065bb896d0ccd 0x8a64048197118d) (w 0x5340618aad0c7d 0x1be41ca8d74854f 0x1fa40e68118862f 0x2414662892d0046)) (q (w 0x239c29785270392 0x8a6114882a8047 0x241446281a70355 0x14bc29380230392) (w 0x13f428188af0452 0x335c44b882b01c6 0x2efc08a402391ce 0xc5c1578b5b118a)))))) (q (q (q (q (q (w 0x24bc37c8441072a 0xedc41580e30046 0xd7416982e70026 0xadc1538cd7112e) (w 0x1c0058a29016a 0x30c0a68aad06d6 0x8e4d088e7008a 0x241205ac3ef098d)) (q (w 0x46a0d5c15b0aa6 0x2bec139831b081e 0x241404487c9034a 0x13cc297852715d6) (w 0x8a617c83b71056 0x15e4102858b1235 0x186c18387650ab6 0xfac3bf86a90236))) (q (q (w 0x1adc2d586c50d8e 0x97c482427381c6 0x9cc12fcaa1034a 0x2dc2388045000e) (w 0xedc415848d11ce 0x202a139c7c9017a 0x1fa40ce8b3102b6 0x97c57d42a791ce)) (q (w 0x1f2415382730636 0x20ac071848708e2 0x97e24688e7076e 0x1adc4a1874f0355) (w 0x97c2818229032e 0x20ac24688e7016e 0x121c4bd80bd076e 0x13cc5754229829a)))) (q (q (q (w 0x27c42068aa684bf 0xfa41ff83f107da 0x1c8c12f84ff0836 0x1a6c1b5863f148e) (w 0x1cc03b8075167a 0x2944bd87c90452 0x121c238804510b2 0x5341db882b01c6)) (q (w 0x349c029848d11ce 0x97e1d788ae8453 0x8a41d98897057a 0xd42114c013008a) (w 0x18fc5df81c90a5e 0x1bfc3548273987a 0x5341148aad06d6 0x34402288af05f2))) (q (q (w 0xdac3788272854f 0xbe40a68229155a 0x9ce0688045115e 0xddc2dd86b50d01) (w 0x248c37c892f118a 0x9cc50488af155a 0x11415e82a706aa 0x1be449788c506ee)) (q (w 0x9ce457814d0452 0xa9e06a819f14cd 0x11401182ed05a5 0xa9e19182a68047) (w 0x9cc06280c90fd2 0x20ac4578045118a 0x24bc17c802319da 0xea40a682290df2))))) (q (q (q (q (w 0x1b241a940238026 0x272c31f870100de 0x65c5ad83a9118a 0x33b441580231012) (w 0x5341148aad057a 0x9ac00988af008a 0x11607484c88047 0x8e00983af0045)) (q (w 0x69c062ccfb1189 0x2f744e989ca829b 0xd0c19e8ae6832f 0x9ce69a88128453) (w 0xabe3bd80711281 0xb9e28489c11861 0x239c176c0e915ad 0xec44a286b6862f))) (q (q (w 0xd461d482ae8697 0x22bc17283770715 0xd761d6815a86a7 0xd4c1c5892f06de) (w 0x335c44b8b6305ca 0x73c0ea87e9118a 0x33b441580231226 0xdf63bf854086db)) (q (w 0x140c67f8cfb1541 0x23dc1b684751816 0x22bc66b889701c6 0x8c676882b16c6) (w 0xf21c2c1cf0ab2 0x3a468b8239081e 0x73c605838511ce 0xb9454c4007800e)))) (q (q (q (w 0xc8c5b181cf915e 0x64c3f481d5118a 0x225c003833f1226 0x33b4415836d19ae) (w 0x1af400a40078046 0x1cec03a871112fa 0x16e029804d00b6 0x22bc1d48985153d)) (q (w 0x20ac00388eb075e 0x1b1437e802319da 0x8c00388eb02fe 0x7560098ced1056) (w 0x1c0ea8d390189 0x56405540c599da 0x12c432983af05a6 0x277c0ad84830196))) (q (q (w 0x34417c80230026 0x31407188e7067e 0x2ae0038ced1056 0x144c15e83910f25) (w 0x34447b892f04be 0x4c05580e311ce 0x31401180071012 0x9ac055cced1056)) (q (w 0x1c1c36086a0818b 0x4544a182dd0702 0x38c522802d1656 0x184466b8897177e) (w 0x23dc4888859014a 0x20ac00388eb1012 0x64c062802319da 0x56a065c8c50ab2))))))) (q (q (q (q (q (q (w 0xc6c5df815982e6 0x64c44b80e3022a 0x4c1d988c50ab2 0x76c46280cb11be) (w 0xc5c0ec85590f92 0x33b4415800711d6 0x1b12065c0c50046 0xecc5df41d5847a)) (q (w 0x248c11e870915fe 0x231446f892f1012 0xbc4056823683b3 0x7642da83b316c6) (w 0x23dc42c892f11be 0x231441588eb1012 0x140c15789df0cf2 0x33b406280cb0046))) (q (q (w 0x38c08a40ad800e 0x19c444b831b0197 0x190c0ad41d9969e 0x76e47588df03b2) (w 0x76400983af1ae9 0x23ac05681db0c82 0x31418b88c50cf2 0x8c676882b000e)) (q (w 0xebc19d40ad99f6 0x23ac15783b3112e 0x20ac05683510fd2 0x33b400380c50046) (w 0x225c5df80ca800f 0x184449740ad918a 0x2fa447b85030a12 0x31647380e3120a)))) (q (q (q (w 0x1c4828023029a 0x33b44158cd7112e 0x32401c811e8197 0xe6c2d0414d839a) (w 0x154443e8503125e 0x6945a689430e9e 0x76640a88090f92 0x192c03680b90231)) (q (w 0x2b9c16482f70c92 0x3240ec814d001e 0x331440a8809039a 0x23dc00389050196) (w 0x239c66b88970046 0x31da036cced1056 0xe5c08c83d50172 0x20240e680c900da))) (q (q (w 0x24140658cc5102a 0x225c01188f7000e 0x33b441588e719ae 0x5360718b3280db) (w 0x766255853f0cb5 0x30408b86290076 0x5ec0b880b9017e 0x5340d287c900d6)) (q (w 0xd0c19e8229001e 0x202406481cd00da 0x24140658cc5102a 0x225c01188f7000e) (w 0x33b441588e719ae 0x23140d3814c801f 0x6840a6403b912e 0x331401d800f0fd2))))) (q (q (q (q (w 0x33b441588e70196 0x335c44b8007120a 0x2ccc2478bb6801f 0x33b44158007120a) (w 0x2edc0bf406d801e 0x1fa4176800e8183 0x2414676882b0342 0x253a036c06d000e)) (q (w 0x123c003806d008a 0x684231406d801e 0x3a44d587e9125e 0x23dc26480d10176) (w 0x1c4828ced1056 0x1b4011800f091e 0xe0298002801f 0x1a92036c0530d45))) (q (q (w 0x14c38c40bb80a6 0x5c602983e08197 0x1c7a0e6c0530e39 0x14c34c41db80a6) (w 0x8de029869a8453 0x9a11cc053086d 0x14c1da402780a6 0x9ae029859484bf)) (q (w 0x2b72157c053172d 0x14c07c42dd80a6 0xbb60298ad081f3 0x2ba140c0530501) (w 0x14c09b40af80a6 0x560298014826f 0x1e2178c0530e85 0x14c6cd407980a6)))) (q (q (q (w 0xc5e029871485ef 0x18a2029c0531735 0xcee316875917d6 0x137a1a8c08d0eb9) (w 0x5f4092434f869e 0x16e0ce805a824b 0x1e420cec31b0791 0x1a421b6c87b1a6e)) (q (w 0x11fc5488a9d12fe 0xebc49e8a951406 0x335c02f83a9028e 0x23400284231576) (w 0xac40ae8a2e8703 0x2e9449c845b08fe 0x4842b1832b1746 0x2aec02f83a90cf2))) (q (q (w 0x51c0a8808d0846 0x17d4305828c870b 0xb440ff8201043a 0xd8c2a485d11a2a) (w 0x323c18a8523087a 0x17c0a38381070a 0xebc49e800b000a 0x335c04684231576)) (q (w 0x806046842315d6 0x312410ec24d13f1 0x29bc08a43819806 0x2b46d185f701c6) (w 0x35746d143859b5e 0xe46338831b1a46 0xc3c1808a31070a 0x113c27c84851546)))))) (q (q (q (q (q (w 0x2c22d852302b6 0x80466b8041127a 0x5540908423011a 0x51c0a883a90cf2) (w 0x1045518390870b 0x368c15e81108723 0xc6c146828f1a46 0x12ac4b58671005e)) (q (w 0x2c1c88a2f0a06 0x51c180805f0242 0x12145c9402f82aa 0x4440178a308223) (w 0x17dc44a402f82a2 0x38c4fb8b4c8723 0x11c45188da3072b 0xbc1f4843d09f2))) (q (q (w 0x10436583eb127a 0x2341008a7119ae 0x19e40908423000a 0xbe1d4814702a2) (w 0x4446148c1709f1 0x29c4365802f1272 0x108c002808d0402 0x10fc1b28c54805f)) (q (w 0xbc50180a70672 0x804211808d127a 0x872017c3a902a2 0xf41c040a78782) (w 0x28c41d081fd069a 0x2a444bd8a9d0d22 0x4460208103127a 0x44608883e71885)))) (q (q (q (w 0x840fec9f91045 0xbbc08c83c1049a 0x129c254868f1402 0x44422f893903be) (w 0x24f454a8a0308e2 0x108c04686cb07d6 0x2c08181550242 0x5441d48679000a)) (q (w 0x1040178385028e 0x2972010ccd70402 0x1fc453688230a3a 0x4465da881b1062) (w 0x12a467b8b170231 0x1042428111014e 0x2cd444740a783be 0x5841e0824d1606))) (q (q (w 0x77c0538a2f0a06 0xfac49e845f1272 0x484211808d0d96 0x19e4002800b0206) (w 0x104017838502a2 0x841808cd70402 0x29e1d48155028e 0x20a2088cb0303f9)) (q (w 0x17dc53788c3022a 0x1040888a05198a 0x2ed453a882e82c3 0x2b4071839083bf) (w 0x586020816103be 0x1fdc44e85d7111d 0x9ba0efc895110a 0x2b40ef80e30bee))))) (q (q (q (q (w 0x13e42388a310602 0xc0405381610a06 0xfac1c2802f0042 0x80402084230d96) (w 0x19e40aa812119ae 0x860a381510752 0x4641e0824d0221 0xbbc15a845d0142)) (q (w 0x280c3478a010952 0x9dc33685f5152a 0x2a44146818f0c16 0xc642bf871b087e) (w 0x19e4010832b0ba2 0x1b2c1f5893d0752 0x108c0468a710082 0x5540a3805f0242))) (q (q (w 0x1400581510206 0x368a002c20119ae 0x2baa010ca3101c6 0x16211808d000a) (w 0x1ada017c553111d 0x14009408d938a 0x1464c8c94800b 0x2863d0800503e2)) (q (w 0xc9433386130605 0x1fbc42f87e0814f 0x51e4d38c348223 0x67c4828c0b0fd1) (w 0x20ac69c8aa1034e 0x16b41f44151918a 0x5563f9864d15ce 0x47406480370eb9)))) (q (q (q (w 0x1b7a0b0c1cb0232 0x2a7c1ad837106e6 0xaf40c086c50dfa 0x3de07b83c6833f) (w 0x77e19180d5039d 0x1a1c37e85c106b5 0x2d3423a81fd8d8a 0x248c037804101c6)) (q (w 0x137a100c2bd05f2 0x1b3c10ec0d11676 0xb9445782bd039e 0x9be02386de849b) (w 0x8fc3ff81550ce1 0x5820aac563170a 0x1c04364817f01a2 0x24bc422815506b6))) (q (q (w 0x22bc15e83771aea 0x77c3f4856305ca 0xeec17c8bbf0636 0xfc241875c84ef) (w 0x1e422984c907d2 0x34406d8bf706c2 0x2d340bf801709be 0x2a7c38086c90302)) (q (w 0xb94457885904ee 0x2cec48d8a47012e 0x2d3426f82910f92 0x1c1c1e2817f01a2) (w 0x1c04364801312e2 0xb9445780f7153e 0x9de03a80f8812f 0xc7404b869f0dca)))))))) (q (q (q (q (q (q (w 0x6040bf83c50642 0x1c044b886c90e0e 0x21644888a9f01ee 0x1f2204bc2e5115e) (w 0x3e401f807502c2 0x21640c0817f01a2 0x1fa40aa8940807f 0x1dfc1ad82c50ade)) (q (w 0x1a7c01f86c50dfa 0xc6c1908bbf064a 0xaf417c88591222 0xdc40ef87e905ca) (w 0x24bc1dd8d7506e6 0x22bc2da809706ee 0xdec1348680807f 0x12f4619855082ab))) (q (q (w 0x1c1c38789fb137a 0xad636d86f482c3 0x346a177c2290d3d 0x4c082854b076e) (w 0x152c67d81b4820b 0x2c5423a83108657 0x20aa188c55b0abe 0x15346cb434d8ebe)) (q (w 0x156c58a87390f06 0x3c430f84750b1e 0xaf4680841301a2 0x1ec541844d0062) (w 0x335c1fc8037042e 0x198c2a581050b66 0xcac00983af1032 0x12d4043438199da)))) (q (q (q (w 0x2c543c185451702 0x484593855b0622 0x3404032861f00f6 0x10941f583f50766) (w 0x35541278069000a 0xebc40c83810e9a 0x33b400981b30cc6 0xc442e943818656)) (q (w 0x3404032814b113e 0x1a4002842501c6 0xfd4670861f049e 0x6cc19583eb07f2) (w 0x187a032c1a719da 0x3c42ad82bd04c2 0x53c018858f113e 0x340401b8217075e))) (q (q (w 0x1946aa8a8319c2 0xe040d3857300f6 0x16d42a581050b66 0x20c676832b0026) (w 0x69c40c40318656 0x69c4654065913e 0xe7404f40699062 0x47a041c1b30546)) (q (w 0x64c00680390466 0x6cc6208cd5019e 0x191c2e2868a813f 0x3c615b82bd1562) (w 0x2b645d886150c3d 0x15142fc8cdf17c2 0xd5459e87011a02 0x113405183eb02da))))) (q (q (q (q (w 0x160c1b780391562 0x1a2c34787df0b8a 0x2242a581930f46 0x8fc0d98c4119aa) (w 0xedc03280f1050e 0x3c61d9807b075e 0x31b418d81670c3d 0xe408b811f01a2)) (q (w 0x63c3298d010fbe 0x33c0c9862d0c8e 0x1892082c1b319aa 0x171408780c305a6) (w 0x4143d1868b01e2 0x1941d9807b049e 0xedc0d98c41075e 0xa345f6809e8187))) (q (q (w 0x14fc06780830186 0x54466a81b312f6 0x116422f8089076e 0x27e66b807a8107) (w 0x922061cc1304e1 0x142439b40f18a96 0xd644e88d78820b 0x52e1338152822f)) (q (w 0x21ca0b3c24f10e1 0x2caa0b6c5030d22 0xaf419481b381aa 0x2a7c4d283b08467) (w 0xe7429f85ec849f 0x22ec09a889e84cf 0xa7c14e887a85a7 0xa7e06783e8853b)))) (q (q (q (w 0x53a1c0c48d1951 0xa74009414f8986 0xe162478dbc853b 0xe462768acf14e5) (w 0x229a1cdccdf1201 0x50c27d406580ca 0x1a448543a1891a 0x149c0c9855880d3)) (q (w 0x2ae055875c874b 0xd32112c2250665 0x33ec037839b0bf2 0x117c037839b0d86) (w 0xcce6768cfb10f6 0x11740f0810d0f21 0x33b467d83330753 0xebe00884c48667))) (q (q (w 0x2ed2151c2a30025 0x31421dac85b0346 0x47a1dbc54b19da 0x342c08143bb8192) (w 0x28c1dd811d004a 0xab401c8333074e 0xe5c1c98c450686 0x47a012c193076e)) (q (w 0xd0c01c802502de 0x64c1c98397188a 0xcf413f4025876e 0x75c0c9806b188a) (w 0x40a01cc3b7004a 0xe9c00481191642 0x31140668cdd1896 0x75c19981931896)))))) (q (q (q (q (q (w 0x2601c83b7004a 0x15840718c3d0c51 0x4f40a28829115a 0x2e9a035c31b112a) (w 0x1ac3ba8037128e 0x15dc4ab86670c5a 0x13d42a787590ea6 0x64c66e817b0a06)) (q (w 0x135418d8039074e 0xccc30f8347124e 0x2419e8c450552 0x36dc1db802503ae) (w 0x18a427381d88013 0xc6c1a3833d14c2 0x13d428183a7112a 0x38c08c8cdd0242))) (q (q (w 0x2fc05c882911ea 0x3374456813b0286 0x2406481410166 0x187c0c980250072) (w 0xedc1d388950666 0x961d588288013 0xedc00487e70342 0x1f1c0d280248013)) (q (w 0x3692004c3b70012 0x261db80090756 0xc1c47c83790449 0x1aa43a78a9f02aa) (w 0x1b1c4a186fd1412 0x38c5a686cf0d8a 0xbc42aa4025857a 0x6418340398a32)))) (q (q (q (w 0x38c4a189e50d6e 0x154419d8a3880d7 0x12341fb87748147 0x2ce00284c9099a) (w 0x336347836f0761 0x258c3ac862d0e22 0xad461e411d8aaa 0x2408e413b8012)) (q (w 0x258a09eccfb1186 0x140c09e89290c5e 0xaf4183413d8012 0x5161d9807e8283) (w 0x35f20aac5a51405 0x4a0b7c98118a6 0x15e412e417b8f16 0x7343b041a1872a))) (q (q (w 0x75e02688fa834b 0x1c444be86bd0029 0x92c59987590262 0x896592804c83b3) (w 0x2cca125cd8910f9 0xec108427f826a 0x9c5cc80868553 0x27ec28484750c5e)) (q (w 0x21e43e874f14ae 0x1aa44fa80a70979 0x41445a40a792ae 0x142467f4105914a) (w 0x4cc00a42ad88ea 0x25f435e832315d2 0x227c41d88a90e22 0x134639873b110a))))) (q (q (q (q (w 0x1c1c00a404d81ae 0x279409886bb0d92 0xaf461e8b2b0dea 0x22ec44688a50646) (w 0x35c026884911e2 0x13608288a6802b 0x33ca06bc95b11dd 0xad661e8105877a)) (q (w 0x97a19dc121160d 0x30d407b870700d6 0xcf61bb82bd0bfa 0x2aba1a1ccc70099) (w 0x20dc01380870a06 0xd1e26a85b5111a 0x75e4fa80a703ad 0x4d448a83170cd5))) (q (q (w 0x135426980e308ea 0xd3e1a78a0517de 0x19aa1a3c3471135 0xad461a43938a06) (w 0xad638885770d5e 0x5021cbc75516e9 0xddc41f414181c6 0x1354317808717ae)) (q (w 0x13546678cc4810f 0x2ed40c6882a874f 0x1b121d5c81b105e 0x38c63943b7951a) (w 0x247c2fd89268777 0x38c2fd8894877b 0x22b21e1cba5190a 0x23d444a88c31306)))) (w 0x79b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1794187),(3,131956496031856),(4,128649974784033),(6,98967590600871),(7,1080944732324888602),(8,1728663),(9,174),(10,36225357568351563639451569706118668313),(14,309521584070535900715876286496),(16,8855491097759551512599),(17,131956093378672),(18,93546610447365407402543579115395911905928722279251992),(19,19109802627395240610011181250072821792),(20,115460667252850),(21,11843075425293813653526),(22,26296534919090934823247901),(23,12987516734269787914272),(24,8671010151720326799393),(26,139104395567159),(28,1010265462141132823407740248096),(29,4868253728861743787808588166324250),(31,326710122738502948880034163708071736770591),(32,14362787926),(33,69288159443515199456957103638206169105),(34,118211594100883),(37,6368939089060312379133258705018920),(38,41875225666774144392830268248814780438),(40,139104931954781),(41,255045873415242229076319330314),(44,13288718411),(45,1282428976984032725543442498211747406125645841),(46,8670956108524597166144),(49,5132046387853694033956232042569760),(50,8265006138415519318049),(51,1121520566727778418),(52,9298167925029865488417),(53,124824800856404757194203143),(54,1823976541990764550),(55,1892567),(56,1058472921126355058),(60,1254459670602641915910),(61,12214255649),(62,767549120744280908782603853851),(63,1040431580085157911),(64,299616551602849651702133833759),(65,76473228925127284243570721),(66,123707273224246),(67,31904007499654687444016952791397785632),(69,34760011924705551143452694),(70,29319845718407726342856718),(71,15503515783),(73,1139543212646965297),(74,131956831862838),(75,39881261899389527615105454636196429855),(76,27808651491857247890653213),(77,1135044011469906035),(78,1139547609687883890),(79,442401),(80,1058466873409618054),(81,285857295099459439154265002365190611927062),(83,1042382087327481035551121268758),(84,7870367244415686452791706793541649),(85,72543850833281343355224119),(86,41210936123061253803760776063729524762),(87,34456525915544701768908806),(89,1053962723757572202),(90,968389382095708307),(93,1841990940500246534),(96,10552505999532616835098),(97,1058456975187476648),(98,338961118836927814842548535442753462722586),(99,13651113095330942828587),(101,1787984033285242952),(102,792358098703735967643838373920),(105,9150643533480057020530),(107,8265123232001669980187),(114,792358098593123057195991621664),(115,940931148534666677368243314720),(117,581898015011903361951812608114),(118,75264155572101810371231896),(119,1445724207648178236),(120,1085473073916551201),(121,1139539913039601778),(122,139104932528309),(123,284745856294081232413839851546),(124,14351814606019314769930),(125,1121520566324584562),(126,8892389109851388878962),(127,4422025862299828705672540457263126),(128,9335020892325443477618),(130,6368961373795884011951493940174897),(131,8892344040315849678878),(132,1139543211574140983),(133,9298276029016866521177),(134,15100780697),(135,9335151500564605853842),(136,6369300603218489616740098515394584),(137,41210611604508806885528399841291878432),(138,19647258430245742634549270),(139,284754017687187867269845041178),(142,5131994359914743292624947472949280),(146,981886983817388059),(149,36574286156377732552253472),(155,14942272559708702466054),(156,9187500967539676381337),(157,4746368605503639801154062942396438),(158,4746383463504526401794694638403639),(159,94909347827396959434924082),(160,93695994163116321102151711),(162,1040427731794460695),(163,309504657079788835163043348512),(164,309514329630174497402702397472),(165,589388003217035608222901295356299104829472),(166,29319698144455136666443802),(167,71032915266511447329529970),(168,1080969474289303585),(169,71946777714161043026866710741162213408),(170,9335174025712856965339),(172,136904298659954),(173,1843412),(174,66801084579469207219200026),(175,986399382491603098),(176,794823699591872109683300106262),(177,16107044894),(178,76473561115163589048770715),(179,1062978719373975691),(180,1139543211574141042),(182,71334888480496226650529822),(183,2535600816705940878207542775513119),(184,1805998431794724936),(185,136903493353586),(187,626446022704158281875865084041),(189,136904701427881),(195,19647110820264355939172366),(196,1135039063265132763),(197,139104931954745),(198,36574175444400737622622240),(199,134705946779861),(200,1139543212715417714),(202,8597223194668955943054),(203,29318849468124207614500886),(204,1058472920723120242),(205,3200327095783662961285102984577254770002280465),(206,1441253589946597408),(207,1282437145255753758576046882964208399417458698),(208,1282437145754741668977888429077720854991986714),(210,1598832848935682120),(212,139103053217825),(213,12987588808357842747424),(214,66499000662538279307149450),(215,1139532212364083233),(216,1058466323384975474),(217,16926990841650492131721241),(218,123158188392481),(219,1008893188151312417),(220,1008911880117485601),(221,3579082717203257491473),(222,579393721486876025016562384936),(223,75264524664630714949877933),(224,93702598165047054264844328),(225,10552235715936553009183),(226,986406529585971350),(227,623996742056143391110653870194),(228,136904701657289),(230,1824012830304206920),(231,39881261899389527615064919489227513878),(232,10588976087196683132960),(234,86745039725303814443991066),(235,8539508527287539113596986302324758),(236,1115169304108169165420240829376090429590806550),(237,1837523629186318408),(238,18136064199188913963876374),(239,39881261899389527615105451885873848345),(240,864778000075456545),(244,72846451587902580582596758),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,27505276271257128777539606),(252,95117554827398),(253,3579082717203257491488),(254,47688224791941319975341748846529298454),(256,326709956848499012219974087259701291245594),(257,194620672491619),(261,1324114368224616454),(262,129207314751630),(264,131951999467550),(265,1121523315238051975),(266,9150422813659485626426),(268,129758144094347),(269,1058472920454709362),(270,127006075961367),(271,113647624244424871515144248),(274,284753715345052498620337020950),(276,1751918947952836614),(277,9150449853955188408377),(279,4694644454641154232316379653527020616353906742),(280,8855446083206707806350),(281,299616248301339463385859964953),(282,76473265746556739791331473),(283,1769933346462318598),(284,14942272545964605792262),(285,74962256302711064495333524),(286,126035128862779262621941786),(290,170159794802573447013674270624883251871770),(291,623991301299312499258460430386),(292,1085490668384796705),(293,309514329630174497402702463008),(294,39881525649963996145275594637578600479),(295,299616248522722925113529073690),(296,1589803657770450970),(297,309521584070576445756839034909),(298,29319698144469982288011286),(299,1053944578930204810),(302,284758249185828961997027688479),(303,15089702383366206349318),(304,284758249185828964745806757919),(305,6491138615640113003696900110884896),(306,128658296979510),(307,1139543210299138205),(308,1414190210337841178),(309,299613227610234533879222730786),(311,32040223802813787805122575),(312,1058470170803470504),(313,284745856257174233466464870422),(315,117570065252510226595323919),(316,131956832157786),(317,1139547609687761010),(318,71636972226331059042861204),(319,29319808829425377574379542),(320,14351832620417824284678),(324,1400975),(333,213862125977699),(334,1008903634921177121),(335,918844285683703957),(336,1121528813869998255),(337,58035080966592741019230241),(339,37783174906860529969782809),(340,39880734546849308383950912892602867738),(341,4543799557759496850596632258363447),(342,2535585955985303265378411156332566),(343,33853944816845430664527916),(344,128658297323616),(346,71947000857817277339220382600986361878),(351,63475320946320323218677814),(352,11289920813158069854226),(353,11806461178465904492561),(354,4125806661722910743014263376384913609589063714),(355,9150296712870456139806),(356,99517816004722),(357,1116992773347090489),(358,1040449724912812182),(359,986406528108871734),(360,837769598330101906),(361,8043645209524696244251),(362,9335174026812368273522),(363,950361788171845811),(366,15053106169082507141192),(367,990463861641951598581708914770),(368,1139543212648112304),(369,114859759342597481028821024),(370,8855419042361449373723),(371,37782510941170765541081120),(374,247605841542286926641138581510),(375,247603725516224686323537100806),(376,15052993577442018517068),(377,8634085150470546735193),(378,139104396075227),(379,963203790936997240536834424849),(383,4612122900030191558685),(384,1135012671697158205),(388,1121528814138777714),(389,1121514519010951282),(390,6490985159134950370192605347315744),(391,9335151511563212128460),(392,4766938253766190357717882698653718),(393,4464634540575601393696),(394,8338914727845095194738),(395,14315123814493904920648),(396,1058472919582457970),(405,9664471073),(408,132504036835392),(409,1761313),(410,16980582641),(411,986406526297202802),(412,76473745650166570851860680),(413,5718927560394475298830),(414,37361029557394780168056576227783341733437218488351),(415,1013393482733314071),(417,343045836467974861322638279214001950031894),(418,1008905284121591904),(419,2765620475870003446369590026058253428591083552),(421,299607786041985620508739362830),(422,8855301933377975492641),(423,4326682165845732437578272700086630968409194527),(424,8855225365589321105520),(425,4868318102953192130084776423186457),(430,1139534413400612978),(431,12618009843415447429145),(432,14429634695),(433,15705358563),(434,1139531116610953331),(435,75262495293066586417733690),(436,37782916774043986778521632),(437,15705333875),(438,8892195421527541555231),(446,126034796857414182844719159),(447,1012672734756945604285275889698),(448,1058466323385000083),(450,1098996516981465202),(451,2398324453952576544793),(452,284755831075917288663650066470),(453,2398346975798534291481),(454,19647221500728248306376718),(455,2535600816705977789725482202652727),(456,309521584070553929409513275418),(457,66796509210442440751923222),(458,26297162157928485549760538),(459,626470506329994801637519245342),(460,203965917265952),(461,8486511185786645037089),(464,8117553798961654112403),(465,9298276029017134923869),(466,123709756252193),(467,614090803521236691977627181143),(468,123707944321057),(469,5030631850959625915637973905571870),(470,1139527816330846322),(471,14430027927),(472,11806461178467179749408),(474,614076294640216609290952581153),(475,3200501320853966764643850474150350518963355670),(477,284753715345052498620269723679),(478,136355147202680),(479,11806479223652350337056),(480,963870386419859479),(481,8634112154476527411223),(485,1139547611365736648),(486,47524647472957889377966116950988480543),(487,12618482751613226860566),(488,9335174027361318961352),(489,139103926231154),(495,127007150432391),(502,1468229558448218118),(515,15532626932808100134920),(520,849264650346164774728439889952),(522,12618482721376321060879),(524,1139543212648005808),(533,103375185313602399407587400),(538,13758939278),(541,123709890822301),(544,9335174029561348718773),(545,1032479775902164654429017956383),(546,623994324093756131316914692244),(562,29319808829428677921341469),(563,8855491081260635725879),(565,623992510224929416717212721184),(569,139103322202272),(573,12470404365078758055954),(574,12470512453668838203410),(578,120410819158130),(580,117112149532786),(581,120410953375858),(584,120410684416114),(590,846853145309220564801958363154),(593,931043344219167655751412285492),(598,16108011584),(603,132506923581645),(604,1540347076943732806),(615,127008023134358),(622,9150296712869919252510),(623,14362820694),(640,76170591763467142023053466),(650,37782510941167465194053654),(656,16711614581),(663,121510733349021),(665,1020159315623764066093530308640),(666,1072180602567601174110311768096),(667,139103322218696),(668,1139547609218121885),(671,139103053611165),(672,111829918476942290041921591),(673,299610809352780439751368302624),(674,3514711),(683,36574286124867380446691360),(686,15906717873),(687,129208120270962),(689,15436898419),(691,1666451723256750181),(692,277330306866150144393750085666),(697,1499200),(699,3547447),(706,129207314751503),(708,2398324453952106733582),(715,990912325082046578),(716,15237528551280588808230),(721,1085494518957334697),(728,36574175444400187866800160),(732,8486367044206531452959),(743,127558852329607),(748,37783396492999085485949016),(749,74962293205176722878677106),(750,67706930159792552986853409),(753,1085496717511073962),(757,819754099772031030),(761,9298244509318241452204),(766,123616834470152191827386402),(771,75264524669136513130922184),(776,139104932823154),(780,139104060121269),(782,9335137998562219237521),(783,14362001441),(784,859166961513258265664530341919),(788,134154512908402),(789,124258908258418),(793,224307486441571),(794,1139547609620979900),(797,13724918087124272185396),(798,905311496300576916),(799,16108044518),(800,139104933027954),(801,136905641074802),(802,616562451916671906465533198450),(803,139104664330354),(804,139104664068210),(810,9150688572223633391731),(811,1135030266030686301),(812,76171514195260713998024819),(817,1058472916629209118),(821,27808651527870649867649046),(823,1121530463137374361),(827,8043744285425212391538),(828,105563720744993),(833,139103321694361),(841,29319808829438023770046493),(842,9150404801458388541468),(843,9003002017000365203609),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(851,15089887040847405711394),(852,3449143),(853,9298276025712023183453),(854,235851754471456),(855,3547451),(856,37782916774058281973399612),(857,136904701190297),(859,10551929453568162258958),(864,11806208971389213605905),(868,3514655),(871,26296202859679909463449626),(874,217710819360870),(876,3186983),(879,32040223802813787805122570),(881,118211057410183),(882,277328793864097631546246447120),(883,517286689366230118061172669833153459150879),(884,282280554095039643588122443794),(892,1139531116342124698),(894,3416379),(897,15237960912789815353375),(902,12214255646),(904,3547457),(905,3187043),(907,215511796105318),(912,3219811),(915,3252579),(917,132506251927705),(918,3187027),(919,3318099),(921,136905574195431),(926,1121528813870096557),(927,131957100593242),(930,14228717713),(931,118211795427475),(934,711649014735487006),(939,1053968766440915078),(941,1008911880251703329),(942,1080944184179867760),(947,1646737),(948,61356343022191452939870230),(950,277331515939561726010775109666),(952,1058466323385147527),(953,1116972981198831736),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(957,16108044462),(958,104576695600647841765384221),(959,3416435),(960,3449203),(963,1085487920276807834),(966,1116998272919207993),(968,864778000343892001),(969,37782326473739374294351901),(972,126035128903319903525101618),(973,127008022683795),(975,29319845736432572427624479),(977,1139544860908757149),(981,37783211921946417352228890),(982,711652313672458273),(983,12765561280206010277919),(985,9335173996571838972018),(986,27808651527870649867649038),(991,9298240006262598221958),(997,309520072249192106574746091552),(1002,277331515939561726011110653986),(1007,98967590625448),(1013,123708481183889),(1017,139104932503705),(1018,309521584070535900715809177632),(1023,139103993176234),(1033,11806208973589243494429),(1034,29319808829440772280672285),(1039,36574286205931623916429337),(1046,123705662169118),(1050,32039338462675541940060166),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1058,129207784300683),(1059,1765467133854670854),(1061,981864992377716826),(1063,1008886590141939808),(1067,309519467786282299260091490318),(1069,9150449851753615007760),(1071,94905288935630121780789279),(1073,131956831666206),(1075,1134987379708313724),(1077,118211795402866),(1081,9298167939323516395550),(1085,1008911880251637793),(1086,12987070831177367224352),(1088,127007821758663),(1100,15772000427),(1112,11879686289),(1116,1187983),(1123,37781108803955435071840278),(1132,2535585955985303143781221217329166),(1134,8043744286519219970071),(1136,7505115550092362133623752429551632),(1138,7896044216647773003834),(1142,9298167937122211668057),(1148,12987052816778924843040),(1155,1585333595798167584),(1166,1000285777286429109445917474850),(1170,1139531116678127770),(1173,1171591),(1176,1139531116543623282),(1177,777502511240898437642916806682),(1180,1974484),(1181,120960977551387),(1184,16108011694),(1185,3383583),(1188,9150621011629736509529),(1189,32947139632030936394186758),(1190,1445722007819452472),(1192,10551947470165694996502),(1195,3449209),(1198,1058473471284658290),(1200,1139531116342476954),(1201,4464634536726706454560),(1203,8486484160886587252763),(1205,1135044010866090099),(1207,37783396492986989851140125),(1208,3383611),(1209,132506990280809),(1210,792352958149339777467081490464),(1211,129207382008018),(1212,616564261504849560192244039702),(1213,1736849),(1214,3547423),(1216,86441553801713007995387935),(1217,708131022280062442320593084447),(1218,8855301932278463569979),(1219,118210788794503),(1220,16108011627),(1221,10551947470165694996494),(1222,86441775180659589822799886),(1223,1139539913106628796),(1224,896295497529737232),(1226,11437526296992653131814),(1227,11806479192865622130736),(1229,8043618185727237677083),(1230,14430052502),(1231,10551974489564368805902),(1236,309514328670813196232205615135),(1237,1139547609016713330),(1238,1139543212648317130),(1239,19647258394216945615552526),(1240,626472622171607639805522198643),(1241,1589839395187032124),(1246,3514721),(1249,3579082717203458818077),(1250,157786428899360),(1251,1139547610090717298),(1254,3383643),(1256,2842939),(1257,2580767),(1258,707150362641645626),(1259,37783211917454912755327005),(1260,8265136760946588352608),(1261,594245071879327059109264850984),(1262,15101305051),(1263,16980386013),(1264,16980385952),(1266,3383607),(1269,2629943),(1270,9187523489386238115992),(1271,2312442301262406305528384630046738),(1272,26297162157928486757777430),(1273,16926990787607296603275286),(1276,26599578080260235488083990),(1277,3383639),(1279,2547999),(1280,76473561092630749182853276),(1281,139103053766856),(1282,9150593984536427307062),(1284,3416445),(1286,9150593972441799458873),(1287,42041297796418856933272514776873041942),(1288,139104932528242),(1289,29319845722916825407553568),(1290,19647258443765338347929626),(1292,18136064257745605194104854),(1293,1139547610090455154),(1294,1062978720179241074),(1295,3416411),(1297,138553565610096),(1298,139104932921458),(1299,136901345615986),(1300,98416425255046),(1301,1085494517078286505),(1302,940931153109499728499986358304),(1303,120960977617035),(1304,131957100101662),(1305,8486484121853924925523),(1306,1139531664151781490),(1307,8486340029205837258813),(1308,36574286124867380379582496),(1311,8338874179505261527154),(1312,7084369466306188484638),(1313,1058470171004756141),(1315,16108044391),(1316,8486340030308973068315),(1317,1017933926738837618),(1318,1085466478122352670),(1320,138554573168812),(1322,287236849089221411937397956634),(1323,3383667),(1324,3039553),(1325,5050916748228279694518374927663136),(1326,37783211921949166198521888),(1329,3039543),(1330,118211057139847),(1331,309519768837001462063827255318),(1334,9298275992726473170974),(1336,1035945575596540038),(1339,113643491624268673533354039),(1342,16174973132),(1343,37783211994004011390222378),(1344,129207784136843),(1345,129207314727054),(1346,792356587177400500631468638240),(1347,1139543212648317098),(1348,1666466560019808306),(1351,1139544862318485724),(1352,130306356625550),(1354,1139531116342493384),(1357,139100838338653),(1358,139104060407989),(1359,11585073225236054728730),(1360,8855301933380123099169),(1361,1103499570611110003),(1364,9335169526511208620205),(1365,11806208973588706598929),(1366,129207314825370),(1368,124259109585010),(1370,74960116241692341310070841),(1374,118211728736455),(1376,12885426206),(1378,6789108968389319221393),(1379,121510196510920),(1380,1135044010866016371),(1381,71032472414028946530689139),(1382,1121530463741853896),(1385,9187577554025263587538),(1386,157786428866592),(1388,127008761372838),(1389,120410952876146),(1391,9335137998015349252265),(1392,1139528917520367730),(1393,16712106153),(1398,27808651491856696322809878),(1400,309504657042854804172140847118),(1401,15503794342),(1404,139104597278893),(1405,26296202859679909463449614),(1406,1139547610761887858),(1409,3579064714900315308054),(1411,3579064684661128249358),(1412,10551803340134145040406),(1414,131956831895610),(1415,12765709902292852490266),(1416,240188176272918688670088126495),(1418,111829881506892948957519927),(1420,1121528813870293106),(1421,129207784661162),(1422,139103993348301),(1423,14020646993489933729852),(1425,544759813427198308464242081834),(1428,9298244509318241558704),(1429,16926990841650492131721238),(1430,284754017687187866718277197846),(1431,129204025663563),(1432,26599578134303431016497166),(1433,3579064684661128249366),(1435,9298212975316300472413),(1436,11437499272096421175334),(1437,15503909014),(1438,129207314366606),(1439,8855477610053501239440),(1440,9335038901779036323954),(1441,1121528813870399654),(1443,86445058993852977741291542),(1446,10551929453568162258970),(1449,12617969311018801094687),(1450,542278793642921171429886263318),(1452,136904701657257),(1454,127008761045127),(1457,187),(1459,12765561280205473407007),(1460,1058466873409683661),(1461,309521584070553915114050027549),(1462,1121530462801936498),(1463,309512515282083774287235506198),(1464,837768498281513018),(1466,810742502202261534),(1467,11437373169657520209951),(1469,864790096045736000),(1470,1058473471284396146),(1472,3514715),(1473,1666456664415027250),(1474,1139539913509036205),(1475,8265123232005697019962),(1477,968389932053233811),(1478,1085496717980590253),(1479,542278794823679445675146977338),(1480,9335174025712856998109),(1486,1558357077675171922),(1487,1121528814205984944),(1490,128658296782878),(1493,139104932921525),(1495,1040451375120064627),(1496,9150593972440189042721),(1497,1085494518957662409),(1498,9150449851754554531870),(1500,1121523315976626377),(1501,127008023060630),(1503,9150666030035837517881),(1504,127008022667399),(1507,1139534964968824946),(1509,1139534962686836850),(1512,1139544862318485692),(1513,1085496717980950733),(1516,309521584070576447957808676896),(1517,1450155),(1518,10551974491763392094230),(1519,1819510327235371014),(1521,9335169526508390031475),(1522,127008761258150),(1524,3579082699059637731350),(1527,9150593986729276547159),(1528,8117553798412569755763),(1530,96718677800186443045756969),(1531,119861197480051),(1532,96718677800160054364004384),(1534,128658297012282),(1536,9298240006267967209642),(1538,1116991675178483832),(1539,136905372786872),(1540,284753715308100463677694885914),(1542,37783101264017565484982304),(1543,131956831944768),(1545,124806650757288),(1546,9298244509318174343337),(1547,9298280541963484291187),(1548,9150404784419448447030),(1551,1121528814004502732),(1554,139104932765880),(1556,9298280541963484373107),(1557,1139539913106604205),(1558,138553901154417),(1560,11806479192865622130720),(1562,11806479192865622065184),(1563,12987624843752468348960),(1564,1139539913509396685),(1565,1040418382992457758),(1566,11437499272096421175318),(1567,1139543211641249949),(1568,1139539913106366621),(1571,981883686357368922),(1574,8043645190834743615543),(1575,960671696029296940649682370594),(1576,8634085138376321482785),(1579,11437373169657520111647),(1580,5050916748228279694518374927654944),(1581,1058470171944370350),(1582,11843201538727830872090),(1583,11806208974138932191257),(1584,94911671576630870917136428),(1586,138554573111420),(1587,120410079993883),(1588,16712007737),(1591,131956428595296),(1592,131957100642400),(1593,284753715345052498618726211606),(1594,1117024664487215319),(1597,9298140900131283918875),(1598,990912328639242394),(1600,11584893080700599877643),(1601,1139547611030405333),(1604,123617129618052973334986786),(1607,990912328974811250),(1609,139103993348269),(1611,1585335794821455904),(1612,129207382007955),(1613,132505984000157),(1614,129758144454826),(1615,173179591688224),(1618,11585046203638290464813),(1619,6789108968389319229585),(1621,131956832206944),(1625,138554170458236),(1626,128658296766492),(1627,9187537021625127215218),(1628,128658297274458),(1629,132506923409578),(1630,1058466873409724530),(1633,129207313866835),(1634,9150666047630171045977),(1635,9150593984536695742522),(1636,9150593986731289845789),(1637,981871590654828571),(1638,1585320401054195729),(1640,136355549855864),(1641,8302021227051413110817),(1643,183),(1644,1080990364205138054),(1649,544749839051600474697813344396),(1651,128658297061440),(1652,9150670557278186627245),(1653,9298023790046486437952),(1654,159),(1655,7084401006901038776476),(1656,1058472916428152946),(1658,123709487759474),(1659,7859263322892843270280),(1661,193),(1663,27808651527885493341773846),(1665,1040455773166362759),(1666,8265123235304366096417),(1667,75264524651112766155096154),(1668,11437526317883373985814),(1670,1035907086716248113),(1671,777474102996887604790609461278),(1672,8338896710697806643314),(1673,1008911880251736097),(1676,1010272715659251607974130942004),(1681,131957100331066),(1682,309521584070553912365539541018),(1686,8782716688776668839248514517295126),(1687,16980385825),(1689,11806208971939439173661),(1693,96768433111182),(1694,1121528813870227632),(1696,1974477),(1697,4543710409148386094868209466605594),(1698,15200680102428179562528),(1699,7932964726946336424000),(1700,10551803340134145040398),(1701,1040451924875460755),(1703,9187564045425672847533),(1704,299616249518986732075724759071),(1705,139103321718941),(1708,215419400557778545337688121373),(1709,284752505349182113926925770781),(1710,284752505349182113926925770778),(1711,12765664862997775466522),(1712,139104932823221),(1713,284753715308032908034016804895),(1714,11621840609843316252698),(1715,1558366973212639306),(1717,139103321694353),(1719,139103321661585),(1720,12885426230),(1721,76473450479735696445317318),(1723,27506087995559712257204238),(1726,916113412467674390415538610231),(1727,16108011703),(1729,15772434571),(1730,129207314342035),(1731,128653330358300),(1733,8633940996796946661425),(1734,9187564043223227007144),(1737,1035933474257379361),(1738,1139547610426384498),(1739,1932094823784398922),(1740,136355146301553),(1742,176478126538784),(1743,37782510927659966658904096),(1744,1974473),(1745,131957100298294),(1749,5821678020403071053908916688052250),(1750,131954281111616),(1751,131957100380224),(1753,9335110967620351402099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f444e89811169 0x8de11b884687ab 0x214446877d0fed 0x93c04287f687af) (w 0x9fa1ecc37712de 0x38c40683db89aa 0x23ec192802c87bb 0x20221f0c88d1002)) (q (w 0x142c5f443e39b0e 0x28c381874e87cb 0x7460e889808147 0x24a21f3cd9d17f1) (w 0x240a205c92f0bee 0xe745e8440d8bee 0x26cc47c440f8c92 0xf1414c885a8847))) (q (q (w 0x13541f34425878e 0x10ce11480a887cf 0xaca21bc375049d 0x2f4430e865503fe) (w 0x7fe2f08be30832 0x226c49a8377153d 0xddc12742b39192 0x86c0a78d108833)) (q (w 0x2ccc4f988ed040a 0x137a0a7c90b0abe 0x10fe06880e30436 0x4d421f8b6f029d) (w 0x2f4081414f864a 0x2f608f8119006e 0xf1a081c06f09bd 0x2c1a224c7850e22)))) (q (q (q (w 0x2bcc29f4461826a 0x18c0ff8691050a 0x98c17741ff8bc2 0x1aa4383835b0486) (w 0x1b1436389430dfa 0x37c06d898b030e 0x1cac5a342639656 0x75c4a18cc7042a)) (q (w 0x39407187070e16 0x137c44f88b3110a 0x140c62087f683af 0xd1c01386930bd6) (w 0x79c15e888f140a 0x1b54393820304ba 0x16d42ff856f15be 0x116c037801308ea))) (q (q (w 0x335c03784df03ae 0x229c663825483af 0x11d422d84df01c6 0x227c442806f09be) (w 0x38c0fe41e799ae 0x226c4938983057a 0x11d409a89091192 0xaf41928d4283fb)) (q (w 0x247210aca0509aa 0x1b405482c306e6 0x1d438880a98452 0x117c48387b70eb2) (w 0x20dc06e80e108c2 0xeec639888f1122 0x95609a817d042a 0x22f4142c4d50775))))) (q (q (q (q (w 0x116c0fe8255110e 0x75c0f3806f09be 0x1cac1a141d799ae 0x38c4eb87d90ff2) (w 0x1bc26f8475103e 0x22cc44288b50c5e 0x79e66b81d7113e 0x1b244a889810439)) (q (w 0x4d444d82b30e02 0xaf419286ce83fb 0x4d412a83d9113a 0x5bc465434388ea) (w 0x5be26f8343110e 0x335c0f381fd00de 0x28d460941d783ae 0x14f449c41e7987e))) (q (q (w 0x229c663811c8687 0x2214459834308b6 0xd1c22d82aa868f 0x1bc66b88850456) (w 0xaae0be889f1166 0x176c164c2c91795 0x2e344228b5d0cee 0xd1e037855f15be)) (q (w 0xc341ac837507b9 0x2bb437e87070b82 0x260407186c51286 0xa440a943d9826a) (w 0x20520a9c5c10eb2 0x2254481880709aa 0x142c1ee4463924e 0xf644a18707061a)))) (q (q (q (w 0x54c58843d99302 0x142c1ba846511f2 0x226c50287b70fee 0x137c1ec888f1122) (w 0x12e20a9c4df08c6 0x38c3148545140a 0x7dc0058ce30e02 0x95c02f805506b2)) (q (w 0xfac225828d047e 0xdbc2ae820f1456 0x30fc1d6868b0cee 0x191c0a9834304ce) (w 0x4d422d84571272 0x1bc26f845f0556 0x335c0be83b9068e 0x241c45e400b83ae))) (q (q (w 0x26044a1874f08b6 0x137c00588871192 0x2e1558cd700de 0x1564538cc710f9) (w 0x2ddc53b822d0d41 0x15dc4ab83830792 0x150c09786390e22 0x53451c87590ea6)) (q (w 0x229c66380550a12 0x22cc41d88a909be 0x494180811480ab 0x15622d805480bf) (w 0x227c45a88850456 0x54e66b800b03ae 0x53e49a814f1139 0x122406985a30ced)))))) (q (q (q (q (q (w 0x21145ae85db1272 0x2272069c55f171a 0x42e085890b029a 0x142443e823d0ea1) (w 0x8b609a8a05111e 0x2252133c0e316dd 0x1454506422d845a 0xddc11680e316de)) (q (w 0x2cca116c1350216 0x22f4155c0e309aa 0x116c11688871192 0x137c0a9813501a6) (w 0x335c00581d700de 0x241c477400b8026 0x1bd44de845b11f6 0xc9403784df16ee))) (q (q (w 0x223415e88bb11f6 0x34e00588a519ae 0xfac4778bef1605 0x28d46238a2b08b6) (w 0x137c46e83e10686 0x5f401a83b900de 0x335c44688bb114a 0x23ba069c0d30016)) (q (w 0x1bc26f83e708b6 0x335c44680d311fa 0x2c45288bb11f6 0x34e22f836c8017) (w 0x331a005c00b02fa 0x1354081415380de 0x932116c18d03af 0x335c0058897177e)))) (q (q (q (w 0x8ac0c688a6868f 0x25421ecc1531166 0x1e144be898b04ee 0x9de15e869f058a) (w 0xc84367821d1655 0x3dc1b9837104ee 0xaf409a856f0532 0x97414d834e843b)) (q (w 0x242426f84750776 0x15bc037889b057a 0x335c1a383d90bee 0x273441a8d5e84ef) (w 0x1dc03a80dd0a0e 0x118463980270e9e 0x1bc26f8a05120e 0xc94506885b106e))) (q (q (w 0x9e1ec81350ade 0x1f0c14dc5b10205 0x3334447434f8f6e 0x2cec26f821501c6) (w 0x250c4de895101a2 0xa641e487070e1e 0x4d40be8027069e 0x33c653402787b2)) (q (w 0x1a4c068897b0fee 0x137c502847518e6 0xc941658a0d00de 0x634447434f8636) (w 0x1bc26f82150776 0x4d413b8027069e 0x5f41a385f707b2 0xa6c446402799ae))))) (q (q (q (q (w 0x9c47d88f711de 0x872013ccd70016 0x22cc43089150bee 0xcfc59542159136) (w 0x8543e68d6f0f1a 0x7f409a82bd0cea 0x8da0fec8b31136 0x4bc260801f09b2)) (q (w 0x38c62b8b530266 0x1bc26f8475169a 0x1c1c4a189e513f6 0x20ec2b782990792) (w 0x85622e87b8803f 0x7f4442822b003e 0x7e66b8027068e 0x357c28880dd1069))) (q (q (w 0x250c4e6804312a2 0x1dc03a87070e12 0x137c1ba838d1556 0x21414c806f0fee) (w 0x7f4192885b106e 0x20d20fec5f7026a 0x27340218d5f0a22 0x1d4383870901ba)) (q (w 0xe34699811500ee 0x1edc3fb829906ea 0x357409a8837010a 0x17dc0fe806f09be) (w 0xd1c00f845d026a 0x30f200fc02719ae 0x1c1c03789e511ba 0x223447b82990792)))) (q (q (q (w 0x74c4f088fc83fb 0x137c46e83e114ce 0xc940fe87c100de 0x7c45288fb111a) (w 0x7e0058cd7004e 0x104c2a28089079d 0x30f427886f50026 0x1ec50680e30c42)) (q (w 0x21ec06b847519ae 0x5f40328bb11a0a 0x7c19981a70c3e 0x22608681e0804f) (w 0x278461e8a6311c1 0xccc30f8193076a 0x85422e807b057a 0x5f466b807b01c6))) (q (q (w 0x7c19981a30c3e 0x38c081401f804e 0x1b14330837c804f 0x137c1dd89810d9e) (w 0x15cc44382bd00de 0x40e44f82d31176 0x230a0d1c01f0ae5 0x142403485f70106)) (q (w 0x1d8a0f0c87b117a 0x15dc1018b771912 0x17dc3c2837b04ba 0x232c3178d7d14aa) (w 0x354400981e113c2 0x11d40d1807b057a 0x40c0c983330c3e 0xb4c44f88c9118a))))))) (q (q (q (q (q (q (w 0x7c41f88bf1176 0x7e005856f02fa 0x335c00583d9115d 0x3312081c01f00e2) (w 0x10fc008827f0436 0x3c4828897147e 0x157c0388cd70016 0x3e0818135003e)) (q (w 0xbc20d1c0e90435 0x141c2aa83730d4e 0x218448a8c37084a 0x5dc08f41e19212) (w 0x53c34a80c90396 0xc6c678837706ea 0x2f4315411f8596 0x1a5415b80c90396))) (q (q (w 0x78408f83e506ae 0xc7416581a309be 0x4d40be831b0642 0x1b1437e80711212) (w 0x25444a1874f0e0e 0x4c5ae88450ee6 0x40c66b889b087e 0x2f600f855f001e)) (q (w 0x2f9455887450f99 0xf2410282b70532 0x1c1c05e89f31656 0x226c21f89511286) (w 0x4d400f8cd70abe 0x109205ec00f0206 0x1d43888229189e 0x1edc2aa8b070eb2)))) (q (q (q (w 0x9420a7c8371122 0x5de14989070dd2 0x5dc2328ac50fed 0x344070814f023e) (w 0x29426f8a0504fe 0xcbc44888390346 0xc941658a0d065a 0x4d466b80710636)) (q (w 0x2d7405e800f0206 0x47e00f855f108a 0x53e4478a050319 0xadc5be8957043d) (w 0x260436782050d8e 0x157c0a7843f13e6 0x4a0bbc4df026a 0x2f40378177023e))) (q (q (w 0x7c0388103001e 0x2c691400f99ae 0x331401d40bd801e 0x2c482806f09be) (w 0xee05e813519ae 0x1032081c3251b45 0x137c081814f0b62 0x2c01d8d9900de)) (q (w 0xd4201dc00f19ae 0xf4c497411f8122 0x1bc26f80ad06ee 0x3c66b801f0016) (w 0x2b601d80bd026a 0x1c1c6b58d8b0791 0x2dbc4a183e31252 0x38c4c0802d0bee))))) (q (q (q (q (w 0x1bc26f81031b46 0x2f401d80ad1b32 0x3e66b800b001e 0x23dc038829b11dd) (w 0x3c446873f11f6 0x3e00f800b19ae 0xf6c26f403b8ae6 0x1c421f88bd00de)) (q (w 0x232444f88bb003e 0xee007803b110e 0xec056c5f71185 0x3e005800f118a) (w 0x2df45f2829f0475 0xb2433b403b8abe 0x9ba05ec55f170a 0x217c1ac82930572))) (q (q (w 0x1a41bb8bf5132e 0x1bf43838185017a 0x1bd437889e50d92 0x1774102820f18ae) (w 0x114c5ae88450076 0x35c47f8a0d0026 0x2ec4682887b120a 0x1c42af875b00ca)) (q (w 0x19e40c9800b0b6a 0x38c0d3801f02fa 0xccc30f8cd700f6 0x17dc628407b801e) (w 0x40e0d3817d120a 0x19e422e817d0111 0x3c03d810302fa 0x71c222407b8016)))) (q (q (q (w 0x2f41438767143a 0x324229803b041e 0x21ec45e80310026 0x64c038855f0eb6) (w 0x2c00f817d0cf2 0x2b4007833300f6 0x2e005807b118a 0x1a7c36480f905ed)) (q (w 0xa44082831d0e02 0x2ec16e400f852a 0x2b2c039833a803f 0xbd46b282b28077) (w 0x65c406815f0242 0x1bc15e84df01c6 0x335c459889b1212 0x1ee005842108ae))) (q (q (w 0x29c5aa86c70385 0x221403784df01c6 0x1b3a044c42102a6 0x57c15e83250242) (w 0x2b61bb8301113a 0x13545ec85431139 0x280c056c0ad017b 0x137c1ef80a10a06)) (q (w 0x40e210845700de 0x140c050803b09fd 0xbd426f80ad09aa 0x335c044810300de) (w 0x1ec005842108ae 0x242c0718a668077 0x1bc17a84df00f7 0xec453888f141a)))))) (q (q (q (q (q (w 0x23201dccd70016 0x2034297820d00e6 0x1bc26f80e3032e 0x4c1ef80a10a06) (w 0x22cc44d8909057a 0x38c05340898842 0x35242c28a02814f 0x176444e85310fee)) (q (w 0x25f40538885112e 0x135447c87590ea6 0x2b6281806f09be 0x284081c3df0025) (w 0x2b621080ad029f 0x356453389d91005 0x28403784df01c6 0x283415e801307be))) (q (q (w 0x22405688a7111e 0x2c2108cd70076 0x2d740cc81ec8077 0xec2af831918b6) (w 0xee0058421000a 0x38c5aa81211665 0x221c03784df09aa 0xec45e88c919ae)) (q (w 0x59201dc00b0842 0x56c27f81ad031e 0x14210852513c2 0x10844ee814e8113) (w 0xee005803b015b 0x2fc4008803719ed 0x116429789770142 0xccc0c9800b0842)))) (q (q (q (w 0xec43d8d130eb6 0x14bc050403782fa 0x316c22c83df02cb 0x21ec01b855f0842) (w 0xec005817d1a26 0x149c210814e806f 0xdc0be8cd3029f 0x19e201bc00b0076)) (q (w 0x23e4453403b874a 0x215400f41779166 0x299c49a401f921e 0x34407489610f1a) (w 0x7ac6a5848d0f36 0x145d98ad91a06 0x121c49c40e99136 0x1dca0c2c1430df2))) (q (q (w 0x141b5818516ba 0x1b45ef81408333 0x1c1c09889e500d6 0x68e15e83c701ee) (w 0x1f320e1c7590aa5 0x70a0e3c29108be 0x25f43a781e18072 0x1a7c37282f71286)) (q (w 0x24542ff81c70d4e 0xc8449a80e310c2 0x68a0e3c89b063a 0xc840e380f7025a) (w 0x24d41bb889b10c2 0x20340cc893514ce 0x3a426f80e3032e 0x242444d8013057a))))) (q (q (q (q (w 0x335c1b5856f1166 0x2a6a074c00b006e 0xec40bb866706de 0x34b438587530f2e) (w 0x1bc26f80e3014e 0x54c002810904ae 0x315c1bf80388213 0x26f41e4806f09be)) (q (w 0x1e5c3ca87110aee 0x18bc00e86670aae 0x8ac0098109116a 0x20ec4538153110a) (w 0x2c01b8cd71152 0x2d7441c401d81d2 0xdac1ba87f7030a 0x5c6a44109800a))) (q (q (w 0x250c0fa806d17ba 0x285438382410486 0x1e200bc123078e 0xd6407080470866) (w 0x25f43578bdd1a92 0x48c48387590e22 0x20e405281850fee 0xc9441b8891000a)) (q (w 0xc94009810916ba 0x7403784df141a 0xdc1b580e919ae 0x38c09d41538016) (w 0x4ee481889509aa 0x5de38789bd120d 0x1bc26f8109078a 0x29c3a989068213)))) (q (q (q (w 0x137c26a8109014f 0x2a8c066410980de 0x14c40c286f90e0e 0x2ddc401812113ca) (w 0x223c15e8d5b1a86 0x4a066c06f02fa 0x137c0a980cd0212 0x2c66b801d00de)) (q (w 0x8ba066c03701d2 0x2c0c18987530806 0x135431785ff120e 0xf41528c148213) (w 0x46c08c81cb08ae 0x20e4064810901a2 0xddc05e80050ade 0x135444e82530fee))) (q (q (w 0x2834192801316ba 0x1bc26f831b0596 0x3a40058cd7003a 0xf6066803706d6) (w 0x13543fa80a71139 0x29c03d888e814f 0x1bc26f80cd007a 0x7666b80e9003a)) (q (w 0xf649385f71259 0x4ec2fb80230eb9 0x137c5ae803d064a 0x368c63a8d230ef6) (w 0xdc1b58cd7003a 0x92200ec00b000a 0x31bc00e807b82fa 0x5f400e8c51034e)))))))) (q (q (q (q (q (q (q (w 0x48c599401d806e 0xa0205ec0e309aa 0x1544012874f00d6 0x2b5417b4025857a) (w 0x140c0ba81cb0f76 0xdbc1bd869f004a 0xc9c0a180e309aa 0x1fec0648329063e)) (q (w 0x9641f88bf017a 0xaf43cc8751120d 0x943c6406b8c5e 0x1ac04088871192) (w 0x1fec0c288cb0c5e 0x1bc26f84d5017a 0xaf40098b5d1082 0x141b58573110e))) (q (q (w 0x230c464889f0016 0x92400e88bd006e 0x121c63e402582fa 0x230c0128dac80d7) (w 0x79a00ec037003a 0x9629883b91456 0x1cbc178847d1661 0xbb40fa86a700ee)) (q (w 0x5c28d85170dca 0x271419082410486 0xb40ee82bb0572 0x48c1ba819717ba) (w 0xfe4515401781c6 0x165c60287730103 0x5a42988a350772 0x4840ee40bd800a)))) (q (q (q (w 0x121414684fd047e 0xfe42c689390c1a 0x165c3b98091042e 0xddc00984570a5e) (w 0x5c40680bd126a 0x17fc03784df01c6 0x218448a84e902fa 0x226c01b89271166)) (q (w 0x127205ec00b000a 0x2f401e40c987da 0x5f45d8890919ae 0x292a05ec01d006e) (w 0x165c51781ef03e2 0x92066c48b0a62 0x9618a80cd07f6 0x24c432380bf021d))) (q (q (w 0x280c22889391682 0x52a05fc00b08ae 0x108c50987590b76 0xb42066c37711f2) (w 0xafc31684b105d6 0xfa42c884850626 0x85c22b84350b1a 0x165c41c809107f2)) (q (w 0x334281851d0fee 0x281444e84df0026 0xb3c4428891112a 0x28c47c40cd800a) (w 0x532051c0e309aa 0x24e2074c4fd0242 0x48427e8109890a 0x28c28184d5029a))))) (q (q (q (q (w 0x334192806f09be 0x2f466b8037017e 0xaa05fc00b003a 0x133c186880301a2) (w 0x2c0be848b004a 0x2fc4538cd7003a 0x213c0408344804b 0x200c2988597146a)) (q (w 0xee401284df005a 0x1400e817d02d2 0x283444788a70016 0x19a2012ccd7017e) (w 0x82c1f6822709b2 0x1c9439886dd093a 0x4c4096825f00da 0xd2c5a68c570032))) (q (q (w 0x255c03784df01c6 0x1c2c4a189e513f6 0x242c1bb8bf90e0e 0x21344478a0d004a) (w 0x13a42b780bf114e 0x2c00e80bd19ae 0xae01b8da2804b 0x102a040ccd7004a)) (q (w 0x140c69183e7023a 0x135404083250146 0x2f401b806f09be 0x946388025003a) (w 0x1ec6374025806e 0xdc0128c51034e 0x1ee2b9802582fa 0x25f45ee8c9b0ff5)))) (q (q (q (w 0x3a428188f90eb2 0x137c26a80e30212 0x742fb88c500de 0xdc46188c9113e) (w 0x9403d8887117a 0x117c1a6401d8016 0x22f400e887b0bee 0xdc0be80251186)) (q (w 0x348c012c45b003b 0x362c542407b806e 0x27942fb81d30e0e 0x356c61e80ab07c6) (w 0xf43bd832516ba 0x137c03d8da301c6 0xdac239802518ea 0xdc66b800b000a))) (q (q (w 0x7401b83d3003a 0x9466b802a80f7 0x2efc1928d98804b 0x348c09183e28057) (w 0xfb2040c301022a 0x2d4c260872509b2 0x78c00c847104be 0x27ec0908c5709fa)) (q (w 0x1c1c08a834b13ca 0xf42058bf906ee 0xac04085271a46 0x9403784df01c6) (w 0x2c2b7807b08b6 0x9666b801d006e 0x230c00e845b1b59 0x7401d8025006e)))))) (q (q (q (q (q (w 0x26c2005c17d0016 0x13ba00ec5630766 0x964528125170e 0x9401dc28300c5) (w 0x22140728707139a 0x26c454388b3003a 0x158c4d684210826 0xdd404c403d8016)) (q (w 0x111c6b9407b8a16 0x10845fb83e90a7e 0x2662b184b7135a 0x1fdc04c825509bd) (w 0x223c44d888d00f6 0x10842098a87047e 0x26600e8563135a 0xc3447d807b1019))) (q (q (w 0xd6c4b8870701ca 0x111c26540bd824a 0x5fc27880d108e2 0x137c38086c91702) (w 0x8fc09a8c0906b6 0x158c4d68413150e 0xec47d40bf857a 0x26415e80bd017e)) (q (w 0x104c210803d003a 0x26c454389ad047e 0x2ff200ec00b0ac6 0xef201dc01d0016) (w 0x335c132403d8016 0x61a04cc01d0016 0x3e43538075052a 0x4f4270831703b6)))) (q (q (q (w 0x117c3cf87c70a0e 0x115c22883e90936 0xdc415e83251656 0x2154487824f06e6) (w 0x81c13740bd826a 0x27944b8899506b6 0x33e0678178819b 0x10a41f4805700c2)) (q (w 0x15e6d084510a7e 0xb0c2cd84070e15 0xc5c34f84e10066 0x1e7c4c8807501f2) (w 0x1cc226845f07d6 0x2434428826300ae 0xa1405e85fb0fca 0xaf41928b2b0466))) (q (q (w 0x32d41b9837106de 0x32e409a824f06ea 0x1bf4640819e8067 0x262c0c386c5052a) (w 0x1a7a02bc135057a 0x12438380f90586 0x117c3e38057019a 0xaf448788551232)) (q (w 0x93c1b98371064a 0x1c1c1614049826a 0x98c4b8869f00f2 0x2434428835b01f2) (w 0x1242fd85c1082e 0xdcc06f80db0066 0x4d41278b2b06e2 0x2c01e83251972))))) (q (q (q (q (w 0xec04c82bd003a 0xce00e800b0562 0x12609089251271 0x2cac02bc0d10165) (w 0xaf409d84df0092 0xd6a030c265064a 0x1e637e877f018e 0x199c33284e10ad1)) (q (w 0x1e4384878f0792 0x28dc298868f0c5a 0x93c1b7837106e6 0x17ec4288325057a) (w 0x38c26a8a0e80f3 0x1be426f853108e2 0x1e409080491492 0x99419280610bf6))) (q (q (w 0x17fc005817d19ae 0x7401d8033007a 0x76005801d0562 0xce00e800b1619) (w 0x2fdc2648b8b19b1 0x2c744a0884506c2 0xc9459580d10ac6 0x137c15e8279026a)) (q (w 0x9e466b8095050a 0x2c0198cd11956 0xa640dd4033803a 0x137c66284b88077) (w 0x2a0c5328a9507d6 0x8c08f875d041a 0x4fa01ec421000a 0xf4106873b0d5e)))) (q (q (q (w 0x280a024c023023e 0x3364050848d016a 0x16c44a484df0ee2 0xc9402485f9031a) (w 0x250466b8095057a 0x142b18cd1161a 0x2c0198cab0842 0x2d3426f4033803a)) (q (w 0x74019863e8093 0xa0434f401d8016 0x2824373885e8067 0x1c1c3848971139a) (w 0x327c159406186ee 0x23ec35581350766 0x319c34040799166 0x1c244b88a0906b2))) (q (q (w 0x48402440998e0e 0x140c05084ff0ee2 0x25c4364879d0d02 0xecc44d81050e02) (w 0x8fc04c8c31186a 0x10842e585d30baa 0x24d41bb801300f2 0x2c2b189151166)) (q (w 0x25cc33240498b6a 0x17542a9875312ae 0x1e9a03cc5090cf6 0x142414780790d5a) (w 0x142466b822b03f6 0x1dc441e40798c5e 0x12f2059c0050702 0x38c08984111986))))))) (q (q (q (q (q (q (w 0x8ac44284df198e 0x2e3c5b587f8816b 0x221405a87710166 0x1e4452842119ae) (w 0x12445a862f0026 0x1d1c1f44079803a 0x7b205ac4b708ae 0x21142e980b50dc6)) (q (w 0x24cc111826e816b 0x15dc357898b132a 0xdcc1b882bd12fa 0x104c05a40bd849e) (w 0x16d405e874916ce 0x33438340b58026 0x31e19281870792 0x7d414a845f0f9d))) (q (q (w 0x9ac33484e1039a 0x2d43cb85070a0a 0xdcc3f780c7017a 0xc94127823306e2) (w 0x335c0b7889d057a 0x248463d891710ca 0x16d4005856311fa 0x2d603c801d0092)) (q (w 0x96c1df832f0dbd 0x18452e8891008e 0x23643e584190f56 0xddc31781350a12) (w 0x1c1c2ba8598817b 0x22341928bf90256 0x2f41bb862f11e6 0x16d400580b519ae)))) (q (q (q (w 0x2d603c801d0092 0x2ab41808121049d 0x1dc40f6848d0702 0x1419280a709be) (w 0x4843c38500814f 0x19f43d486af06b2 0x29c44e8c1906ee 0x174c2ea8cd7047e)) (q (w 0x2f4c00984210b96 0x158c0248079016a 0x223a024c01d0016 0x35c20c80798766) (w 0x229c00e890b1212 0x2832053c0490026 0x8fc04c8c310766 0x10842e585d30baa))) (q (q (w 0x242c1bb8013014e 0x2c2b18049114e 0x2f413c4049803a 0x6240058cd119ae) (w 0x2c2b18b0d18ca 0x26602485b5003a 0xddc009812b00f1 0x2414485862f0b26)) (q (w 0x26445389091202 0x12600e800b0092 0x76005801d1966 0x1e600580490779) (w 0x101406f8799003d 0x29743848131025a 0x106409587f514ce 0x99415e832517f2))))) (q (q (q (q (w 0xddc03c862f19ae 0x2c0248bfd003a 0x7600580490562 0x2c668801f88b6) (w 0x1e634188048093 0xecc3f481df112d 0x25045868985021a 0x2660be863f0112)) (q (w 0x8cc053cd7f0129 0x1f9205acb0d026a 0xdd404c85f900f2 0x93c0534079961a) (w 0x9e409a80b500f2 0x18fc586817d0112 0x74005801f18ca 0x3bc1e240498092))) (q (q (w 0x1db204cc5d500f3 0xecc04a40a790b2 0x25046688325016b 0x4d4091851e817b) (w 0xabc06582690e96 0x255c3328601080a 0x1c2c2b5843112e2 0x297403c84a10e0e)) (q (w 0x262405e87f51862 0x33443178b0d06ee 0x742a58049003e 0x2fc6b8401d8016) (w 0x339c4d684211176 0x232c44f800b0ac6 0x2c00e8c0f003a 0x10843c387fa803f)))) (q (q (q (w 0x227c09082d30246 0x740058ce7181e 0x37c023894a8093 0x6041ad8b0f0cf6) (w 0x1abc5c0879d02fe 0x1e143c18a5712fa 0xc9c36f40478a12 0xd6c5878665009e)) (q (w 0x1b1c37e8a1f12ae 0x185c2b880c10d8a 0xdec2388479008e 0xaf4692839106f2) (w 0x21c26f8cd7110e 0x227c45f883f0a12 0x11e46085fb0c5e 0x140c4b8879d0cf5))) (q (q (w 0x221c15e8b2306b6 0x172c11f85d519ae 0x11c45d84210ba6 0x18bc44f85630092) (w 0x7467388c9003e 0x7460783310016 0x81c4ca401d8016 0x11e4a683c4803f)) (q (w 0x1144024cabd0999 0x34426f804f90d6 0x1c1c4a1817f169a 0x24e2043c88501ca) (w 0xfa205ec363178e 0x2a205fc3ef10d6 0x1b240c040a980ea 0x34244f783028183)))))) (q (q (q (q (q (w 0x2bc00f869e818f 0x4bc06380df01f2 0x15ac33e401f8266 0x140c33f40af8ada) (w 0x18a41b1862d197a 0x28241ab82b71496 0x2dc2065c48b0dfa 0x22142078063054a)) (q (w 0xbd409240cd8766 0x2aa41d98087019a 0x2ff458688b3003a 0x1ab2043c00b0026) (w 0xe0c00f40cd8a12 0x1c3c37a83c5077e 0x116c06688a6803f 0x22a4452801f161a))) (q (q (w 0x4c1d988851076 0x20f200fc8b31156 0x2ab459e84910122 0x2ff4090801f000a) (w 0x1aa4063401f8026 0x19ac36383830162 0x2c60bf81151656 0x2c4063c0d1009d)) (q (w 0x22cc41d88a90a12 0x33622d88a68163 0x7c44280550162 0x22ac00983b30456) (w 0x7404388b5161a 0x18b41c240558016 0x55c5c780b194ba 0x3f40d887710602)))) (q (q (q (w 0x36e2108005116a 0x5f406d82ab09bd 0x7c02a88a5019a 0x22d41d988850456) (w 0x2c345fe8013010e 0x7e00e800b1166 0x33244e280c71611 0x40449c40559212)) (q (w 0x33602a80878d2a 0x24e429f8647151d 0x301406dc2a505c2 0x27144c140e9881e) (w 0x24240668cc909be 0x226c1ba838b0fda 0x137a066c8fb026a 0x226c02a80cd005a))) (q (q (w 0x3a4406819105ea 0x178400983b319d2 0x15649a8cd1077a 0x10c066c7510aa5) (w 0x21c074c3750a16 0x283442d899b111a 0x16d422f878d064a 0x7400f8cd7017a)) (q (w 0xa9462340878016 0x4944cd840f00c6 0x3a43fb40ef826a 0x31c0bf40e98f6e) (w 0xf1404983c88203 0x3bc08089430e0e 0x7c66b80bd010e 0x21e0058aa9003a))))) (q (q (q (q (w 0x3a420780db1569 0x16d41928a0d111a 0x2a43db409388be 0x3740708711106e) (w 0x2c1c3ac856d01c6 0x135448389631666 0x223c62e80e48153 0x3bc22f80930152)) (q (w 0x2aa400e801f19ae 0x24e04384df0016 0xac465c83c307b5 0x5f404384df0126) (w 0x4c005801f19ae 0x24e2f08190810f 0x28da043c45b010d 0x2af2054c9850bf2))) (q (q (w 0x8fc2668ae10ffe 0x25c41ab8359056e 0xf1408a870701a2 0x17f43028d18817b) (w 0x36e48688511236 0x1f2427086c113b5 0x25ec2aa85050a0e 0xf2406d85f90356)) (q (w 0x250c4ab87070e9e 0x263a06dc3250d8e 0x13341f783e90a7e 0xeb406d817f01a2) (w 0xdc41b980a90c7e 0x4d431f80bd06de 0xaa206dc095064a 0x36c26f83a70b62)))) (q (q (q (w 0x7402a817d1956 0x7c09a800b012a 0xdbc1ae80a881b7 0x2f631f80bd0153) (w 0x137c07180a90229 0x4d419280db017a 0x335c0438279012a 0x2c00e801f00aa)) (q (w 0x15d406389f2810f 0x1b0435387890946 0x1b1c4a189570e0e 0x2fc26640a9864a) (w 0x31ec0bf80bd81a2 0xdc41b980a8817f 0x2fc4a18707078a 0x245c228845f0f9e))) (q (q (w 0x22741928c7b10ca 0x17e449780130766 0x42c26f40a99242 0x4c1d98c7b0152) (w 0x24842fc8a2300aa 0x2c00e801f010e 0x2a60908160810f 0x199c16884710051)) (q (w 0x1e5c2cb8a35141e 0xb46968503196a 0x137c1e184d50146 0x335c1328315064a) (w 0xac2014c36302fa 0x95c01480a388b6 0x1417a80131552 0x21c005801f00aa))))))))) (q (q (q (q (q (q (q (q (w 0x16c405a4029803a 0x241c3a789fb007a 0x3cc26f80891956 0x5f401489410c7e) (w 0x21c005801f00aa 0xcdc0ab4029803a 0x5f407e81b1007b 0x1f45a640b5800a)) (q (w 0x335c44e83250762 0x1d64388897d0aee 0x116c485407d920e 0x24bc05a84df00fa) (w 0xa44908cb30bf2 0x740058055010e 0x110c0664029803e 0x7c014837700ab))) (q (q (w 0x2fa203ec8fb003a 0xe8c03e408781c6 0x1f601486751212 0x223402ac50900a9) (w 0x154a05ac377064a 0x11c27080bf85ba 0xc1403b857504be 0x1c1c4f289430306)) (q (w 0x2824057870f137a 0x2f41bb8c310e12 0x23cc228845f0f82 0x1c24221888d1092) (w 0x11e1bb80b51862 0x21ac2668cbb1579 0x4541ac80d1047e 0x30c43838971008e)))) (q (q (q (w 0x2dba023c377016a 0x11c4778a0d018e 0xa4009807d0766 0x11e00e800b003e) (w 0x2d65fc84430e11 0x32e41588cd704ca 0x740058047077a 0x11e00f802906ee)) (q (w 0x108c588842f0fa9 0x223441b85090292 0xddc1978325065a 0xf9c44640bd89aa) (w 0x2f626a80bd0496 0x23bc4478a0d04cd 0x16d403e83b3017a 0x17fc00f80290026))) (q (q (w 0x99203ec04709be 0xac42848cd70a86 0x137c03e83bd1972 0xa41bb800b008e) (w 0x252023c45b003e 0xddc65583b3016a 0x9e400f80290026 0x74005804719a2)) (q (w 0x38c67a84de80fb 0x2541928b6f01a2 0x9e4668807d0766 0x740058013008e) (w 0x1dca023c029003e 0x2ab459e84910122 0x3f401e407d800a 0xe201ec00502fa))))) (q (q (q (q (w 0x175412d86810d4e 0x1c1c3a785d1186a 0xc8418e823f1412 0x4540ee86c51286) (w 0xf426f80e3169a 0x1f409083b31136 0xef448484210026 0xf61bb891510c2)) (q (w 0x2cf203ec0a90229 0x140c058409180e6 0xb3c64785db064a 0x108400281b10ee2) (w 0x5fc0908b548153 0xc09883588163 0xb0437486eb04b6 0x12c05880dd01c2))) (q (q (w 0x1c444be86af186a 0x20dc50289070eb2 0xc941968a0d1122 0x10842da8377065e) (w 0x12e09080908007 0x241c4478b4d0d6e 0x1c1c3878943137a 0x2a426f80031862)) (q (w 0x11c01e83770766 0x2c00e801f0052 0xf0c03e40038026 0x2fe419284df09aa) (w 0xac466b8265062a 0x5f401e800306c6 0x7c01483770016 0xe22d801d008e)))) (q (q (q (w 0xf60d881210195 0x137c1a5804b1699 0x1c1c3848943007a 0x33441d9809517f2) (w 0x11c00189410c7e 0x2c00f802906ee 0x138c5994003803a 0x13c0688d470fb6)) (q (w 0x178446482d30432 0x7e001801d0026 0x137c26a80e304fd 0x4c1d98887003e) (w 0x232c45d88c9113e 0x24c45e401f8006 0xc00e88cb003e 0xa60638514803f))) (q (q (w 0x221c01481d109bd 0x227c28480130766 0x232400f83311176 0x2c607801d0006) (w 0x2c0018ce70006 0x29c41c28840803f 0x108400280eb031e 0x221a014c05d167a)) (q (w 0x137c66b8471072a 0x25ec1188c8f12ee 0x4841f580291272 0x5f42108b3d1506) (w 0x2c001801d00ba 0xa40ad4047803e 0x74005817d008e 0xc673801f0006)))))) (q (q (q (q (q (w 0x117c65540038016 0x69c005817d10f6 0x11742dc401d8006 0x5f422e836c803f) (w 0xa422e8aa08053 0x5f400e801f0bf2 0x1a0200ec0030016 0x303a00fc4ef165e)) (q (w 0x2c001801d01a6 0xa84009400382fa 0xc8414b83c8803b 0x11e18d8c068053) (w 0xd5a025c09b07d1 0x1b142fe86fd05b6 0x2ccc0bf811505e2 0x18b404c8b9e809f))) (q (q (w 0x1ccc15083770636 0x25e202ec89d180e 0x1314068820508e2 0x16941f98bbb0b1a) (w 0x19c40b58cee8127 0x249423f84b10bd2 0xfa41e8864d0c6a 0x30e45dc80999406)) (q (w 0x7c41098c128163 0x18b42388ad2816b 0x2f62ad86170c36 0xfa2063c5f710a9) (w 0x11c4242842b07fe 0x13fc27e87250836 0x18aa065c12104be 0x80a066c0111452)))) (q (q (q (w 0x56a069c401034a 0x305c4bb40db984a 0x15dc0a040dd9852 0x3be289879281c3) (w 0x18f207ec531035d 0x116455681b7016e 0x36140c9852f0286 0x4060868800816f)) (q (w 0x11ea004c0091205 0x42630d8617093e 0x28205dc0bb017d 0x2a443b88a510a52) (w 0x6045a6807309be 0x8fc1ad87010d92 0x158c15e85cb0ba6 0x3ac1fe40bf8842))) (q (q (w 0x42e1068a8307d2 0x122046c5030119 0x1261f483ef075e 0x44e4528c971169) (w 0x2a02022c48d0089 0x13e427f84711706 0x116022874d084e 0x11208ccb5d0eb9)) (q (w 0xb5c4e340459782 0x140d6411b9436 0x4a095c9dd0842 0x290c009413b8516) (w 0x4fe5c68012827b 0x4a0a4ccb70025 0x1dc4009414b9a5a 0x54e5ae8012829b))))) (q (q (q (q (w 0x4a0b0c1670025 0x51400940838106 0x59e56f8012828b 0x4a08fc11f0025) (w 0x46400940bf817e 0x17602e80128233 0x4a059c0b30025 0xccc30f40138152)) (q (w 0x5a653685408153 0x5ae2d283cb0ce1 0x5be2ad8b150abd 0x135c0bac06f0081) (w 0x5f61028a1882f3 0x60667d800310c5 0x81c1b9813703e9 0xd541ad82d90412))) (q (q (w 0x27944b88a4d1672 0x3943f8870700c6 0x117c410887b00f6 0x208c412881105ea) (w 0x104c11f82bd1036 0x20642b189ad0b9a 0xc5da8827105e 0x6042f082f919f6)) (q (w 0x103c526806280f7 0x142c1ba804280c7 0x1ec403187f11996 0x924072870908be) (w 0x20642da82f51042 0x1ec67d881b1046 0x33ec001882f0302 0x8fc2ea8a7e8087)))) (q (q (q (w 0x18e21085d30b96 0x21cc52e838f0151 0x1ee41883771042 0xaf42b18a6d00c6) (w 0x206c40c883106ee 0x20bc17c8bb50086 0x102031ccfb0006 0x1c3c4de8013120e)) (q (w 0xddc5da882f1862 0x33ec001881b1032 0x33ec00188230492 0x20845da82e68027) (w 0x4c124881b1046 0xc41588191062 0x10c2fc806319f6 0x33ec00182f9104e))) (q (q (w 0xc413882d19da 0x6bc2ac401399f6 0x4a021c1931aa6 0x244169401399da) (w 0x33ec5a686b70242 0x83414485d280c7 0x320c1f48bf70842 0x259a09bc563163a)) (q (w 0x1b3c57d81210122 0x2fc298893a8123 0x2fe2b18c930842 0x23cc51983b702fd) (w 0x38c40280bf12ce 0xbe400981370082 0x2fc01f81ce8303 0x65c0c085f91012))))))) (q (q (q (q (q (q (w 0x10458682bd01c6 0x2fe17c8013026e 0x25ec23780111339 0x9e409a815d087a) (w 0x2c3407986110616 0x460098cab017e 0x28457e892b1521 0x3ce21085311262)) (q (w 0x454281836f0139 0x3cc13c896719fe 0x201415b89ab08e2 0x2c34009802d0122) (w 0x276009818b01c6 0x14c4062c2e50189 0x2c3401688090c22 0x62c00982f90082))) (q (q (w 0x44020809d0bf2 0xbe46558863017e 0x542008c4ad0026 0x44016c39b0bf2) (w 0x206a008cced19f6 0x18e6768cfb00c6 0xca04ecced1031 0x5045a6801903c6)) (q (w 0x4d46d540338d6e 0x22443182791302 0x104586801113be 0x4c09b8ced05f2) (w 0x1842044c0111a5e 0x44009808913be 0x484210815e8023 0x217c54f83ef04f2)))) (q (q (q (w 0x1c1c0688971099a 0xddc6188a670082 0xbe412389210122 0x33ec60782bd0022) (w 0x8fc58d408990c6 0x24bc1bb89a9012e 0x158c00880890bf2 0x303c6558b0d057a)) (q (w 0x592044c86319f6 0x303407b40918842 0x17e413c89670a12 0x30b467d8c0f06ee) (w 0x218c0448189007e 0x4467d8cab181e 0x2266768b0d0ac6 0x33b40448cfb0059))) (q (q (w 0x17e442f8920805b 0x2cac362803f0dfa 0x4d415e801102fe 0x129c32c403f84f2) (w 0x1045fb84c9159a 0x218c01f80d101c6 0x158c00882f90312 0x33b458684ad0026)) (q (w 0x22667d83a8807f 0xb6676803f005a 0x3440718adb0081 0x140c5f4403f85f2) (w 0x10840d88c8f0242 0x13fc039808c812f 0xe2046c421167a 0xc7461a8c0d0bfa))))) (q (q (q (q (w 0x250c08a87070e9e 0x104046812102fe 0x2144486803f012e 0x25e1bb82f90bf2) (w 0xfac5b484710729 0x10409081570a5e 0x2cf41068a830216 0x8c66c811f029a)) (q (w 0x84417c8005012e 0x25e0088c65005a 0xddc04b805504f1 0x12b4655821118ca) (w 0x1560168011161a 0x1cc01e844f0215 0xddc1e389af0e12 0x7c4075815a807b))) (q (q (w 0xf46868007023e 0x11740028189007e 0x33ec6078b0d00aa 0x44632802d0422) (w 0x38c67a8040800f 0xf601682f901a2 0x18ec33e80e7014d 0x143412d86a70f12)) (q (w 0x7c0578c350a1e 0x8fc50f8a090e0e 0x250c190831d03ca 0x25445b781f70d8a) (w 0x1c13c8135007a 0x303c1088c6506ee 0x19742da8cfb161a 0x15401680110026)))) (q (q (q (w 0x33b4431400799da 0x33ec6558c0f034e 0x33b41d44011800e 0x1e67d80070022) (w 0x465a681210119 0x1e7438385091459 0xb61858048803f 0x140441e80b90389)) (q (w 0x1421080b3029a 0xfdc4c3403d97a6 0x1263a3883d007f 0xb8c1c1807705dd) (w 0x282462f86c1133e 0x4cc097871112fa 0x154c5f487590ea2 0x1563ec80d50a12))) (q (q (w 0xfa422f87b90092 0x22a441d84b71b06 0x22d467d889f114e 0xcd401e88a51032) (w 0xcd404d80070026 0xf600980070ac6 0x13ac03983eb00b1 0x27ec4e681830982)) (q (w 0x1263ac874f12fa 0x10842e5809b0c0d 0x154a02cc563066a 0x229428484750092) (w 0xf402080e300b2 0x229c45a881908a2 0x4c003833505f2 0x7b46c284c8807b)))))) (q (q (q (q (q (w 0x10840a6847f0ba6 0xfc4334049800a 0xc8c0d940978e8e 0x25c63d87ef014f) (w 0x25e67d88cb1062 0x2be4208d4706c1 0x104c3a685090f3d 0x7b4425884f0ba6)) (q (w 0xfe3a380af007e 0x22ec3ed80d50a29 0x1c1c29940af917a 0x1f844b8801e8167) (w 0x2bc15387e30222 0x25c4652401f857a 0xc8c17340af855e 0x206c41188210fa6))) (q (q (w 0xfa4024803f003e 0x12404b83350136 0xcd467d809b07d2 0x1c228803d057a) (w 0x7e2b18d830026 0x23f463d84750341 0xfe15e88311242 0x25e45e82ad1175)) (q (w 0x2e64c089d310bd 0x173420985d50d61 0x38c04b40bf8ba6 0x194468340979036) (w 0x2e402586710ce6 0xaf40718a670636 0x2ce4b880b28097 0xd54073c23f017d)))) (q (q (q (w 0x21cc41084750166 0x25c1bb813f0096 0x7c0208059007e 0x16d417c8cfb08a2) (w 0x4c0038563066a 0x13200fc03d057a 0x1043ec88e501b2 0x7a01ec8a705f2)) (q (w 0x307c339401f99da 0xbc44fc403f82e6 0xae41b9857d0d4e 0x38c367811513e6) (w 0x3ae18d803e809b 0x1b045f48507009a 0x31ec07189430e0e 0x248447e83d50f9e))) (q (q (w 0x245c41888651216 0x1c67d88b51196 0x13617c80410026 0x2dc444c814b0385) (w 0x289c01f831b0692 0x33ec44f8013000e 0x1ee428480e300aa 0x229c44f8819114a)) (q (w 0x10467d883b1152 0x14c62b405585f2 0x4c412c89e516ee 0x30c408a8c470e0e) (w 0x289c01f831b0692 0x14e071837711e2 0x1f8462684d703b1 0x23bc47980e300a6))))) (q (q (q (q (w 0x22ec410884911e2 0x206c169808680a7 0x1144016804119f6 0x142417c8013000e) (w 0xfc18d82e6810f 0xc246768087007f 0x21e009800708a2 0x208c07180eb16dd)) (q (w 0x1540298087117a 0x33b422f8309009a 0xb4020833519f6 0x4c003801f08a2) (w 0x117c0da401385f2 0x1c67d8013003f 0x22ec0718b2c8027 0x116c009402d9036))) (q (q (w 0x3645334007800e 0x27ac5bb40138646 0x38c463404d878a 0x1bc031804080a7) (w 0xeaa02ac2f9000e 0x33b4417882309aa 0xbe400380370082 0x18e003806f19f6)) (q (w 0x283a043c06f000d 0x14ec08684dd0782 0x2fe206cc82f0082 0x364418816914b2) (w 0x1040a7882108ea 0x1fc206cc82f05f2 0x3640958ccb086e 0x20bc52088191036)))) (q (q (q (w 0x18c67d8007006e 0x18e67682f9010e 0x1ea05bc0b71931 0x20c03dc82f14da) (w 0x344c4118031016e 0x20bc520806310f6 0xdc40d881905f2 0x33ec1d48cfb000e)) (q (w 0x2dd2018cced00c6 0xd40b381ff073a 0x112031c81b105e 0x29741638a570a06) (w 0x2fe41bb87f50e0e 0x18c4188a6d00f6 0x206c17c882f1482 0x392022c823057a))) (q (q (w 0x13543fa883102ee 0x8fc16681e880c7 0x25c44ca8355040a 0x1c1c0688ccb13ca) (w 0xdd44098273049e 0x18c02080450fe2 0x206c17c882f1482 0x208c0788823057a)) (q (w 0x14ec0b38396808b 0x10c40574063806a 0x297438384a109ca 0x2fe41bb87f500f2) (w 0x1f4c031883114da 0x20bc2ff85b50e56 0x7cc6304063857a 0x1b436e86e10382)))))))) (q (q (q (q (w 0x27944b889950036 0x93c3838129024e 0x1fc41ba881304e6 0x20bc2b785b500c6) (w 0x1eb200dc2bd1022 0x41c3c8406388da 0x11400d80630e56 0x20bc52088191036)) (q (w 0x33ec003803705f2 0x198a00dcced0062 0x1c67d803719da 0x14c43d1401b8036) (w 0x2c40208d5b0ff6 0x33ec44f800705f2 0x1f6a018c01b0c9e 0xb4c59580d50fe6))) (q (q (w 0x227c15e801b0062 0xc6c07a403199f6 0x324c5bd8031006f 0x1c00d8cfb16b2) (w 0x1e144be80548063 0x1fec09086f8808b 0x11c40208d5b0d9e 0xbe4022861b017a)) (q (w 0x227c15e80070036 0x5d202ac55b19f6 0xbe402a82d30d9e 0x33ec44f82bd000e) (w 0x18e290861680ab 0x227c15e801b008a 0x15418d855b19f6 0xc667d881b0062)))) (w 0x27b2022c4210185 0x1fcc02acd6102aa 0x1c6498b59008a 0x1b617c8cfb0036))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,1794187),(3,129208052826167),(4,128657893703713),(5,1117019714067316767),(6,98967590600871),(7,10505725093935134790259932359498963096591505956874),(8,708172734943250677987398647839),(9,309519769648685224554079191065),(10,36225357568351563639451569706118668313),(11,85315159272417455037011896745006965187313896180146205),(13,136355213951031),(14,136905372786865),(15,132506185105441),(16,8855491097759551512599),(17,131956093378672),(18,856722215074999740898906423327),(19,1040433772195209239),(20,11806425149669825126432),(21,614090803668666511784893947959),(22,36225357499006671083436985640253055008),(23,12987516734269787914272),(24,626468691133205205950262599712),(25,3457004807909685036328169793717562286308327455),(26,139104395567159),(27,139104932503609),(28,1010265462141132823407740248096),(29,4169401060404111015953),(30,41875225666782609493293474889108742176),(31,41377109934637305763295823361112236064),(32,14362787926),(33,139103321702433),(34,1058466321036312744),(35,136905372786745),(36,1058470171944607957),(37,188591534561749936840674700083741457039612017675337759),(38,215421214094086426220741001247),(39,84565774196354610400239336813181666923649888514424854),(40,139104931954781),(41,309511306134885213076501815325),(42,5132066193686983358075870123458712),(43,1053962723757211671),(44,75264524660126565097111667),(45,1282428976984032725543442498211747406125645841),(46,5111783787106088913445938946031648),(47,41875103907943641952497364479131246614),(48,6510963002542203947807878729392159),(49,13651712112015071526962),(50,8265006138415519318049),(51,1121520566727778418),(52,9298167925029865488417),(53,8117553797861941133459),(54,9335110971468977487927),(55,1892567),(56,1058472921126355058),(62,436958948710481234456654919306464085663766),(63,1040431580085157911),(64,343044507442738791097651472728267088453654),(66,123707273224246),(67,129207046193207),(68,15100788769),(69,34760011924705551143452694),(70,581898012834786701848747442207),(71,15503515783),(72,1058466322378367110),(73,75264155635157148459876407),(74,131956831862838),(75,304929226118659872957430184508468146659360),(76,5132066194895909281285386630856890),(77,1135044011469906035),(78,12482723870),(79,442401),(80,1058466873409618054),(81,132506856505440),(83,19647073935783407774810137),(84,704545),(85,72543850833281343355224119),(86,129208120254683),(89,95212095336201290183565344),(90,616563963405992304086214656138),(91,71032657030079676243140641),(92,2535526531840143661293822783258655),(93,58488567363354081831256500390957498374),(95,581900129045392941349270601788),(96,1932061834408574990),(97,1058456975187476648),(98,338961118836927814845204875627904517799967),(99,15704399907),(100,465562444443013542663857479683499828068358),(101,3813726913821555814923711497695755853889757190),(102,1017896538175750258),(103,66498779238543056822280332),(105,262474119626695511361494548551),(107,8265123232001669980187),(109,139104932864184),(110,76171514199767063679688819),(112,130870463116266168224366623),(115,581900127385037355377347756075),(116,247751485985290462794836105957273145442330),(118,75264155572101810371231896),(119,4612095891077415190557),(122,139104932528309),(123,284745856294081232413839851546),(124,14351814606019314769930),(125,1121520566324584562),(126,1139532216457740321),(127,4422025862299828705672540457263126),(128,1013429773194182684),(129,15503802503),(130,6368961373795884011951493940174897),(132,916177787546131378791088799762),(134,15100780697),(135,9335151500564605853842),(137,106394770266987496846344224),(138,19647258430245742634549270),(139,284754017687187867269845041178),(140,8855477611149120323696),(141,76473745587089785239273586),(142,5131994359914743292624947472949280),(143,131951194398832),(146,981886983817388059),(149,8670983144968654405788),(156,9187500967539676381337),(157,1368207),(158,129207784546477),(160,93695994163116321102151711),(162,127004197453847),(163,309504657079788835163043348512),(164,1121525515335049330),(165,1072107455766801901202658549782),(169,15503999111),(172,136904298659954),(173,1843412),(176,129758144454795),(177,16107044894),(179,1139543212648358057),(181,9335174025712856826040),(182,71334888480496226650529822),(183,916146661986501892092209881143),(184,1805998431794724936),(185,136903493353586),(186,15503638614),(188,1040431575991001113),(189,136904701427881),(190,50474866843942231130456086),(196,1135039063265132763),(197,139104931954745),(202,8597223194668955943054),(203,29318849468124207614500886),(205,3200327095783662961285102984577254770002280465),(206,1441253589946597408),(209,10505680474750054669412210551738883693013318754322),(212,139103053217825),(214,66499000662538279307149450),(218,123158188392481),(220,1008911880117485601),(222,579393721486876025016562384936),(223,75264524664630714949877933),(228,136904701657289),(231,39881261899389527615064919489227513878),(234,86745039725303814443991066),(235,1040433776624935001),(240,1069703517363240082515700670496),(245,91819019944070),(250,14905419600110310195234),(252,95117554827398),(256,326709956848499012219974087259701291245594),(257,194620672491619),(261,1324114368224616454),(262,129207314751630),(269,1058472920454709362),(270,11601224276475768768470177866736542921750614166983051638464529),(274,284753715345052498620337020950),(278,571984517665078793186300067872),(280,8855446083206707806350),(282,76473265746556739791331473),(283,30830265051093924579459078),(284,14942272545964605792262),(286,126035128862779262621941786),(290,170159794802573447013674270624883251871770),(294,39881525649963996145275594637578600479),(302,284758249185828961997027688479),(303,15089702383366206349318),(304,284758249185828964745806757919),(306,128658296979510),(312,1058470170803470504),(317,1139547609687761010),(318,71636972226331059042861204),(320,14351832620417824284678),(324,1400975),(334,1008903634921177121),(337,58035080966592741019230241),(339,37783174906860529969782809),(344,128658297323616),(346,71947000857817277339220382600986361878),(354,4125806661722910743014263376384913609589063714),(361,8043645209524696244251),(362,9335174026812368273522),(366,15053106169082507141192),(367,990463861641951598581708914770),(370,8855419042361449373723),(377,8634085150470546735193),(379,963203790936997240536834424849),(383,4612122900030191558685),(384,1135012671697158205),(388,1121528814138777714),(391,9335151511563212128460),(392,4766938253766190357717882698653718),(395,14315123814493904920648),(405,9664471073),(409,1761313),(410,16980582641),(412,76473745650166570851860680),(414,37361029557394780168056576227783341733437218488351),(417,139104395960477),(418,1008905284121591904),(422,8855301933377975492641),(425,4868318102953192130084776423186457),(431,12618009843415447429145),(432,14429634695),(433,15705358563),(434,1139531116610953331),(435,75262495293066586417733690),(436,37782916774043986778521632),(437,15705333875),(451,2398324453952576544793),(452,284755831075917288663650066470),(453,2398346975798534291481),(454,19647221500728248306376718),(457,66796509210442440751923222),(458,26297162157928485549760538),(460,203965917265952),(464,8117553798961654112403),(468,123707944321057),(477,284753715345052498620269723679),(480,963870386419859479),(481,8634112154476527411223),(486,47524647472957889377966116950988480543),(488,9335174027361318961352),(491,7018270861774328734662755027959839),(497,131957100085276),(517,138554573144188),(518,128657893761120),(522,12618482721376321060879),(541,123709890822301),(544,9335174029561348718773),(548,1670871199909281824),(560,29319808829425377574379534),(563,8855491081260635725879),(565,623992510224929416717212721184),(578,120410819158130),(603,132506923581645),(623,14362820694),(650,37782510941167465194053654),(663,121510733349021),(666,1072180602567601174110311768096),(667,139103322218696),(668,1139547609218121885),(671,139103053611165),(674,3514711),(687,129208120270962),(689,15436898419),(691,1666451723256750181),(708,2398324453952106733582),(715,990912325082046578),(743,127558852329607),(750,67706930159792552986853409),(753,1085496717511073962),(757,819754099772031030),(761,9298244509318241452204),(780,139104060121269),(793,224307486441571),(799,16108044518),(800,139104933027954),(801,136905641074802),(802,616562451916671906465533198450),(811,1135030266030686301),(821,27808651527870649867649046),(823,1121530463137374361),(843,9003002017000365203609),(847,14315123789751604543522),(851,15089887040847405711394),(852,3449143),(855,3547451),(857,136904701190297),(859,10551929453568162258958),(868,3514655),(871,26296202859679909463449626),(876,3186983),(879,32040223802813787805122570),(902,12214255646),(904,3547457),(905,3187043),(907,215511796105318),(912,3219811),(918,3187027),(921,136905574195431),(926,1121528813870096557),(927,131957100593242),(934,711649014735487006),(939,1053968766440915078),(941,1008911880251703329),(942,1080944184179867760),(947,1646737),(948,61356343022191452939870230),(954,1053922586415644778),(955,3579060201952221806617),(956,1843405),(959,3416435),(960,3449203),(975,29319845736432572427624479),(977,1139544860908757149),(983,12765561280206010277919),(985,9335173996571838972018),(986,27808651527870649867649038),(991,9298240006262598221958),(1007,98967590625448),(1013,123708481183889),(1017,139104932503705),(1023,139103993176234),(1033,11806208973589243494429),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1067,309519467786282299260091490318),(1071,94905288935630121780789279),(1081,9298167939323516395550),(1085,1008911880251637793),(1088,127007821758663),(1100,15772000427),(1112,11879686289),(1116,1187983),(1132,2535585955985303143781221217329166),(1134,8043744286519219970071),(1138,7896044216647773003834),(1176,1139531116543623282),(1180,1974484),(1185,3383583),(1192,10551947470165694996502),(1198,1058473471284658290),(1203,8486484160886587252763),(1205,1135044010866090099),(1208,3383611),(1210,792352958149339777467081490464),(1212,616564261504849560192244039702),(1213,1736849),(1214,3547423),(1216,86441553801713007995387935),(1222,86441775180659589822799886),(1229,8043618185727237677083),(1239,19647258394216945615552526),(1246,3514721),(1249,3579082717203458818077),(1250,157786428899360),(1254,3383643),(1256,2842939),(1258,707150362641645626),(1259,37783211917454912755327005),(1263,16980386013),(1266,3383607),(1270,9187523489386238115992),(1272,26297162157928486757777430),(1277,3383639),(1279,2547999),(1280,76473561092630749182853276),(1281,139103053766856),(1288,139104932528242),(1293,1139547610090455154),(1298,139104932921458),(1304,131957100101662),(1315,16108044391),(1320,138554573168812),(1323,3383667),(1325,5050916748228279694518374927663136),(1331,309519768837001462063827255318),(1342,16174973132),(1345,129207314727054),(1348,1666466560019808306),(1352,130306356625550),(1358,139104060407989),(1376,12885426206),(1379,121510196510920),(1380,1135044010866016371),(1385,9187577554025263587538),(1393,16712106153),(1400,309504657042854804172140847118),(1404,139104597278893),(1405,26296202859679909463449614),(1406,1139547610761887858),(1418,111829881506892948957519927),(1420,1121528813870293106),(1423,14020646993489933729852),(1428,9298244509318241558704),(1435,9298212975316300472413),(1439,8855477610053501239440),(1441,1121528813870399654),(1446,10551929453568162258970),(1452,136904701657257),(1457,187),(1462,1121530462801936498),(1463,309512515282083774287235506198),(1464,837768498281513018),(1466,810742502202261534),(1467,11437373169657520209951),(1469,864790096045736000),(1472,3514715),(1480,9335174025712856998109),(1486,1558357077675171922),(1487,1121528814205984944),(1490,128658296782878),(1493,139104932921525),(1495,1040451375120064627),(1498,9150449851754554531870),(1517,1450155),(1518,10551974491763392094230),(1524,3579082699059637731350),(1534,128658297012282),(1536,9298240006267967209642),(1539,136905372786872),(1540,284753715308100463677694885914),(1542,37783101264017565484982304),(1545,124806650757288),(1556,9298280541963484373107),(1557,1139539913106604205),(1560,11806479192865622130720),(1562,11806479192865622065184),(1565,1040418382992457758),(1566,11437499272096421175318),(1568,1139539913106366621),(1571,981883686357368922),(1580,5050916748228279694518374927654944),(1583,11806208974138932191257),(1588,16712007737),(1592,131957100642400),(1597,9298140900131283918875),(1598,990912328639242394),(1609,139103993348269),(1611,1585335794821455904),(1614,129758144454826),(1625,138554170458236),(1628,128658297274458),(1637,981871590654828571),(1643,183),(1651,128658297061440),(1653,9298023790046486437952),(1654,159),(1661,193),(1666,8265123235304366096417),(1671,777474102996887604790609461278),(1673,1008911880251736097),(1681,131957100331066),(1693,96768433111182),(1694,1121528813870227632),(1696,1974477),(1698,15200680102428179562528),(1703,9187564045425672847533),(1712,139104932823221),(1713,284753715308032908034016804895),(1715,1558366973212639306),(1723,27506087995559712257204238),(1729,15772434571),(1733,8633940996796946661425),(1734,9187564043223227007144),(1737,1035933474257379361),(1738,1139547610426384498),(1739,1932094823784398922),(1740,136355146301553),(1742,176478126538784),(1743,37782510927659966658904096),(1745,131957100298294),(1751,131957100380224),(1753,9335110967620351402099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e65b88d63188d 0x1f6203dc7f30035 0x10467d88e5002a 0xa601482c4802b) (w 0x1dfc38388f11092 0x1bc44f28373026a 0xaf461e804d0d9e 0x1e416c807b002a)) (q (w 0x21c02080e3039e 0x19742b785b505f2 0x1c00d8b590cea 0x135c11240799926) (w 0x1fcc02087d30782 0x20645ba882100de 0x2d64018806d00f2 0xbe400d80071926))) (q (q (w 0x6c07a804480db 0x6c0038c9316b2 0x30c23a876880f3 0x38c07a8b71188e) (w 0x2d6417c80870082 0xc6c64980070036 0x20c07a8b748107 0x324c036831b00f2)) (q (w 0x1b600d800716b2 0x6c67d80930131 0x30ac05a4079800e 0x58454e81ad0742) (w 0x1e42f3852d083e 0x1e62ad801b000e 0x1142f488991939 0xf42041c01b0fe6)))) (q (q (q (w 0x27b402285a50bd2 0x1e46d9808300aa 0x33ec00d800700da 0x1934440404585f2) (w 0x11402ac17b15c6 0x1c03680791b66 0x2b1c56940458036 0x1e63278baf1ac2)) (q (w 0x1e42f3861901e9 0x2b4a03cc0070036 0xfa43268af9094a 0x6c44c87ff175e) (w 0xfd40bd4083800e 0x304a049c01b000e 0x1e603c80930106 0x1a3429c85c31521))) (q (q (w 0x2bec1b7812500e6 0x20e00d804d0d9e 0x20a049c7f30029 0x193c04982bd006e) (w 0x1b402280790082 0xde17c801b0062 0x9423a8d671881 0x2a240414025914a)) (q (w 0x1d243c28025057a 0x104071855b0296 0x22642f485d10826 0xc4022806d00f2) (w 0x5ac339402585f2 0x9418d87ff0107 0x9600d80071132 0x1c00d86b30029))))) (q (q (q (q (w 0x1dfc162401585f2 0x23c4424837306e2 0x30f4188804d0de2 0x15bc2da8015057a) (w 0x10407186750cba 0xfac11082f900f2 0x31a4003801b02f6 0xdc0128c130b4e)) (q (w 0x1b4018801b000e 0x2e742e84015808a 0x17a444c839f02da 0x1f4c3f986b31826) (w 0x15145c08d0f06be 0x11d43c287830d5e 0xaf4037804102de 0x11400a88191042))) (q (q (w 0x6c003803100da 0x4ec2c6401585f2 0x280c2d283f1041a 0x1c21081030142) (w 0x1ec1a240258036 0x1c00d8b591926 0x22f406b80a70fc6 0xc645382bd19f6)) (q (w 0x156c04382610081 0xaf401288ef0062 0x16d400a88a71046 0x2eac6c6401585f2) (w 0x542cf803502ce 0x5667680070036 0x1fcc5bd81a716e9 0x33b45ac8c930eb6)))) (q (q (q (w 0x54003801b19f6 0x20c6208138804b 0x1fcc1998db301fa 0x17a444c82348063) (w 0x1fcc15186b31826 0x33b443d875b1a26 0x54003801b19f6 0x6e40d487a2806b)) (q (w 0x22ea01bc64f0fe6 0x1c67d889f02de 0x9601a8024808b 0x2d6401b8c930689) (w 0x33ec00a80070036 0xc46894035804a 0x1c00d8ced0eb6 0xc601a8cfb002a))) (q (q (w 0x11d4676825d1045 0xd42ad803111de 0x16d401288a7057a 0x163a00ac0150152) (w 0x360068271088e 0x193c6b08b910cd9 0x366498b59001a 0x358429b87f301d9)) (q (w 0x15400d40259826 0x9400a8779000e 0xbe4003801b001a 0x56a006c01519f6) (w 0x3457c80258c9a 0x544ef801b002a 0x561bb8354801b 0x6c06e800d0311)))))) (q (q (q (q (q (w 0x42018c007001a 0x229c67d881900ca 0x4403289c48023 0x25aa008c8a719f6) (w 0xa240508a830afe 0x17d421085d10206 0x1c00d800d0062 0x1c006801b01ba)) (q (w 0x28414482308063 0x107c2e884530206 0x3452880070062 0x178c5ed8d3c806b) (w 0x1c00d8031006a 0xd667680648063 0x13ac4e6874f192e 0x22d4452850908ea))) (q (q (w 0xde0068cfb114e 0x302202ac0971195 0x19641888fd18f6 0xca036cc971041) (w 0xce5a682e50526 0xc84019806d1045 0x1c1c2b38c31186a 0x1b244de86a90f02)) (q (w 0xd5438086ff12e2 0x33ec02a806506ee 0x10401b82bd001a 0x1f7c16c8ced05f2) (w 0x6c6008b59047e 0xce0188007001a 0x196418826111f9 0xe423b8c0d0345)))) (q (q (q (w 0x1d643c2833d0c36 0x13415a831d0642 0x23c4410884911ba 0xaf417c804111ee) (w 0x3034224406d86ee 0x2e4284816f1056 0x1042b785b500da 0xddc2ad82bd05f2)) (q (w 0x208c05c88ee80f3 0x16d402a806500f2 0x156c15e82f90082 0x33ec0198ced00f3) (w 0x104c01b8007001a 0xce01882f90082 0xddc27589d106a9 0x302409a881b10e6))) (q (q (w 0x365a03dc475057a 0x5bc12e878310e6 0x1ec11f85cd0ab6 0x16d4682806908ea) (w 0xdc0198ced057a 0xc40068cfb0826 0xce17c8041000e 0x25f44fd84150d6d)) (q (w 0x38c2a987590e9e 0x229c284809d00f7 0x229423a800d116a 0xbe4003806f0082) (w 0x52049ccfb006a 0x9743c2881b0d5e 0x1e4682847502de 0x24c15e8ced00ca))))) (q (q (q (q (w 0x172c2e8855b047e 0x33ec03780410066 0xc400385b505f2 0x8e200ac00d0bea) (w 0x9c5f4818300ee 0xe0c67681f51032 0xc84388897d078e 0xec14c8759063a)) (q (w 0x22943dc85090226 0x227c45788a7116a 0x1c67d883b1152 0x1e452885ca804f) (w 0x10740038cfb00de 0xc400a8453004e 0xcf43194027801a 0x23f4477884900da))) (q (q (w 0xbe402088f711e2 0x6d467680268067 0x5600a8cfb08a6 0xf460386b306cd) (w 0x540378031001a 0x3162013c0070036 0x194025882310e6 0x15438b87210406)) (q (w 0x342b785b519f6 0x1046a085ff0062 0x1c00a801b00de 0x33b401382bd05f2) (w 0x5467d845f036a 0x9e2848c58802b 0x23417f81430ff5 0x22f44658ac1057a)))) (q (q (q (w 0x7e40068cfb113e 0x1c00a84210206 0x65c4074031800a 0x20c404680e30286) (w 0xda41bb8c0c807b 0xad43d4403d807a 0x208c1bb80e30d02 0xaf401e88ff1216)) (q (w 0x8c28180310022 0x33b40fc80a10082 0x174408185d500de 0x16d417c80050842) (w 0x5444c800d000e 0x10467680548023 0xbe467d889f010e 0x1ea018c011001a))) (q (q (w 0x10423a80370826 0x1424676806f1032 0xbe445388b5114a 0xde008800d000e) (w 0x1c4c33584d3062d 0x80c09a83bb01c6 0x23f4032883108ea 0xca01ec2bd122e)) (q (w 0xaf405c804d063a 0xce1bb82f90082 0x20844398475017d 0x15bc01e83770066) (w 0xbe402080151132 0xdc2da803100f2 0x1c0068011010e 0xcc411403d99f6))))))) (q (q (q (q (q (q (w 0x15bc2da803d1216 0xc4008800d000e 0x466768087006e 0x1d6418d871112e9) (w 0x22942848553180e 0x33ec44f88a7116a 0x9d42f2800d01ba 0x6c0088d4f04da)) (q (w 0xe62018c015000e 0x232c45d80450a12 0x672019ccfb117a 0x5bc3c28c070e22) (w 0x33c32b403791fa 0xf662c80270fc2 0x295c01e8b1511dd 0x30d407b87070242))) (q (q (w 0xcc01b83770026 0x104614855b0062 0x24e40df828f04ea 0x17946a7873d00de) (w 0x6c17c801101ba 0x4600a800d000e 0x40c68980b70bb9 0x140088cfb19da)) (q (w 0xd2018c0070842 0x814070403399f6 0x22e43d78d3b0e92 0x11d443d829d1036) (w 0x232c45d8ced0a12 0x3467d889f117a 0x226401880110152 0x31a41c44035802a)))) (q (q (q (w 0x81405f855b0b02 0x11d445c83771a76 0x21ec034829d10e6 0x69c44c80a91a0a) (w 0x5f469d403799da 0x208c45c80e301ae 0x2a467d887b053a 0xddc67680331132)) (q (w 0xcc15e80371216 0x6c0038cfb006a 0xc40088015001a 0x18b44eb87f88023) (w 0xc8c3ec8671021a 0x33ec44f801b0636 0x13040978236802b 0x1c1c4a189fb02fe))) (q (q (w 0x16241e4801900ea 0xa6402d838709b6 0x1fac08687b90fb2 0x15bc071801500be) (w 0x227c454883b08aa 0x11d400688b519f6 0x1bc02080ad114a 0x27417c80070022)) (q (w 0x34c1ca4015915e 0xb4c12e850d0a1e 0x206c01684750776 0x33ec45f88cb1176) (w 0x104006856f0b6a 0x1c00880ad00de 0x1f3a016c2bd05f2 0x23f4418821d08ba))))) (q (q (q (q (w 0x16d44328917125e 0x44056800d0cba 0x5401680070036 0x14c08087e0801b) (w 0x3bc3f840318172 0x20843e98475021a 0xb400680130062 0x44056806f0082)) (q (w 0x5415e82f9000e 0x33b4044400d99da 0x4422d8011001a 0x191409e83e8801b) (w 0x1efc066821b01f6 0x6240a481531b06 0x4616a855f0392 0x1c00682f90036))) (q (q (w 0x190c20483e88027 0x167c5b6895d096e 0x6c006855f0026 0x1d5a003c2f9000e) (w 0x18fa006c007091a 0x33ec6d74013800e 0xd9419c4015800e 0xb66768a308037)) (q (w 0x1c0098cfb0016 0x1dfc38380288017 0x1bc44f2837106e6 0xa615e8b77009a) (w 0x1cfc10e84530f8d 0x28c432e867506ca 0x54691800b00de 0x17dc42a890f0026)))) (q (q (q (w 0xa418d8083000e 0x15bc2fb890f10aa 0x1bc020865d0cea 0x4c00a8d230016) (w 0xa60038a3105f2 0x6c39f82e50401 0x24140cb83e30a7e 0x72451880210052)) (q (w 0x2c037804106d6 0x4c00a8d23057a 0x6e67682f9000e 0x14126831b01b5) (w 0x54c51880290156 0x1c009800b06d6 0x31c200dcced0036 0x33b451881a70086))) (q (q (w 0x6e00380150036 0x1d640d1803908d5 0x1dd415a833d014a 0x31c2fb890f1206) (w 0xddc0268321063a 0x8c08c4029857a 0x4343f34031800a 0x1401885f70052)) (q (w 0x14c05c83e30e7e 0x1bc15380410042 0xdac17c8a3102a6 0x6c20580130ade) (w 0x1c6d78d23057a 0xd3200dcced19f6 0x242fb890519da 0xc667d83a90053)))))) (q (q (q (q (q (w 0x6e003801b19da 0xce67d80030139 0x286c08d82e90881 0xd600d800705f2) (w 0xd8a01bc0071a45 0x289201cc0351b2a 0x58a01ec53f0b4a 0xc56040438006)) (q (w 0x33ec021404599f6 0x14fc229830e8087 0x10e4548404b8ece 0x62c028803a80a7) (w 0x190402585f70f8e 0xf1a01dc01b000e 0x2714383851b009e 0x1040718b4d1286))) (q (q (w 0x2154091837500de 0xec2fb83e3121e 0xd41b1803705f2 0x103400a800b000e) (w 0x5cc4bd403b800e 0x1c01d802c8097 0xc3c4988052805b 0x14c4087811f15fa)) (q (w 0x31201dc6410046 0xb4676882b00de 0x2c003803506c6 0x5c404404f8036) (w 0xdc02784e90076 0x104491891110b2 0x33ec462890500de 0xd8c0168ced1056)))) (q (q (q (w 0x6c0058007006a 0xf413d402d85f2 0x19bc50883410f66 0x33b40168d130eb6) (w 0xd8c00d864119f6 0xb6003800b006a 0x1c6cc822d0819 0xbe4022802b0086)) (q (w 0xae0098cfb000e 0xaa01acced1061 0xae0038cfb0052 0x190c29584850d2d) (w 0x1c205403b92f6 0x1dc05d403d805a 0x250c4de87c70d6e 0x1c3c09681310076))) (q (q (w 0x30c408a80810e0e 0xb4063837719f6 0x1bc02080e3121e 0x54009803d0bee) (w 0x1c00d80370056 0x97c5a6404385f2 0x1c1c03b82dd1286 0x1f1c61a89af06d2)) (q (w 0xc840de804b1b16 0x134c26880430636 0x243c063837719f6 0x17dc037804101c6) (w 0xac00a8013007a 0xbe4003801b006e 0xddc03e8c30809f 0x12c6c58d9e80a3))))) (q (q (q (q (w 0x10a025c0510636 0x12c269804f063a 0x1bc02080e319f6 0x54009803d0bee) (w 0x1c00d80370056 0x30346a2404385f2 0x33ec1e68b371286 0x17dc1bb800705f2)) (q (w 0x1f9c19180508097 0x38c025804305e6 0x17dc0378041005a 0xdc00a8013007a) (w 0x270a016c2f9000e 0x10e1bb851d181a 0x17dc0168ced1875 0x2cfa016c0130036))) (q (q (w 0x40c047803b0836 0x1400b875d07c6 0x244442c84e90046 0xbe403780411246) (w 0x260428481d4802f 0x10400b873f05ca 0xac00d82f900de 0xdc01e83770026)) (q (w 0x1c0168923002a 0x5e40288174802f 0x1fa419180d506a6 0x5401b82f9002e) (w 0x58c016803d0026 0xa40038c71005a 0x56a009c00719f6 0xe40054017890a)))) (q (q (q (w 0x8e009801b000e 0x434040831b02b1 0x136c064402999f6 0x97c06587250e62) (w 0x4b403b873f13f6 0xe2c4d78b6f0e0e 0x362c3e3832318be 0x291c2fb80c70fce)) (q (w 0x13f2015c40b06ee 0xd4c1c58121002e 0x117421d802b0fd2 0x102c1bb845519f6) (w 0x1bc02080210052 0x2c51882f90c7e 0xdc00980150046 0x20200bc0070036))) (q (q (w 0x84014801708ce 0x28c431f806f0082 0x4c00d82f919f6 0x2c0038023002a) (w 0x33b4003803119da 0x4e1a1811c8017 0x4c3f88d9d1025 0x2ed44178ba503ae)) (q (w 0x1c17c88191046 0x2c0228cfb0006 0x2c67d801f19da 0x2a009c00b08b6) (w 0x2e92009c013066a 0x33ec001801599da 0x342644017800e 0x10465c8361000a)))))))) (q (q (q (q (q (q (w 0x2e941e1897110be 0x299c676870701a2 0x4c65982f91862 0x2ff415e8cfb19ce) (w 0x15c020400d800e 0x279465c8141060e 0x30d407b8707026a 0x6e15e837705f2)) (q (w 0x1c0409880750181 0x18a007c105001e 0x6c383857b14ae 0x24643e3800f186a) (w 0xc6c15e890f10aa 0x25c43ce8b1e801f 0xaf42db85bf06aa 0x23640f081088037))) (q (q (w 0x400c877f0e9e 0x82c362894312fa 0x1a9c36c872d05ee 0xa440a340018d3e) (w 0x200cc3770482 0x2bc2000c2bd05fa 0x37c07c828100ea 0xc1c4ff82f68043)) (q (w 0x6434f80010042 0x214448687c50036 0xaf41bb800f0bf6 0x54190831d0636) (w 0x5c005845f001a 0x32cc67d8ce717fa 0x1c15880070026 0xac42fd8d928003)))) (q (q (q (w 0x1c67d80010012 0x24e2000c00b08b6 0x41b1800b00ce 0x215a004c017000e) (w 0x96c14a86df00ea 0x4d415c8359048a 0x32e459b80b310be 0x17fc48787c70012)) (q (w 0x2ff40098cb306ee 0x117c0008cfb19ce 0x60058007002e 0x217c61882fb12a1) (w 0x8f405987090d8a 0x2465c89670a12 0x32cc1bb80010bf6 0x1c6738bfd0026))) (q (q (w 0x1c051801719f6 0x600380150016 0x117c000832b0145 0xd2000c00b000e) (w 0x2667d80030026 0x208c61881d71b39 0x417c8bb5105e 0xcc0048cfb0006)) (q (w 0x2c00f8ced008a 0x26005845b19f6 0x50c4f8847118f9 0x7ac1f58c290ff6) (w 0x161c17f8005040a 0xaf404b8b4302a6 0x22f4465859f06d6 0x1bc020881b01c6))))) (q (q (q (q (w 0x23c2e7400d85f2 0x115c2978596801f 0x66a00ac0051082 0x33ac3fd8bdd0246) (w 0x145445d80150602 0x22f43dd80e3001a 0x33ec44f88cb1036 0x117c2ff80070026)) (q (w 0x3c17c806f0082 0x400580090b3e 0x11440358a7c801b 0x144ea883d002b) (w 0x30a42cf858709d2 0x24009800706d6 0x25e200bc0010016 0x142423a808b0b7a))) (q (q (w 0x20640718017114a 0x4c45688b5114e 0x81417c806f0082 0xdac2c383eb1686) (w 0x4004859f000e 0x2ca413e40178016 0x2b242578b9f0be6 0x2d340908733003a)) (q (w 0x8140a086f50d92 0x662cf836b1686 0x143a681430029 0x208c41880271042) (w 0x1bc02080170032 0x167c2c3800d001e 0x4004836b1852 0xbe4003800b0026)))) (q (q (q (w 0x1fe428e8a5a800b 0x400588b5114e 0x33ec00983010012 0x203c0718196800f) (w 0x132007c90b1062 0x147462c4015808e 0x3c00a88230fe2 0x141808007057a)) (q (w 0x1bc020801319f6 0xbe4000800b0012 0x2c6449c4005801a 0x40058009000a) (w 0x33ec00f400199da 0x2c22d80010016 0x466b88168003 0x166768cfb0006))) (q (q (w 0x1e66b80010129 0x280c3fb80431139 0x1084050820d0122 0x14c461a889c8013) (w 0xe343ac87f70e22 0x22e43db802f0532 0x284281800900e6 0x223c44b84210206)) (q (w 0x5141c940099b46 0x652005c3411ac2 0x17ac44c8c931162 0x19c43368ae30016) (w 0x114c3b383e90c9a 0x35842f5400d902e 0x2d640e48c930a7e 0x310435985ea801f)))))) (q (q (q (q (q (w 0x1e7c07f850300fe 0x205c4428cfb110e 0x1bc020888d08ea 0xd243eb40138002) (w 0x31043bb86730bd6 0x113411883eb0afe 0x3a400780130826 0x266c0208475001a)) (q (w 0x368c44b85f7111e 0x205c004806f111a 0x1c67d8887110a 0x3d2006c001000a) (w 0x156c16f400b8016 0x10b4007877f02e2 0x3a436284d309a2 0x263423087b51aee))) (q (q (w 0x2c00680731172 0x223c448865d0cea 0x368c02084751336 0x24037888d0bee) (w 0x33ec4438885102e 0x444b8007000a 0x30340308c34801b 0x3444e83770a12)) (q (w 0x223c40b8009111a 0x33ec4438885112e 0x33b466b80070002 0x440008da28013) (w 0x335c00280070012 0x2802002c001013e 0x332c29b800b004a 0x205c0018455110a)))) (q (q (q (w 0x1c4446847519f6 0x1bc26f80850256 0x260008005000e 0x144c3a489cd0a69) (w 0x2234004889d07ae 0x205c095800300e2 0x1fdc4428cfb110e 0x1c03784df010a)) (q (w 0x368c6768001000a 0x404f8cd70002 0x1e2288058800b 0xd8426484831071) (w 0x124446851501a2 0x142407381168013 0x1c446899b08ea 0x22741bb800909be))) (q (q (w 0x158c6c18887110a 0x419a809b07d2 0x1467d800308a2 0x1e000888f102e) (w 0x1c184803f1119 0x22744428887111e 0x205c0018451066a 0x116c000800519f6)) (q (w 0x172003cced000a 0x221c0028009866a 0x1c000888519f6 0xe001870c800f) (w 0x1e0008cfb000e 0x1e003800104c9 0x221c00280090005 0x1c000888519f6))))) (w 0x2d8c000809f19ae 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h103 h104 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z910 82),(R u34 Z1801 34),(R u55 Z2860 55)⟩,⟨⟨Z332,(R Z4032 u23 23),Z332,Z332⟩,Z1156,Z2093,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨(R (R Z748 u31 31) u47 47),Z1514,Z2624,Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3971,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u103 Z1892 103),Z2948⟩,⟨⟨(R u104 Z399 104),Z4051,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1212,(R u34 Z2128 34),Z3324⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,Z1399,Z2356,Z3642⟩,⟨Z784,Z1547,Z2679,Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3988,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1032,(R u104 (R u98 Z1944 98) 104),Z2992⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,(R (R Z2196 u47 47) u59 59),Z3456⟩,⟨Z650,Z1436,Z2376,Z3735⟩,⟨Z807,(R Z1627 u31 31),(R u55 Z2716 55),Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R u104 Z2051 104),Z3087⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,(R u18 Z1299 18),Z2240,Z3524⟩,⟨Z694,(R u95 Z1476 95),(R (R Z2537 u97 97) u114 114),Z3773⟩,⟨Z828,(R u34 (R Z1729 u2 2) 34),Z2781,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R u104 (R u98 Z1826 98) 104),(R u104 Z2897 104)⟩,⟨⟨(R u103 Z336 103),Z4036,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u95 Z1169 95),Z2100,Z3223⟩,⟨⟨Z588,Z4139,Z588,Z588⟩,(R u95 Z1368 95),Z2332,Z3615⟩,⟨(R u95 Z756 95),Z1532,(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,(R u98 Z2152 98),Z3333⟩,⟨⟨Z626,Z4161,Z626,Z626⟩,Z1404,Z2361,Z3661⟩,⟨Z788,(R u127 (R u95 Z1588 95) 127),Z2690,Z3879⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3997,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u104 (R u103 Z1988 103) 104),Z2998⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,Z1271,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3465⟩,⟨Z654,Z1440,Z2381,Z3741⟩,⟨Z813,(R (R Z1631 u31 31) u64 64),Z2745,Z3914⟩⟩,⟨⟨⟨Z275,(R Z4017 u23 23),Z275,Z275⟩,(R u18 Z1094 18),(R u104 Z2055 104),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,(R u82 Z1319 82),Z2276,Z3553⟩,⟨Z702,(R u95 Z1487 95),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3961,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z952,(R u98 Z1841 98),Z2912⟩,⟨⟨(R u103 Z345 103),Z4042,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1196,Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,Z1375,Z2338,Z3619⟩,⟨(R Z772 u111 111),Z1536,Z2647,Z3860⟩⟩,⟨⟨⟨Z139,Z3980,Z139,Z139⟩,(R u82 Z997 82),(R u34 Z1922 34),Z2969⟩,⟨⟨(R u1 Z426 1),Z4062,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1228,(R Z2166 u108 108),Z3341⟩,⟨⟨Z632,Z4165,Z632,Z632⟩,Z1413,Z2365,Z3706⟩,⟨Z792,(R u127 (R u95 Z1595 95) 127),(R Z2697 u114 114),Z3897⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4005,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u104 (R u103 Z2040 103) 104),Z3007⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1282,Z2224,Z3491⟩,⟨Z659,Z1452,(R (R Z2458 u47 47) u64 64),Z3759⟩,⟨Z817,(R u95 Z1638 95),(R (R Z2750 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4023 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),Z2064,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3574⟩,⟨Z718,Z1501,(R u55 Z2595 55),Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1778 103),(R Z2802 u114 114),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3965,(R u1 Z100 1),(R u1 Z100 1)⟩,Z963,(R Z1875 u39 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z378 u40 40),Z4047,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1202,(R Z2116 u97 97),Z3318⟩,⟨⟨(R Z614 u108 108),Z4153,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1391 u123 123),Z2343,Z3635⟩,⟨Z780,Z1541,Z2664,Z3866⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R u82 Z1010 82),(R u98 Z1937 98),Z2978⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨Z638,Z1427,Z2370,Z3722⟩,⟨Z796,(R u95 Z1600 95),(R u55 Z2703 55),Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4009,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u104 (R u103 Z2044 103) 104),(R Z3016 u114 114)⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,Z1288,Z2231,Z3498⟩,⟨Z667,(R (R Z1471 u31 31) u61 61),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3764⟩,⟨Z821,(R u34 (R u1 Z1666 1) 34),Z2767,Z3924⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),(R Z4028 u23 23),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u82 Z1119 82),Z2083,Z3196⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,Z1341,(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨Z722,Z1507,(R u55 Z2606 55),Z3823⟩,⟨(R u82 Z902 82),(R u103 Z1791 103),(R u63 (R u55 Z2811 55) 63),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1802 34),(R u55 Z2863 55)⟩,⟨⟨(R u103 Z333 103),(R Z4033 u23 23),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u95 Z1157 95),Z2094,Z3220⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,(R (R Z1364 u31 31) u59 59),Z2329,Z3596⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,Z2630,Z3840⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3972,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),(R u103 Z1893 103),Z2958⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,Z1214,(R u34 Z2131 34),Z3325⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,Z1400,Z2357,Z3644⟩,⟨Z785,Z1548,Z2680,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3991,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1043,(R u98 Z1948 98),Z2994⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,Z2211,Z3460⟩,⟨Z651,Z1437,Z2377,Z3737⟩,⟨Z810,(R (R Z1628 u31 31) u64 64),Z2732,Z3909⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R u104 Z2052 104),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z531,Z4118,Z531,Z531⟩,(R u18 Z1303 18),Z2242,Z3525⟩,⟨Z695,Z1478,(R (R Z2538 u97 97) u114 114),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2782,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u23 23),(R u98 Z1828 98),(R u104 Z2901 104)⟩,⟨⟨(R u103 Z341 103),Z4039,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u95 Z1172 95),Z2102,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z590,Z4140,Z590,Z590⟩,Z1370,Z2333,Z3616⟩,⟨(R u95 Z762 95),Z1533,(R Z2643 u119 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),Z1905,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,(R u98 Z2160 98),Z3335⟩,⟨⟨Z628,Z4162,Z628,Z628⟩,Z1406,Z2362,Z3670⟩,⟨Z789,(R u127 (R u95 Z1589 95) 127),Z2691,Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3998,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,(R u104 (R u103 Z1991 103) 104),Z3001⟩,⟨⟨Z489,Z4078,Z489,Z489⟩,Z1274,(R (R Z2220 u108 108) u123 123),Z3467⟩,⟨Z656,Z1441,Z2435,Z3745⟩,⟨Z814,(R u95 Z1633 95),(R (R Z2747 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨Z287,(R Z4018 u23 23),Z287,Z287⟩,(R u18 Z1095 18),(R u104 Z2056 104),Z3112⟩,⟨⟨Z543,Z4122,Z543,Z543⟩,(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨Z703,Z1490,(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2789,Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3962,Z88,Z88⟩,Z953,Z1852,Z2922⟩,⟨⟨(R u103 Z346 103),Z4044,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1197,(R Z2112 u97 97),(R Z3228 u125 125)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,(R u95 Z1378 95),Z2339,Z3620⟩,⟨Z777,Z1538,Z2652,Z3861⟩⟩,⟨⟨⟨Z160,(R Z3981 u23 23),Z160,Z160⟩,(R u82 Z998 82),(R u34 Z1924 34),Z2971⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1229,Z2170,Z3359⟩,⟨⟨Z633,Z4166,Z633,Z633⟩,Z1420,Z2367,Z3716⟩,⟨Z793,(R u127 (R u95 Z1597 95) 127),(R Z2699 u114 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R u104 (R u103 Z2041 103) 104),Z3010⟩,⟨⟨Z513,Z4091,Z513,Z513⟩,Z1283,Z2228,Z3493⟩,⟨Z663,Z1453,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3760⟩,⟨Z818,(R u95 Z1640 95),(R (R Z2752 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨Z300,(R Z4024 u23 23),Z300,Z300⟩,(R u82 Z1113 82),Z2070,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z548,Z4127,Z548,Z548⟩,(R u82 Z1332 82),Z2307,Z3575⟩,⟨Z719,Z1502,(R u55 Z2600 55),Z3818⟩,⟨(R u18 Z890 18),Z1780,(R Z2804 u114 114),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3966,(R u1 Z102 1),(R u1 Z102 1)⟩,Z964,(R u103 Z1880 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u104 Z386 104),Z4048,(R u104 Z386 104),(R u104 Z386 104)⟩,(R Z1205 u23 23),Z2117,Z3319⟩,⟨⟨(R Z615 u108 108),Z4154,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1394,Z2344,Z3637⟩,⟨Z781,Z1542,Z2667,Z3868⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u82 Z1011 82),(R u98 Z1938 98),Z2989⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,(R Z2192 u47 47),Z3437⟩,⟨Z645,Z1430,Z2371,Z3724⟩,⟨Z797,Z1606,(R u55 Z2704 55),Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u104 (R u103 Z2045 103) 104),(R Z3017 u114 114)⟩,⟨⟨Z524,Z4099,Z524,Z524⟩,(R u18 Z1290 18),Z2232,Z3500⟩,⟨Z668,(R (R Z1473 u31 31) u61 61),Z2488,Z3765⟩,⟨Z822,(R u34 (R u1 Z1668 1) 34),Z2768,Z3925⟩⟩,⟨⟨⟨Z328,(R Z4029 u23 23),Z328,Z328⟩,(R u82 Z1120 82),Z2086,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1344,(R Z2324 u111 111),Z3589⟩,⟨Z723,Z1509,(R u55 Z2607 55),Z3829⟩,⟨(R u82 Z903 82),Z1792,(R u63 (R u55 Z2817 55) 63),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R u34 Z1813 34),(R u55 Z2866 55)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R u95 Z1160 95),Z2096,Z3221⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,(R (R Z1366 u31 31) u59 59),Z2330,Z3613⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,Z2636,Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),(R u103 Z1894 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,Z1215,(R u98 Z2148 98),Z3327⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1401,Z2358,Z3651⟩,⟨Z786,(R u127 (R u95 Z1583 95) 127),Z2681,Z3877⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3995,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1046 u23 23),(R u98 Z1950 98),Z2995⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1265,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3462⟩,⟨Z652,Z1438,Z2378,Z3738⟩,⟨Z811,(R (R Z1629 u31 31) u64 64),Z2733,Z3912⟩⟩,⟨⟨⟨Z244,Z4015,Z244,Z244⟩,(R u18 Z1088 18),(R u104 Z2053 104),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z532,Z4119,Z532,Z532⟩,(R u18 Z1305 18),Z2243,Z3546⟩,⟨Z700,(R u95 Z1484 95),(R (R Z2539 u97 97) u114 114),Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2783,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,(R u104 (R u98 Z1837 98) 104),(R u104 Z2904 104)⟩,⟨⟨(R u103 Z342 103),Z4040,(R u103 Z342 103),(R u103 Z342 103)⟩,(R Z1178 u119 119),Z2103,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z593,Z4141,Z593,Z593⟩,(R u95 Z1372 95),Z2335,Z3617⟩,⟨(R u95 Z764 95),Z1534,(R (R Z2645 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u34 Z1910 34),Z2965⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,(R u98 Z2161 98),Z3337⟩,⟨⟨Z630,Z4163,Z630,Z630⟩,Z1407,Z2363,Z3697⟩,⟨Z790,(R u127 (R u95 Z1592 95) 127),Z2693,Z3895⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3999,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3003⟩,⟨⟨Z497,Z4081,Z497,Z497⟩,Z1277,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3488⟩,⟨Z657,Z1442,Z2448,Z3756⟩,⟨Z815,(R u95 Z1634 95),(R (R Z2748 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨Z288,(R Z4019 u23 23),Z288,Z288⟩,(R u82 Z1103 82),(R u104 Z2057 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3560⟩,⟨Z705,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1769 u39 39),Z2793,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3963 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z961,Z1861,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z347,Z4045,Z347,Z347⟩,Z1199,(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,(R u95 Z1379 95),Z2341,Z3632⟩,⟨Z778,Z1539,Z2655,Z3863⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3982 u23 23),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),(R u104 (R u98 Z1932 98) 104),Z2972⟩,⟨⟨(R u65 Z440 65),Z4064,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1234,Z2174,Z3385⟩,⟨⟨Z634,Z4167,Z634,Z634⟩,Z1424,Z2368,Z3718⟩,⟨Z794,(R u127 (R u95 Z1598 95) 127),Z2700,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4007,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,(R u104 (R u103 Z2042 103) 104),(R Z3013 u114 114)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,Z1286,Z2229,Z3495⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3762⟩,⟨Z819,(R Z1658 u128 128),Z2753,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z302,(R Z4025 u23 23),Z302,Z302⟩,(R u82 Z1114 82),Z2076,Z3177⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R u82 Z1334 82),Z2309,Z3578⟩,⟨Z720,Z1503,(R u55 Z2601 55),Z3820⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1789 103),(R Z2805 u114 114),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3967,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R u103 Z1881 103),Z2946⟩,⟨⟨Z393,Z4049,Z393,Z393⟩,Z1210,(R u34 Z2119 34),Z3321⟩,⟨⟨(R Z616 u108 108),Z4155,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1395,Z2345,Z3639⟩,⟨Z782,Z1545,Z2670,Z3873⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),(R u104 (R u98 Z1942 98) 104),Z2990⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨Z646,Z1432,Z2374,Z3730⟩,⟨Z804,Z1617,(R u55 Z2712 55),Z3904⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4011,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u104 (R u103 Z2046 103) 104),Z3071⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,(R u18 Z1293 18),Z2233,Z3505⟩,⟨Z670,(R u95 Z1474 95),Z2511,Z3767⟩,⟨Z824,(R u34 (R u1 Z1669 1) 34),Z2773,Z3926⟩⟩,⟨⟨⟨(R u103 Z330 103),(R Z4030 u23 23),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1121 82),Z2089,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z559,Z4132,Z559,Z559⟩,Z1349,(R (R Z2325 u111 111) u125 125),Z3591⟩,⟨Z724,Z1510,(R u55 Z2613 55),Z3833⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R Z1824 u40 40),(R (R Z2885 u40 40) u64 64)⟩,⟨⟨(R u103 Z335 103),Z4035,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u95 Z1166 95),Z2097,Z3222⟩,⟨⟨Z571,Z4138,Z571,Z571⟩,(R (R Z1367 u31 31) u59 59),Z2331,Z3614⟩,⟨(R u95 Z753 95),Z1529,(R (R Z2641 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),Z1898,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u98 Z2151 98),Z3328⟩,⟨⟨Z624,Z4160,Z624,Z624⟩,Z1403,Z2359,Z3654⟩,⟨Z787,(R u127 (R u95 Z1586 95) 127),Z2682,Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3996,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1053,(R u104 (R u103 Z1985 103) 104),Z2997⟩,⟨⟨(R Z483 u2 2),Z4076,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1268,(R (R Z2218 u108 108) u111 111),Z3463⟩,⟨Z653,Z1439,Z2379,Z3739⟩,⟨Z812,(R (R Z1630 u31 31) u64 64),Z2736,Z3913⟩⟩,⟨⟨⟨Z262,Z4016,Z262,Z262⟩,(R u18 Z1089 18),(R u104 Z2054 104),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z539,Z4120,Z539,Z539⟩,(R u82 Z1316 82),Z2247,Z3547⟩,⟨Z701,(R u95 Z1485 95),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2787,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u104 (R u98 Z1838 98) 104),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u103 Z344 103),Z4041,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1182,Z2106,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z594,Z4143,Z594,Z594⟩,(R u95 Z1373 95),Z2337,Z3618⟩,⟨(R u95 Z767 95),Z1535,(R (R Z2646 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u34 Z1911 34),Z2966⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1226,(R u98 Z2163 98),Z3339⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,Z1412,Z2364,Z3704⟩,⟨Z791,(R u127 (R u95 Z1594 95) 127),(R Z2696 u114 114),Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,(R u104 (R u103 Z2039 103) 104),Z3004⟩,⟨⟨Z498,Z4083,Z498,Z498⟩,Z1280,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z658,Z1447,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3758⟩,⟨Z816,(R u95 Z1635 95),(R Z2749 u119 119),Z3917⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4020 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),(R u104 Z2063 104),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3572⟩,⟨Z714,Z1500,Z2594,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1777 103),Z2794,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3964,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,Z1872,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,Z1200,(R Z2115 u97 97),Z3317⟩,⟨⟨(R Z613 u108 108),Z4151,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1381,Z2342,Z3633⟩,⟨Z779,Z1540,Z2656,Z3864⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u82 Z1009 82),(R u98 Z1936 98),Z2977⟩,⟨⟨(R u65 Z441 65),Z4065,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2185,Z3399⟩,⟨Z637,Z1426,Z2369,Z3719⟩,⟨Z795,(R u127 (R u95 Z1599 95) 127),(R u55 Z2701 55),Z3901⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,(R u104 (R u103 Z2043 103) 104),(R Z3015 u114 114)⟩,⟨⟨Z519,Z4095,Z519,Z519⟩,Z1287,Z2230,Z3496⟩,⟨Z665,(R (R Z1470 u31 31) u61 61),(R (R Z2461 u40 40) u64 64),Z3763⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),Z2755,Z3923⟩⟩,⟨⟨⟨Z305,(R Z4026 u23 23),Z305,Z305⟩,(R u82 Z1115 82),Z2080,Z3194⟩,⟨⟨Z556,Z4129,Z556,Z556⟩,Z1337,Z2320,Z3579⟩,⟨Z721,Z1504,Z2604,Z3821⟩,⟨(R u82 Z901 82),(R u103 Z1790 103),(R u63 (R u55 Z2808 55) 63),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,Z1886,Z2947⟩,⟨⟨(R u104 Z395 104),Z4050,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1211,(R u34 Z2125 34),Z3323⟩,⟨⟨(R Z617 u108 108),Z4156,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1398,Z2351,Z3641⟩,⟨Z783,Z1546,Z2678,Z3874⟩⟩,⟨⟨⟨Z194,Z3987,Z194,Z194⟩,Z1023,(R u104 (R u98 Z1943 98) 104),Z2991⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R (R Z2195 u47 47) u59 59),Z3452⟩,⟨Z648,Z1433,Z2375,Z3733⟩,⟨Z805,Z1620,(R u55 Z2713 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),(R u104 (R u103 Z2047 103) 104),Z3085⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,(R u18 Z1297 18),Z2235,Z3521⟩,⟨Z674,(R u95 Z1475 95),Z2525,Z3769⟩,⟨Z827,(R u34 Z1719 34),Z2776,Z3929⟩⟩,⟨⟨⟨Z331,(R Z4031 u23 23),Z331,Z331⟩,Z1126,Z2091,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z561,Z4133,Z561,Z561⟩,(R Z1362 u31 31),(R (R Z2326 u111 111) u125 125),Z3593⟩,⟨(R (R Z747 u31 31) u47 47),Z1513,Z2623,Z3835⟩,⟨(R u82 Z907 82),Z1799,Z2859,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
