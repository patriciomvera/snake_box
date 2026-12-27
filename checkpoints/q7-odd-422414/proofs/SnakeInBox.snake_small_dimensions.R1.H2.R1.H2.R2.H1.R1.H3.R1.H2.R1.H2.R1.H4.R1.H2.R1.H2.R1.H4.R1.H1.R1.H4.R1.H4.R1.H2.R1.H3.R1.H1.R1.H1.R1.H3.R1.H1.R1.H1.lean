import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 53332555817037) (lf 123155772080156)) (node (lf 113810124955783) (lf 9150418326558640242840) (lf 1941613) (lf 131953878499386)) (node (lf 119307280507017) (lf 8486430125394151096454) (lf 1990875) (lf 119307280507017)) (node (lf 53328528793625) (lf 123709085524113) (lf 3490145) (lf 53328528793625))) (node (node (lf 13355786375) (lf 100617462112403) (lf 139103322218653) (lf 10604068894)) (node (lf 1812111379) (lf 106115557187765) (lf 1974385) (lf 1876163)) (node (lf 50031738740763) (lf 58829979639883) (lf 3227907) (lf 50031738740763)) (node (lf 1466531) (lf 7852433429) (lf 3375485) (lf 1466531))) (node (node (lf 2885787659) (lf 12685058197) (lf 15101264080) (lf 16241680498)) (node (lf 86321931657363) (lf 1441187618644951072) (lf 16443662563) (lf 123159932829786)) (node (lf 8043618171440365453450) (lf 15906513101) (lf 3490079) (lf 8043618171440365453450)) (node (lf 1035920284480454790) (lf 14497235094) (lf 123154966773776) (lf 1035920284480454790))) (node (node (lf 95118293049483) (lf 1515577) (lf 127558852591782) (lf 16912449582)) (node (lf 10268893319) (lf 1745091) (lf 9298262528114529304756) (lf 16913309820)) (node (lf 17044242358287) (lf 62128917192783) (lf 3506497) (lf 17044242358287)) (node (lf 7315234829) (lf 123709622493337) (lf 119856968712216) (lf 7315234829)))) (node (node (node (lf 1597575) (lf 132503030833297) (lf 68725987057693) (lf 136349911810076)) (node (lf 1187857) (lf 1414163272303001626) (lf 132507057627309) (lf 113262583201856)) (node (lf 119309428007049) (lf 14027399367) (lf 2072701) (lf 119309428007049)) (node (lf 18143888220177) (lf 8855378520966094717072) (lf 3260781) (lf 18143888220177))) (node (node (lf 11208417415) (lf 133602945163411) (lf 9298167940976811344028) (lf 12482723875)) (node (lf 10403094675) (lf 106115557138589) (lf 132507057856721) (lf 16107724912)) (node (lf 120407194837147) (lf 120410282221707) (lf 3547567) (lf 120407194837147)) (node (lf 1482915) (lf 14295916693) (lf 3539325) (lf 1482915))) (node (node (lf 10403029131) (lf 1499191) (lf 860261) (lf 12482723886)) (node (lf 117110136348821) (lf 12953551032) (lf 134706483585203) (lf 138553095848026)) (node (lf 103914386186389) (lf 15906480269) (lf 3309875) (lf 103914386186389)) (node (lf 12416524455) (lf 1777753) (lf 131951059927056) (lf 12416524455))) (node (node (lf 918828891648401546) (lf 66524816023577) (lf 136905372803303) (lf 113261912113206)) (node (lf 12282159251) (lf 1745101) (lf 1693419988130136120) (lf 16107044970)) (node (lf 87421577519247) (lf 132505178595533) (lf 3260741) (lf 87421577519247)) (node (lf 15906250925) (lf 9150593986187708924056) (lf 10201415704) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 132504104607889) (lf 123709890977949) (lf 102265185058846)) (node (lf 97316510998665) (lf 12685107355) (lf 925775) (lf 126456722931776)) (node (lf 972878684850667656) (lf 14564335817) (lf 1711436585126035516) (lf 972878684850667656)) (node (lf 53328528777233) (lf 16309199059) (lf 3252619) (lf 53328528777233))) (node (node (lf 110510650499207) (lf 7852171285) (lf 53332555800609) (lf 13825064995)) (node (lf 12013723795) (lf 139101174472861) (lf 132506990739632) (lf 119860592590926)) (node (lf 120407060603019) (lf 7315497035) (lf 3375385) (lf 120407060603019)) (node (lf 1482925) (lf 16443482325) (lf 86871082516496) (lf 1482925))) (node (node (lf 13624270987) (lf 1396146124410372118) (lf 1941733) (lf 14630469678)) (node (lf 17044108140563) (lf 680003) (lf 1099011914909499570) (lf 131956428636256)) (node (lf 846763051944411276) (lf 114912858267791) (lf 3522871) (lf 846763051944411276)) (node (lf 15637815465) (lf 14564368537) (lf 86871619387416) (lf 15637815465))) (node (node (lf 43433863553039) (lf 106115288719513) (lf 136904835915945) (lf 105565599039546)) (node (lf 12282159239) (lf 13893181639) (lf 136904835801273) (lf 136355548954736)) (node (lf 10671538318) (lf 114912858284177) (lf 3391835) (lf 10671538318)) (node (lf 8707709976289488486540) (lf 1558295504352788506) (lf 86871887822876) (lf 8707709976289488486540)))) (node (node (node (lf 2617319431) (lf 63225610002451) (lf 139103322218709) (lf 119857371365406)) (node (lf 7674638247921714299016) (lf 68723839311931) (lf 876591) (lf 138551351017536)) (node (lf 50029859676187) (lf 14564270217) (lf 139104664527037) (lf 50029859676187)) (node (lf 53330676293657) (lf 16309182611) (lf 3449251) (lf 53330676293657))) (node (node (lf 110511187435657) (lf 16443154611) (lf 1585320401054597152) (lf 1876131)) (node (lf 14161436819) (lf 9298010295745849426076) (lf 1085497268139327664) (lf 13825294414)) (node (lf 120407194820747) (lf 14832738507) (lf 3522845) (lf 120407194820747)) (node (lf 1368103) (lf 14564253847) (lf 105562780467216) (lf 1368103))) (node (node (lf 9887797121270329483274) (lf 101167352135846) (lf 128108608413863) (lf 868398)) (node (lf 10268893331) (lf 1859779) (lf 139104933028053) (lf 1876074)) (node (lf 8117414155484147122316) (lf 114363102478478) (lf 3522875) (lf 8117414155484147122316)) (node (lf 32438747504683) (lf 16711885001) (lf 102264782405656) (lf 32438747504683))) (node (node (lf 87420906365063) (lf 106115288604825) (lf 8855486620552901755048) (lf 123157785346106)) (node (lf 84628054252200188107210760) (lf 15503843527) (lf 136904768684216) (lf 84628054252200188107210760)) (node (lf 35736342749213) (lf 132506252353741) (lf 3318163) (lf 35736342749213)) (node (lf 3154468879) (lf 14698569883) (lf 105563585773596) (lf 3154468879))))) (node (node (node (node (lf 1138823) (lf 62126769446929) (lf 68725987057755) (lf 15369207836)) (node (lf 711647915559436422) (lf 9150449853405299277976) (lf 110016382146554406048989228) (lf 136351925076026)) (node (lf 119309428007063) (lf 7047094345) (lf 1990843) (lf 119309428007063)) (node (lf 35736342749201) (lf 132505178546321) (lf 3514795) (lf 35736342749201))) (node (node (lf 10134610055) (lf 133602945179827) (lf 139103053717661) (lf 131951999451166)) (node (lf 3422724115) (lf 106115557187757) (lf 7584194665) (lf 15436636262)) (node (lf 87421711769747) (lf 99740291179273090748661770) (lf 3293443) (lf 87421711769747)) (node (lf 1859747) (lf 14564368595) (lf 3391869) (lf 1859747))) (node (node (lf 1812062219) (lf 16443220149) (lf 123709823844560) (lf 16644333688)) (node (lf 117108257235091) (lf 106115557171377) (lf 16443662547) (lf 15369715802)) (node (lf 8043618172539877081226) (lf 14027432077) (lf 3522847) (lf 8043618172539877081226)) (node (lf 1035927981061849222) (lf 118761350283414) (lf 15369109520) (lf 1035927981061849222))) (node (node (lf 112710479093899) (lf 35737953558553) (lf 127008761233574) (lf 102266795671606)) (node (lf 12282175639) (lf 1679561) (lf 9298276040562678857908) (lf 15435907174)) (node (lf 1288047087694594070) (lf 53331750412305) (lf 3522881) (lf 1288047087694594070)) (node (lf 15906218155) (lf 136904298930377) (lf 123155503644696) (lf 15906218155)))) (node (node (node (lf 1204363) (lf 106114751733905) (lf 123709890978005) (lf 138548935098396)) (node (lf 97316511015049) (lf 1414163272302936090) (lf 1135037413527748780) (lf 119859653066816)) (node (lf 828746454143238280) (lf 14564270279) (lf 1711436585663037532) (lf 828746454143238280)) (node (lf 35736342732825) (lf 8855446076609772716176) (lf 3309933) (lf 35736342732825))) (node (node (lf 13355901063) (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 12483584058)) (node (lf 12013707411) (lf 139101174472885) (lf 132507057856689) (lf 16241942642)) (node (lf 102814874558611) (lf 120410416439435) (lf 3244301) (lf 102814874558611)) (node (lf 1417385) (lf 14832836821) (lf 3383707) (lf 1417385))) (node (node (lf 13624254603) (lf 1396146674501828646) (lf 893029) (lf 12885426222)) (node (lf 954862087250813074) (lf 12953551024) (lf 16309313747) (lf 15369764960)) (node (lf 121506572230805) (lf 8707854109071898132620) (lf 3359031) (lf 121506572230805)) (node (lf 15637749927) (lf 66526963769369) (lf 136349106503696) (lf 15637749927))) (node (node (lf 918828892453707914) (lf 106115288719541) (lf 132506789404873) (lf 12214681654)) (node (lf 100615985488007) (lf 1876173) (lf 1693419987324829752) (lf 16241279082)) (node (lf 87421510402190) (lf 114912858316945) (lf 3293509) (lf 87421510402190)) (node (lf 12684992653) (lf 1558296054712647754) (lf 131951596797976) (lf 12684992653)))) (node (node (node (lf 1597587) (lf 1080961228892078224) (lf 121510733455517) (lf 105563719991326)) (node (lf 114910844559497) (lf 12550824091) (lf 925743) (lf 12885770304)) (node (lf 972878684850651272) (lf 15638077641) (lf 16980549853) (lf 972878684850651272)) (node (lf 53330676293661) (lf 14295916691) (lf 3375481) (lf 53330676293661))) (node (node (lf 92919001325703) (lf 12416622771) (lf 1585320401323098192) (lf 13825761358)) (node (lf 14161207443) (lf 139100905971869) (lf 1085497268139327664) (lf 123159127523406)) (node (lf 102815008776339) (lf 6241787981) (lf 3490073) (lf 102815008776339)) (node (lf 1876141) (lf 14832803989) (lf 10939924496) (lf 1876141))) (node (node (lf 13624369291) (lf 101717107957927) (lf 2007269) (lf 15033172014)) (node (lf 17044108140551) (lf 1630403) (lf 68727597867123) (lf 138553498501216)) (node (lf 990878240020267148) (lf 113813078204559) (lf 3359035) (lf 990878240020267148)) (node (lf 12416524425) (lf 15101272265) (lf 10939990040) (lf 12416524425))) (node (node (lf 43433863667727) (lf 136902151184567) (lf 136905372803273) (lf 13087752250)) (node (lf 6715326495144419672198) (lf 127007486189767) (lf 136905574121688) (lf 138554572243056)) (node (lf 87421510402190) (lf 132506252353743) (lf 3440987) (lf 87421510402190)) (node (lf 3288719403) (lf 121510733439179) (lf 10940022812) (lf 3288719403)))) (node (node (node (lf 2617368583) (lf 92487031301390908245950482) (lf 123709890928797) (lf 123155906297886)) (node (lf 936845489248256140) (lf 68723570860077) (lf 843855) (lf 13826023502)) (node (lf 50029725442067) (lf 15638012041) (lf 1139544861982818492) (lf 50029725442067)) (node (lf 53330676293649) (lf 8929206032956583854226) (lf 3506553) (lf 53330676293649))) (node (node (lf 110512261243017) (lf 12685090997) (lf 123709823844560) (lf 15436374118)) (node (lf 7748434236364146507923) (lf 1581121) (lf 1990771) (lf 131955220676686)) (node (lf 120409073901723) (lf 15906480331) (lf 3359007) (lf 120409073901723)) (node (lf 127005875314855) (lf 14161600663) (lf 13087408144) (lf 127005875314855))) (node (node (lf 86321394720907) (lf 101167352135830) (lf 127008828350631) (lf 16107044910)) (node (lf 87421443301511) (lf 11953940565911115726914) (lf 139104933028021) (lf 16108003440)) (node (lf 990895282651824268) (lf 114363102445710) (lf 3375425) (lf 990895282651824268)) (node (lf 58827831894059) (lf 14564270233) (lf 105563317338136) (lf 58827831894059))) (node (node (lf 113809185431687) (lf 136902151184553) (lf 9150634525732254580904) (lf 12483076154)) (node (lf 101715094462613) (lf 13893165191) (lf 2072819) (lf 101715094462613)) (node (lf 53328528793629) (lf 123709085556881) (lf 3375457) (lf 53328528793629)) (node (lf 1450033) (lf 990912328639266970) (lf 13087506460) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 106114751766673) (lf 53332555816989) (lf 10469851164)) (node (lf 927820697673220230) (lf 1531963) (lf 139104396091597) (lf 138550948364346)) (node (lf 101715094446217) (lf 5436416009) (lf 1794235) (lf 101715094446217)) (node (lf 53328528793617) (lf 132506252353681) (lf 3539297) (lf 53328528793617))) (node (node (lf 11208351879) (lf 102816619585683) (lf 139103053652125) (lf 138549069316126)) (node (lf 3422773267) (lf 106115557187741) (lf 7584194641) (lf 868419)) (node (lf 87421711769739) (lf 120410416455883) (lf 3449251) (lf 87421711769739)) (node (lf 1384611) (lf 14832804051) (lf 3416479) (lf 1384611))) (node (node (lf 5033385995) (lf 16443154581) (lf 1035953273856082082) (lf 16912769148)) (node (lf 99516339658901) (lf 106115490054320) (lf 16443662515) (lf 14630600794)) (node (lf 85837127663781805736280084) (lf 15906611405) (lf 3162419) (lf 85837127663781805736280084)) (node (lf 7046766601) (lf 14497136790) (lf 126453501706256) (lf 7046766601))) (node (node (lf 95118293082253) (lf 66524816023607) (lf 1908841) (lf 105565330604086)) (node (lf 100615985488019) (lf 1745097) (lf 2039929) (lf 131956831289446)) (node (lf 1288047087694594062) (lf 62128917192721) (lf 3547567) (lf 1288047087694594062)) (node (lf 12685025453) (lf 123709622395033) (lf 15369175064) (lf 12685025453)))) (node (node (node (lf 1335435) (lf 132504104607913) (lf 123709890977997) (lf 10940039198)) (node (lf 114908697059465) (lf 1414162721943142426) (lf 925803) (lf 123158187999296)) (node (lf 972861642219094152) (lf 15638012103) (lf 1711436585663037500) (lf 972861642219094152)) (node (lf 53328528777241) (lf 1728595) (lf 3285391) (lf 53328528777241))) (node (node (lf 13356032135) (lf 8929061900174174208146) (lf 9298154428528259072156) (lf 12886237248)) (node (lf 14161191059) (lf 106115557073053) (lf 132506789224625) (lf 16644595832)) (node (lf 120407060603027) (lf 927853687049044106) (lf 3178773) (lf 120407060603027)) (node (lf 1482921) (lf 16443449557) (lf 83572547584016) (lf 1482921))) (node (node (lf 10403045515) (lf 1396146674501828630) (lf 1876195) (lf 1597486)) (node (lf 954862087519248530) (lf 12953518256) (lf 16309313715) (lf 126458870415456)) (node (lf 103914386186381) (lf 1695823) (lf 3424567) (lf 103914386186381)) (node (lf 12416589993) (lf 15101272277) (lf 138548129792016) (lf 12416589993))) (node (node (lf 1171471) (lf 136901614297269) (lf 132506789404841) (lf 136351656640566)) (node (lf 10671546503) (lf 1876181) (lf 136905641238745) (lf 16643981418)) (node (lf 10671571094) (lf 123709085573321) (lf 3293515) (lf 10671571094)) (node (lf 15906349229) (lf 1558296054712647706) (lf 136349643374616) (lf 15906349229)))) (node (node (node (lf 873787397950750854) (lf 1466419) (lf 121510733389981) (lf 13087522846)) (node (lf 792713258540826760) (lf 1548349) (lf 876647) (lf 131954281152576)) (node (lf 1269787) (lf 14027399305) (lf 16980484317) (lf 1269787)) (node (lf 35736342700049) (lf 16309248211) (lf 3408249) (lf 35736342700049))) (node (node (lf 110511187370119) (lf 12685058227) (lf 1585320401323098144) (lf 14631067738)) (node (lf 12013756563) (lf 139100905906333) (lf 132506990543024) (lf 15369617486)) (node (lf 120407194820755) (lf 7315496973) (lf 3522841) (lf 120407194820755)) (node (lf 1876149) (lf 16443416725) (lf 9664053264) (lf 1876149))) (node (node (lf 7453250302387237781643) (lf 101717107859607) (lf 1892455) (lf 1876014)) (node (lf 30238650343447) (lf 1663171) (lf 66528306159701) (lf 15436914790)) (node (lf 990895282651873428) (lf 114363102478534) (lf 3391803) (lf 990895282651873428)) (node (lf 15637881001) (lf 16711950553) (lf 10200924184) (lf 15637881001))) (node (node (lf 87420906365067) (lf 106115288703129) (lf 136905372803241) (lf 113262180548666)) (node (lf 1253401) (lf 15503794375) (lf 136905574121656) (lf 138555109113976)) (node (lf 18144022470681) (lf 123709085573265) (lf 3490139) (lf 18144022470681)) (node (lf 3288719375) (lf 121510733439131) (lf 10469359644) (lf 3288719375)))) (node (node (node (lf 9597689991) (lf 92487031319405306755432466) (lf 139103322218701) (lf 15369224222)) (node (lf 936845489248256136) (lf 68723570860061) (lf 843823) (lf 14631329882)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 3162371) (lf 50031738724379)) (node (lf 417827) (lf 7852499029) (lf 3539321) (lf 417827))) (node (node (lf 900812294115631238) (lf 12416622741) (lf 15101296856) (lf 1335402)) (node (lf 15944596496403) (lf 1441187618913452064) (lf 64329148424243) (lf 136353267253326)) (node (lf 8043618172539944263826) (lf 13758980237) (lf 3408159) (lf 8043618172539944263826)) (node (lf 127005875298439) (lf 14497235142) (lf 113259361976336) (lf 127005875298439))) (node (node (lf 95117487743115) (lf 101167352037526) (lf 127558852821190) (lf 16241279022)) (node (lf 100615985504407) (lf 1646787) (lf 136905641074869) (lf 16242221170)) (node (lf 1302559) (lf 113813011087502) (lf 3408193) (lf 1302559)) (node (lf 7315234859) (lf 16711884953) (lf 13087473688) (lf 7315234859))) (node (node (lf 113810124972175) (lf 136902151184537) (lf 9150666052578913616040) (lf 15369453626)) (node (lf 119307280507029) (lf 127007486173319) (lf 2072795) (lf 119307280507029)) (node (lf 18144022437905) (lf 132505178579089) (lf 3408225) (lf 18144022437905)) (node (lf 35737416622097) (lf 1810525) (lf 113260167282716) (lf 35737416622097))))) (node (node (node (node (lf 1335431) (lf 132504104607917) (lf 68725718605853) (lf 131951865233436)) (node (lf 927828394254614662) (lf 1414163272303001642) (lf 139104396091565) (lf 13087801408)) (node (lf 119309428007061) (lf 7047028745) (lf 138554707230906) (lf 119309428007061)) (node (lf 53330676293663) (lf 8265082710607389065360) (lf 3309929) (lf 53330676293663))) (node (node (lf 13355835527) (lf 133603213631667) (lf 9298167940976811344076) (lf 1335342)) (node (lf 10134659219) (lf 139101174472891) (lf 7584161873) (lf 1597546)) (node (lf 102815008792731) (lf 113813212455051) (lf 3514795) (lf 102815008792731)) (node (lf 1417379) (lf 16443416787) (lf 3441021) (lf 1417379))) (node (node (lf 9597722763) (lf 9002857885867424759956) (lf 1089996469384528034) (lf 12214255662)) (node (lf 117108525703317) (lf 106115490054320) (lf 134706483716307) (lf 136354072559706)) (node (lf 85837127663781805736280076) (lf 14832738445) (lf 3277107) (lf 85837127663781805736280076)) (node (lf 11879653543) (lf 14094483606) (lf 9664544784) (lf 11879653543))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 108807456308923179341512744) (lf 13087719478)) (node (lf 10671546515) (lf 1876169) (lf 1693419988130267224) (lf 138553901154406)) (node (lf 1288047087694561294) (lf 123709085573325) (lf 3178821) (lf 1288047087694561294)) (node (lf 11879686285) (lf 136904298930329) (lf 126454038577176) (lf 11879686285)))) (node (node (node (lf 1597579) (lf 132503030800529) (lf 139103322218715) (lf 10603577374)) (node (lf 114910844559503) (lf 12685107379) (lf 925799) (lf 15369502784)) (node (lf 972878684850667668) (lf 13490512009) (lf 1711436585662906428) (lf 972878684850667668)) (node (lf 35736342732817) (lf 14698586323) (lf 3424627) (lf 35736342732817))) (node (node (lf 84122371432583) (lf 7852171315) (lf 1843297) (lf 1597603)) (node (lf 10403111059) (lf 139101174472877) (lf 132506990739664) (lf 16913031292)) (node (lf 102814874558603) (lf 981896882577490058) (lf 3277077) (lf 102814874558603)) (node (lf 1876137) (lf 14564368533) (lf 85771570872336) (lf 1876137))) (node (node (lf 11476787339) (lf 1396146674501730326) (lf 1908965) (lf 13825065006)) (node (lf 1237015) (lf 614467) (lf 16309182643) (lf 15033253984)) (node (lf 121506572181645) (lf 114912858300615) (lf 3506487) (lf 121506572181645)) (node (lf 11879653513) (lf 16711885013) (lf 85772107743256) (lf 11879653513))) (node (node (lf 25840603766799) (lf 106115288719529) (lf 136904835915977) (lf 138550679928886)) (node (lf 12282224791) (lf 1026937276964864194) (lf 136905641107641) (lf 16912449642)) (node (lf 10671571086) (lf 132505178595529) (lf 3359067) (lf 10671571086)) (node (lf 15906218125) (lf 1558296054712582170) (lf 138548666662936) (lf 15906218125)))) (node (node (node (lf 1006706695) (lf 63225878470707) (lf 139103053766813) (lf 113260301500446)) (node (lf 936828446616682632) (lf 35738222026781) (lf 876623) (lf 136352327729216)) (node (lf 32437673631771) (lf 15638143177) (lf 16980353213) (lf 32437673631771)) (node (lf 53328528744465) (lf 14698569875) (lf 3424633) (lf 53328528744465))) (node (node (lf 92919001391241) (lf 12148170901) (lf 1585320401323032608) (lf 15033720928)) (node (lf 14161240211) (lf 9298023808194401697964) (lf 132506722107568) (lf 126457662455886)) (node (lf 102815008776331) (lf 14027432139) (lf 3391773) (lf 102815008776331)) (node (lf 1026919682631073954) (lf 14564352151) (lf 102264245534736) (lf 1026919682631073954))) (node (node (lf 15944059559947) (lf 100617327796375) (lf 128108608643239) (lf 15435874350)) (node (lf 87421443301523) (lf 1728707) (lf 139104933028083) (lf 868453)) (node (lf 990895282651873420) (lf 936862535504150670) (lf 3506491) (lf 990895282651873420)) (node (lf 15637749897) (lf 15101272217) (lf 100065759117336) (lf 15637749897))) (node (node (lf 113809185431691) (lf 136902151184565) (lf 9150666052579048063144) (lf 119859250413626)) (node (lf 84628054252200188107210772) (lf 13490512007) (lf 136905573990584) (lf 84628054252200188107210772)) (node (lf 18144022470673) (lf 132505178595473) (lf 3539291) (lf 18144022470673)) (node (lf 3154468903) (lf 120410684874907) (lf 102265050841116) (lf 3154468903)))) (node (node (node (lf 10134560903) (lf 102816619602099) (lf 123709890863261) (lf 126454441230366)) (node (lf 936845489248239752) (lf 68723839311901) (lf 647215) (lf 15033983072)) (node (lf 50029859659787) (lf 1663051) (lf 3187075) (lf 50029859659787)) (node (lf 1368227) (lf 6241820693) (lf 3187075) (lf 1368227))) (node (node (lf 900812294652502150) (lf 16443187381) (lf 15101296848) (lf 16107462768)) (node (lf 10182981059645553156114) (lf 1441187618913386528) (lf 1666395641519685682) (lf 138552290541646)) (node (lf 8043618172539944263818) (lf 14832771277) (lf 3440927) (lf 8043618172539944263818)) (node (lf 819747502366670982) (lf 118761350283414) (lf 119856431841296) (lf 819747502366670982))) (node (node (lf 112709673787531) (lf 100617260679318) (lf 127558852821158) (lf 16643981358)) (node (lf 10671562903) (lf 1679555) (lf 9150688575524852891828) (lf 16644874360)) (node (lf 18144022454295) (lf 1712209) (lf 3440961) (lf 18144022454295)) (node (lf 7315365933) (lf 136904298930389) (lf 113259898847256) (lf 7315365933))) (node (node (lf 113810124955787) (lf 9150449853405433594024) (lf 7315742763) (lf 12483117114)) (node (lf 101715094462601) (lf 15503777927) (lf 2072763) (lf 101715094462601)) (node (lf 35736342749209) (lf 132506252353737) (lf 3440993) (lf 35736342749209)) (node (lf 62126769446959) (lf 53332555817045) (lf 119857237147676) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x80610082030c95 0x8042da81ff0b71 0x123c24886b68403 0x1bde18882ee8407) (w 0x1be637284930cad 0x1be4247849d0cb5 0x14ee2d5853a8df3 0xf2c2f546fb8ab6)) (q (w 0x58a37ec6f10da2 0x14a42b146ff8242 0xb0429385608ac7 0x16642cb47018a82) (w 0xfa22afc55f0e07 0xf6c17747058622 0x165c2cc857e8e0f 0x13a4385c4390e13))) (q (q (w 0x1c3e29d857a8e1b 0x16ac2c9471182ce 0x14942cb84e88e27 0x154e2d585528b2f) (w 0x152a38ac1c904b5 0x98412d47138e26 0x1c660e5847c8e2f 0x1bda38dc02306b5)) (q (w 0x1c7e1ad871d866e 0x1c861b5837105dd 0x5ba2a1c5290a85 0xf12391c171015e) (w 0x4840b2472581c2 0x1c7e38f835c8e4f 0x1ca60c381830b81 0x15122e2c2f90b89)))) (q (q (q (w 0x3bc0b945458b3e 0xda419383548e57 0x8fe11f84e28e5b 0x1cbe25b83410961) (w 0x1cc618483110789 0x59a399c36905dd 0x8aa39ac18101aa 0x154c2ad47378466)) (q (w 0xafc37d81668e73 0x1cf613a81b68e77 0x15f239fc3e50881 0x11023a0c5a30b4a) (w 0x37c0b6474386e6 0x1d1e06f81708e8b 0x4323a4c7450c1d 0x16023a5c0df07b6))) (q (q (w 0x15862b085818b06 0x11023a6c20d0599 0x14942a6474f86fe 0x153638784368a4b) (w 0x15ec2b7c5ab0add 0x1d4e29385568ea3 0x15d22aac5a50aa9 0x18d400a45758ea6)) (q (w 0x15bc2d046358d3a 0x191435780148d3b 0x1a1c31680148ea7 0x18dc34f80148c5b) (w 0x19cc31580148c6f 0xb340f282b88c57 0xdb417747558592 0x10f4220841d0832))))) (q (q (q (q (w 0x1d6617c83548eaf 0x10fa3adc3d70879 0x1d76177841d06ce 0x1d7e3ab83e507c2) (w 0x1d8620e841905dd 0x1c1a39ec2790e79 0x2c09e470787a2 0xd9c177413d827e)) (q (w 0xbbc31c8014827f 0x152e2d5854a8c73 0x156a2d5c55f09d1 0x149429f47638a96) (w 0x9c406e810a8a4b 0x168e2d285a28a7f 0x5ba293c5270a81 0x1d9609b854180fe))) (q (q (w 0x6da3b3c56705b5 0x13fc322c6e10c8a 0x185a3b4c27504f2 0x119a3b5c6230922) (w 0x5b2233c493093a 0x1dbe099876d81ae 0x97a3b8c07f0c59 0x1a223b9c19f0342)) (q (w 0xb5c1e347718ee2 0x4d40b6477585a6 0x1de62d285708eef 0x13ca3bdc2f906b5) (w 0x81c16544d789ae 0x20a3bfc2af0efb 0xd6c1aa878180a2 0xb5419c82ee8f07)))) (q (q (q (w 0x1aa23c2c43f06aa 0x1e123c3c6a3091e 0x125c32c478986ce 0x18823c6c64f0f17) (w 0x18823c7c623091a 0x182a3c8c617092e 0x1a223c9c299052e 0x59a3cac64b093e)) (q (w 0x193400a47018e02 0x1dcc00a47978c4e 0x52c06647738eea 0x520a5c0a90766) (w 0x332319c69b0c66 0x4643604799846e 0xe4c1e0479b8c02 0x7023cfc3d10f3b))) (q (q (w 0xc4c23d41c1833e 0x8b23d0c4b50962 0x13d23d1c239098a 0x12da3d2c44f08a6) (w 0x196a3d3c311062e 0x1962374c6e90932 0x1ba43d4c493091a 0x1eae24c86ce8dd3)) (q (w 0x101c36047ad8ca6 0xe2a3d7c6010da6 0xa2a3d8c2e505d2 0xa023d9c29d03b6) (w 0x163a3dac1ab0362 0xb5c1df458f8b32 0x75418e459985a6 0x1ede11d82b8863b)))))) (q (q (q (q (q (w 0x1ee607680e70029 0x16523ddc4510915 0x167c28e47bd8b46 0x135626a84e88b3f) (w 0x42a3dfc3cb09d1 0xebc06647c18116 0x1f1618c803c8f87 0x1f1e37682650d25)) (q (w 0x147628f851d0001 0xd6a28fc5970b4d 0x134c25f45978056 0x1f2609a8636897f) (w 0x1f2e127871309d5 0x17b613182650bd9 0xb1a3e6c7390515 0x1f4610687cf8572))) (q (q (w 0x1f4e32382650c95 0x15623eac36f05dd 0x99c3df45298a52 0x16862a985a08ab3) (w 0x18da3dfc08102e1 0x1c2427547d781da 0x1a1c13286ac8fb3 0x1f761d684de8fb7)) (q (w 0x1d8e15e87630499 0x10ea3efc2170511 0x2043cb47e186e6 0x196c0fe85c88fc7) (w 0x99c34b47e583fe 0xbc41e682ee8d2f 0xf123f3c3c70782 0x7023f4c3d305e2)))) (q (q (q (w 0xbe41ae47158e2a 0x1fb620682ee8fd7 0xf1a3f7c29d0bf1 0xbba3f8c029005a) (w 0xbc41aa47f38756 0x1a2404087708feb 0xa401683c48ee3 0x1fe618583c08fef)) (q (w 0x11ea3fdc3cd0789 0x1ff625784b503a2 0x1ffe1e683d305dd 0x502400c2fb078d) (w 0xf8c1774803816e 0x1fb620587ec900b 0x13cc27b81d508f1 0x4fe1b6813e900f))) (q (q (w 0x97a404c37306a9 0x174c00a47158e2a 0x8ec16545d38bba 0xfc04b423b859a) (w 0x202e03a809b0416 0xb6c000859f0acd 0x8ac11a82c88acf 0xe9421e459f8e6e)) (q (w 0x69400a47378782 0xb240e68280834b 0xdfc177480d8596 0x204603a816e901f) (w 0x204e220833f0879 0x205616681e50591 0x205e21f83110879 0x10aa222c44d0889))))) (q (q (q (q (w 0x5c2214c42905d2 0x1c1c392442b80fe 0x1fe63fc83c68e4b 0x14f240cc70f0869) (w 0xdec21f481b8b4a 0xc4c1848460903b 0x20861ea83c0903f 0x208e126852502cd)) (q (w 0xaf2412c29f0579 0xd1424545ab8b56 0x209e10684b08917 0x74c010830f007d) (w 0x20ae23484b69053 0x1bfc2b8c81b0ae1 0xbba40dc12107de 0x12da416c3e507c2))) (q (q (w 0x13ac417c1fb08ca 0x2012418c2690582 0xde4407480587be 0xc8408c83ee901f) (w 0x12bc0f4848a9067 0x1c3c21c4835896e 0x58a41bc1650e1f 0x5dc2e74839822e)) (q (w 0x7401f483b8b5a 0xf1a41ec09f0136 0x943c1483f85f2 0x1341ac484186b6) (w 0x1d4421a484380a6 0x74c01e475187da 0x211e03e835a908b 0x17d2387c70f02c5)))) (q (q (q (w 0x6040c6860f024a 0x212e1e584349093 0xb22426c20b0599 0x6042ea484f8562) (w 0x214e017810a90a3 0xb3242ac0e30ba9 0x158c412473d8e7a 0x15942a848258b0a)) (q (w 0xef401583c08aa3 0x215e13082cc8057 0xef242cc20d058d 0x183a015c02b0602) (w 0x10ea42dc5b500fa 0xa40e0485d8792 0x183a42fc25904b6 0x1cf2430c5b5030a))) (q (q (w 0x192c2da85d50422 0x189c0c381850302 0x2cc12d473d8caa 0x117c0e484f890c7) (w 0x1244327486588e2 0x21a617e846290cf 0x1c6622e871908c5 0x183a435c46909e5)) (q (w 0x1ee406c885190a2 0x189e3268627002a 0x25a146c1210519 0x72c23c47b9805e) (w 0xf1c07183e890db 0x15ac16d486f877a 0x61c0cd885a8ad7 0x2096412843490b7))))))) (q (q (q (q (q (q (w 0x192c3e9826910a9 0x215617c83bc8fa7 0x13da438c469095d 0x2ac3cc487384e6) (w 0x11160d184448157 0x6fa116c1a10459 0x67c0e141bf833e 0x137e22984de8387)) (q (w 0x111a270c45309c1 0xb5c1cd44478346 0xc0616983008737 0x8fa115c1a10455) (w 0x114c271423f88a6 0xcbe16a832e89c7 0x1c72196c2d50659 0x113c23b471d85aa))) (q (q (w 0x11e6227847888ef 0x11ea23ec44f08f9 0x6843d1447b889e 0x1e8e03f87e28f33) (w 0xc8a3eec4530fb9 0x67410e42cf859e 0x86e0ce821a843b 0x119a191c44b0905)) (q (w 0x3643cf44498892 0x119e0d0859e8897 0x1e22241c7750fcd 0x148c000459f85c6) (w 0x629080008a47 0x14da16dc56905b5 0x160c29945218b4a 0x14d62b285348a67)))) (q (q (q (w 0x229bc5650a71 0x16342c440018b22 0xb6e2c682da8a73 0x148a2b2c5790ad9) (w 0x15e42b545238af2 0x67e0cf80148ad3 0x520d4c1a90029 0x68400a41a38346)) (q (w 0x69e0d380148343 0x522b5c60d0029 0x190400a456d8c76 0x160e31f80148af3) (w 0x522c4c5f30029 0x18f400a458d8c86 0x562d980148b23 0x6da003c007036d))) (q (q (w 0x440db400d801a 0x6de31781b68023 0x111a222c2d90889 0xb640d14447889a) (w 0x6de35081b68347 0x15b22b5c6150ad5 0x1aac2bc456d8d46 0x160e35485828af3)) (q (w 0x16322c4c5fb0b11 0x1a9c2c8458d8d5a 0x562dd80148b23 0x12da2cfc2eb0b3d) (w 0x1eec0f481ab08f6 0x125432b45a58ffa 0x6822f9c6590b67 0xaf2306c00d000e))))) (q (q (q (q (w 0x2cc38a462f852e 0xedc12d463b800a 0x148e29185488c7b 0xcba2a4c1650c1d) (w 0xd6c1aa863f80a2 0x12dc0f487ba8c83 0xeb442a4643895e 0xe441e688548d43)) (q (w 0x144434e83ee8d57 0x1a7614e8407023a 0x1e323c4c2ad0595 0x195417785f30d56) (w 0x101c41946ab8c9a 0x29c12080ca8f3f 0x1f8e0b6815302ae 0x193a3f3c41f1039))) (q (q (w 0x20ce18f83210eb2 0x1194160855f09d5 0x21d625a84af03f6 0x21de00880070f2d) (w 0x9d41038879801a 0x195416482cb04f2 0x11940dc846090f7 0x1aac1bc86e890fb)) (q (w 0x17cc419865886f3 0xa2a43fc6ab067e 0xfbc2bb852908fe 0xff432c887f0d3a) (w 0x107c2fa829d023a 0x13ec33085030c92 0xde421f45778d56 0x39412d43798aee)))) (q (q (q (w 0x3c43cb45778452 0x1404328469d81d2 0x71c12c437986f2 0x21fe17f83c68d57) (w 0x1be4433c85510cd 0xbbc1d283ab0cb6 0x11ea440c64d0caa 0x1ff4321848b0356)) (q (w 0xe941d5802b06e6 0x193432a82ef0832 0x21543c6448b9102 0xbbc1d283ab0916) (w 0x201a245c64d0caa 0x196e32a865b10ce 0xe9432d886b0be5 0xbbc1d583b10916))) (q (q (w 0x1e5a245c64d0caa 0x1e40b8465b80a2 0x1e343f086e890cf 0xaa443b448b8916) (w 0xb34164820b03ca 0x794109478d8caa 0x122a43bc2cd0592 0x193432a82ef079a)) (q (w 0x22061e6843c8917 0x220e10382a30595 0x221627b83a710a9 0x18ea443c27309f1) (w 0x163c2b9463b8172 0x222601383c68b1f 0xf0243cc65510f1 0x1094177488b81be)))))) (q (q (q (q (q (w 0xac4165488d8846 0xef4059839a911f 0x11ac22e4891878a 0x6fa44ac2f51127) (w 0x844165489781c6 0x17d444dc2b11133 0x65c0c6864b0b6a 0x9d443c489d8332)) (q (w 0xc3418484ae913f 0x12d418984b09143 0x2296154800c9147 0x2142453c2110599) (w 0x189e31380ed01c2 0xef2428c0f110fd 0xc3422f487f862e 0xbfc1e248a988c6))) (q (q (w 0x22b62a681629157 0x22be07080d90f2d 0x10fa458c0b504b5 0x220644088b3901e) (w 0x22d617283091121 0x22de17282f51121 0x22e6171846b0c85 0x332113c22704b1)) (q (w 0x29e0888113014e 0x22ee20a841305dd 0x175403a81970b69 0x5b43a4816f0c4e) (w 0x9cc16347498c1e 0x17d40948748917b 0x117401681be917f 0x8cc11648c188be)))) (q (q (q (w 0x6f4119c25f04ba 0xe8c38e48c381d6 0x231623982ee8e3b 0x231e1ec83cf05dd) (w 0xb32237c46f08b9 0xcfc37b48c984fa 0xa6415e46f78756 0x233622c825c9197)) (q (w 0x122a467c299057d 0x21e2468c2e505d2 0xf1a469c2b3056a 0x48430748cd919a) (w 0x235e10484b891ab 0x56a46cc3111171 0x19404a48db83ce 0xa8e15182c691bb))) (q (q (w 0x5ba0b0c16107d9 0x11a432b48df80fa 0x238632c84950dd2 0x6040c688bf0c1d) (w 0x238e17c845c917f 0x212403e862702e1 0x65c30787490b6a 0x4a446f47498302)) (q (w 0x65c30785f50b6a 0x195a424c181031a 0x1522472c49511c6 0x1e722a4c06d0f46) (w 0x1e8c46a48e781ce 0x23561c6839307da 0x1c6e17d871b0789 0x196422388e111c9))))) (q (q (q (q (w 0x1ec03b879691c3 0x193c32688e091cb 0x11a40e048e18f16 0x82425a48e988ea) (w 0x1c6c32d835a91d7 0xf1232dc2f90eb2 0x215417c865b0166 0x139c251850a8cb7)) (q (w 0x189c1e244a389a6 0xb9417888908c4f 0x168c38184a291db 0x128e219857d0afe) (w 0xf2c1e288af0ba9 0x1c5c27548ef8792 0x2e41f585730e06 0xba434e886f071a))) (q (q (w 0x941978797037e 0x20cc1e4831700a2 0x197c32d875906b6 0x72c232865911c2) (w 0x111c47182f908c6 0x19443c5864f0c9a 0x20fc16687d28ae7 0x192446a869d84c2)) (q (w 0x1c5e3c5864f09fe 0xc7c1f5838d0d39 0x134c330871706ba 0x15bc38184e709d6) (w 0x194c219857b0afe 0x1944232865d0cbe 0xda417784ad06be 0xc4c47082f90e32)))) (q (q (q (w 0x193c22388e30ae6 0x15ce32686550f16 0xf142ea8003112d 0x1a761e483cb11de) (w 0xe3c38bc0e9107d 0x941778797037e 0xd6c18b83250656 0x1954326865b0eb2)) (q (w 0x19823e9c1cb05f2 0x1c0c27384d309fa 0x1f4c1af84330afe 0x11940e5869d0ae6) (w 0x194c17c88e308c6 0x111c32e88e10cbe 0x15ce3c5864f0c9a 0x10d2419c4d30a1d))) (q (q (w 0x1c1c31347098e12 0x19341aa83250656 0x189e45f85d50caa 0x139a2b9c5730be5) (w 0x1294253850b0f7a 0x6fa251c4d30946 0x9cc16444a5804a 0x142e19c87f2894f)) (q (w 0xf023dec87d09d5 0x12ba43ec39901d2 0xda423487590676 0x193446385f3112f) (w 0x22fe3c5864f0caa 0x1ba23eac3690fa9 0x131c47148bf917e 0x131e234886b10aa)))))))) (q (q (q (q (q (q (q (w 0xbbc1b784730c85 0x1fd61b787f491ab 0x17ca477c3990781 0x193c3748573098e) (w 0x131e32f88bf0f16 0x132c3cb802508c5 0x1cb4457883f0732 0x195432682f90e3e)) (q (w 0xba41f485b305d2 0x1e2c32786e905c6 0x15cc32c84c709ca 0x1d6431f835a8e5b) (w 0x1cb42f9863f85f2 0x1e2c32785730a02 0x99c3de824e8e5b 0x1bfc30780ef0c8e))) (q (q (w 0x17cc17c883f019e 0x140c28086490ca2 0x1c0c3a4878b0c9e 0x17541c885430aa2) (w 0x1c1c17785850afe 0xd7c1b4836f0866 0x194c32a864d0e5a 0x1e2c32786e90ae6)) (q (w 0x5ba219c3c9098e 0x19261ae84c780a6 0x215432d83910fa9 0x1902396c6550c9a) (w 0x1cb42f9474985e2 0x8aa396c78b0c9e 0xc34321422b846a 0xdbc17185010c82)))) (q (q (q (w 0x15cc219872c8f7b 0xac443d44338dd2 0x66c0c8864b0bea 0x23522b9c89d0baa) (w 0x81444f472d86d2 0x227623488e290f7 0x1f4c273835f0e15 0xbe4471846308ca)) (q (w 0x197c26984950cae 0x1944223865911c2 0x194c21986610806 0x1e2c327865d0c9a) (w 0x118c236869c8caf 0x16cc34ec2f911c6 0x193c32b88e10cbe 0x111c37486590f16))) (q (q (w 0xf232bc64d0ca6 0xbf41ae470b8116 0x227434e865e85fb 0xa6410b87628cbf) (w 0x194428086568d3b 0x194c21986610806 0x1f4e0de88688caf 0x20fc434c3a30735)) (q (w 0xd6c02887970046 0x196e17c87590cb6 0xbe41e280b310a9 0x6fc056886e913f) (w 0xcf401282e902b2 0x1d641ad863f0cb6 0x111c22e84630396 0x1a82457c2f90c9a))))) (q (q (q (q (w 0x12a4177851b074e 0x72c46988af06d2 0x118c22e889d112a 0x195432686e9088e) (w 0x10142fa865707fa 0xbe432984330ca2 0x20fa254c78b0c9e 0xcba350c0b7015e)) (q (w 0xd74029889d866e 0x10e42c285430a92 0x454350865b06be 0x193c32982f90952) (w 0x13da029c5f30f16 0xa40df84a984aa 0xf141d387190396 0x118c22e865f1122))) (q (q (w 0x195417c8855116e 0x196422385b30792 0x1e2c327864d00a6 0xc5c38c40538ca6) (w 0xbcc237454988ba 0x14c27e865688df 0x189a029c65709f6 0x237c307462785f2)) (q (w 0x5540f5873d00d2 0xc9417780c702a6 0x195432683fb0656 0x14a32bc8490baa) (w 0x198420186510c4e 0x1e2c32786530866 0x195c05987a28c4f 0x183c094816f02da)))) (q (q (q (w 0xddc1b785b5030a 0x14c1fe86e90c4e 0x100c32884090bea 0x193c32984330cc2) (w 0xdbe32c85b30f16 0x16ce47287a310c1 0xb2c0e6887b0ba9 0x183c158878d0302)) (q (w 0x216c0e6c07d0c96 0x48c0aa46278ef6 0x192c30780c10562 0x65c0cd81850baa) (w 0x196c00586270b6a 0x10142fa836f07fa 0x194c02986510866 0x50a313c78b0c9e))) (q (q (w 0xac40aa815b00b6 0x61c2ea864b018e 0xbf232bc15d0302 0x237c0928797065e) (w 0x13fc2d986570c1e 0x23c447864a85fb 0x2c19787eb10b6 0xdac1b882ef05fa)) (q (w 0x146a047c6550c9a 0x9e426f887903d2 0xb24165827d04ea 0x66c2ea864b0562) (w 0x23c2da87b1032e 0x10142fa862707fa 0x14c1b784330ca2 0x23e3c5864f0ca6)))))) (q (q (q (q (q (w 0x73642d80770399 0x26c04b81cf11a5 0xbf6421805b02ae 0xdba047c08f0df1) (w 0x56a047c08f09f6 0x234c43c851b048a 0xcf425a8209041e 0xd6417e832f090a)) (q (w 0x17d40478377039a 0xff41b78651080a 0x14c3c5864f0866 0x23c2b985b50ca6) (w 0x13f41b7865300a6 0x134c2d5405386de 0x73606c810c811f 0x14c468813f087d))) (q (q (w 0x193432a878b0c9e 0xbf6072816c848b 0x4fc1b7c7ff0881 0x19543c5864f11a2) (w 0x14c122841f0c9a 0xbe43fe86f8848b 0x14c468813f07aa 0x193432a878b0c9e)) (q (w 0x10b4171859f068a 0x234409f8441087e 0x19543c5864f00a6 0x1be2122c2450c9a) (w 0x15d414544338eb2 0xc943ac85f28ae7 0x14c468813f0ffe 0x193432a878b0c9e)))) (q (q (q (w 0xfcc1de4575848a 0x4fc178835507e7 0x19543c5864f11a2 0x14c206848b0c9a) (w 0x234409f85750876 0x1e2c327864d0caa 0xef2122c053048a 0x23443ae448b85e2)) (q (w 0x14c122864d0caa 0x19022bac78b0c9e 0x15d42d5c2e30616 0x193c02988d1027e) (w 0x15d632686550f16 0x15d421d88ed0ec1 0x193432a88d1027e 0x914029878b0c9e))) (q (q (w 0xde417187488aeb 0x1954468813f0aea 0x14c3c5864f0c9a 0x1d82029c24509fa) (w 0x916220843f07c6 0x1d821bcc0d51045 0xd1425743e387a6 0x2104231457585de)) (q (w 0x16d613d84f88b67 0x13822f9c4ed095d 0x5c2313c4f5075a 0x2cc0cf464b80fa) (w 0xbec1e2464d8052 0x19ac24b86688c9f 0x19561eb83c48ca3 0x19b232bc4091049))))) (q (q (q (q (w 0xa74288465984d2 0xf141d1871e8cb7 0x233a32fc80105f6 0xbba334c2990f9a) (w 0x191a336c41f0836 0x4fa323c66b0932 0x11fc286473d879a 0x1d761ba843e88ff)) (q (w 0x82c3c5c2790599 0x1e5e13a82c88f1b 0xb223d1c2050f11 0x2a40ad47cd8552) (w 0xc6c41e47fd82ae 0x1eca0ebc09f03ae 0x4640b2431b823a 0x20960c885f09047))) (q (q (w 0xd7437b804d07f5 0xf12424c32b06aa 0x1f2a42dc3bd0c9a 0x117423184650372) (w 0xd543fa87328f97 0x1fd643483c48e67 0xf12430c89d06b5 0x1dda38ec35b0e3a)) (q (w 0xc2c180477781ce 0x192243dc3c70782 0x72c0df464980fe 0xafa0dfc45d08c6) (w 0xf12447c297031e 0x227617d88010746 0x7f436883770b81 0x4e43e441ff83fe)))) (q (q (q (w 0x22be073816c8f93 0x174a45fc31708c1 0xbe423148d181ce 0x235609c816e91a7) (w 0x96a0dfc2f9037d 0x7040d681c9045a 0x1fd41e348e18466 0x23c63d286de91db)) (q (w 0x1b52125c2170495 0x23ce226844f11c6 0xbe43f5871d107d 0x23d617c84608e3b) (w 0x23de18b830d0789 0x6000852b00b1 0x1560f181ef00a9 0x16647080250465))) (q (q (w 0x78e012802708c5 0x14ae17187310e91 0x1f3a3a4c46908bd 0x7040d681ab038e) (w 0x1f3e12d825901d6 0x23e6220841b027d 0x1d8245fc2f3117d 0x7c400642f385e6)) (q (w 0x46c05e814483e3 0x46e23984ae817b 0x1c603880730b61 0x1c430b806f0b79) (w 0x184c0c285b880e3 0x49c0b648fb8d1a 0x27c39488fa91fb 0x34003857891ff))))))) (q (q (q (q (q (q (w 0x1c31545798dba 0x1db2480c67d001a 0x444804903826a 0xfd41d2839a9203) (w 0x1c006856a87eb 0x241630e80110c3a 0x1c00680110c59 0xd043dd49078d1e)) (q (w 0x13a21a0c4b1096e 0x4dc31647098e12 0xd408649098266 0x242e05a825e806b) (w 0xd961b183650d75 0x243620184050c15 0x19e409b81330c6d 0x24461ca8140921f))) (q (q (w 0x17d62fa818d0ba9 0x1782489c3a307d1 0x11ea48ac6c70796 0xfec28348f791ee) (w 0x48c457432d865a 0x22be09988ae922f 0x1dca384c4d30e11 0x1e43b9491981de)) (q (w 0x1b2248dc0ef00ea 0x243648685ff0812 0x1aa476c50311d9 0x247604a809d0686) (w 0xcc08887c30215 0xa8416447c381b6 0x24860e7810a923f 0x248e17182e50859)))) (q (q (q (w 0x205a3d7c90d0f5d 0x9ec166490d9246 0xdec1c082ee9247 0x249e24c8052924b) (w 0x13d427b831710d9 0xb9443684f89253 0x138649484e1075a 0x15aa436c2e9070d)) (q (w 0x2412495c07700f6 0x432496c209041e 0x203c45c492f8072 0x12c245cc2e505ba) (w 0x1264310493188d2 0xbba307c60f1267 0x1418049358706 0x11f249bc39b1122))) (q (q (w 0x13c627881d5062e 0xa8a49cc4930c45 0xad428d42a384e6 0x9cc12c493b911a) (w 0xc4e189847c927b 0xbf249fc26f0599 0x8b2485c0e51216 0x132611c84c90172)) (q (w 0x250617282e90711 0x250e206832907f5 0x97412c80b10459 0x251e18a803c928b) (w 0x252615682a91209 0x252e171882d0e9d 0x253610682071209 0x253e1b9838500e1))))) (q (q (q (q (w 0xa3e4a2828f04b1 0x13e24a8c4750681 0xf2186c3bd061a 0x66c30d44f9861e) (w 0x10fa394c7290b62 0x10343ff473d8e7a 0x111e16c8446881b 0xfd2326c2d70c99)) (q (w 0x1ca447d43f5816e 0x142e16a850a8e53 0x183247dc07d1255 0x36c433460d8022) (w 0x22d618888b49257 0xc322d5c3110b55 0xba42cf430d87b2 0x1c9600487248b3f))) (q (q (w 0x23fa461c0051185 0x1e9449448ff82ba 0x24ee0d9893a9253 0x25423e1c1ad0f85) (w 0xc40549518356 0x212600788489017 0x183232fc0090cbd 0x1414476460d836e)) (q (w 0x1f0e00287c291db 0x254e369817b0c15 0x222233ec67d1201 0xd8c2e648898046) (w 0x9ac16349018d7e 0x8b400281c092ab 0x12c24abc235051e 0x9724acc44f08a2)))) (q (q (q (w 0x48c17e495b8046 0x340db819e92bb 0x25860c685f892bf 0x11f622f88a908f9) (w 0xbf2454c50b087d 0x5ba17ec0e51162 0xe2421d48b1824a 0xe2617282e9074a)) (q (w 0x96a4b1c46909e9 0x16324b2c4f50472 0x1b7c003800d0022 0x25a61d383c092cf) (w 0xa8a1a4c34900d5 0x38c12d496b840e 0x25be20f87fe92db 0x1b7c36e84d30dc1))) (q (q (w 0x1d4c26985788dbb 0x1c00680110b1a 0x440d145798dba 0x1b762268007001a) (w 0x67a10fc21f0c19 0x6dc00686df8022 0x25c6016835a8dc3 0x1160228057028d)) (q (w 0x15e102820b043d 0x118a4b9c0e904b5 0x1342b549758772 0x1dd418587f292ef) (w 0x256a4bcc3c1078e 0x8c4bb4025804a 0x10d43a0883292b7 0x189e31388868e83)))))) (q (q (q (q (q (w 0x23424bbc2170499 0x442e9497b81da 0x179400385e5001a 0x34003859092fb) (w 0x18ca4bfc6d90022 0x1ad4008800d000e 0x260e24c85909303 0x261624e84990dc5)) (q (w 0x45c2ff498780a6 0x262e0b287271313 0x263627a8469130d 0x21e24c7c4691181) (w 0x25fc10389918932 0x81c42c898d09b6 0x26444bf498d858e 0x26464c682ab055e))) (q (q (w 0x11d427a8519104d 0x1b0228cc991131a 0x2622413c6b30642 0x1d8421e49898242) (w 0xb5c16983bc931b 0x264e24e856c9323 0x1c4cac49d0da9 0x146413d82771326)) (q (w 0x265c4ca800c932f 0x265e28c827704f6 0x9dc4cb89950021 0x9cc4c7851904f6) (w 0x146413b827b0dba 0x146413d827710f2 0x11a44c242778efe 0x21e624c897e8a33)))) (q (q (q (w 0x3400880070c6d 0x6440c685ac932b 0x47409085f0932f 0x5f40c085c09333) (w 0x267600680149337 0x26524cfc0ef02e1 0x1c2b649958d96 0x268636a800d0022)) (q (w 0x1ae24d1c2ab0591 0x127c24c898511c6 0x269602984fb088e 0x1bb2375c4990dd5) (w 0xddc25b49a78932 0x8fe1d6823e9353 0x16d24d5c0cf12f1 0x23401e447188e2))) (q (q (w 0x113c279408d862a 0x11c0f844f388a6 0x80434a404f809e 0x126435c41f18fca) (w 0x8141654201893e 0x1f962b983ee8b6b 0x5924d6c3fd02ad 0x237a4d7c12100de)) (q (w 0x48c3b649b1824e 0x26ce09288108edb 0x11024dac32b0c99 0x106c49249b786ea) (w 0x20b44dcc441087a 0xaa43cb49bb8fce 0x26fe1b3882c937b 0x22b609084031159))))) (q (q (q (q (w 0x10f24e0c1e702a1 0x24921efc8b307be 0x270e21e843f07c2 0x154e2ad85530fbd) (w 0x12d43d3834505dd 0x26a610889a8938b 0x20124e3c4030a1d 0x272621f8441083e)) (q (w 0x23124e2c3ab1389 0x122625a84b70912 0x1224462c37d1269 0x24a411c84e08913) (w 0x11ac1c184b689c3 0x24d603987269253 0x26ba402c8050879 0x24e5c4031032))) (q (q (w 0x34c19a804103c2 0x51c145851101a2 0x14dc29485a31072 0xa742c2857d0a86) (w 0x11a442f4001822e 0x148c10e404184e6 0x34e388843881a3 0x3420f0c6fb02c9)) (q (w 0x1cea052c19d014a 0x79449840d180de 0x7f4068419d83da 0x16f41b085c881a3) (w 0xd8c358436586ca 0x148e21a84390806 0x175e2f686590bad 0x17b62f686970bb5)))) (q (q (q (w 0x177c32cc4970bd1 0x127c24986ba8d2f 0x20e60cf82588e77 0x16fa4e6c20100a5) (w 0x14a4e7c5cd0806 0x7cc15f49d1893e 0x14ec2aa855b0516 0x6ec4a241f38a7a)) (q (w 0x7d40fc8668857f 0xa6409081f30e4e 0x7e614b81f283eb 0x19a616c82d308b9) (w 0x26724e9c21f10bd 0x50a4cec0070022 0x54a4eac003000a 0x31c0a949d780ce))) (q (q (w 0x31408544138826 0x6860d0883893b3 0x20e6097812b0c6d 0x276e0c9819b0b5d) (w 0x27761d583b30219 0x3400380110b11 0x1c008858293bf 0x64c2fe49e1801a)) (q (w 0x1bbc20186c493c7 0xadc0f5815293cb 0x27a624c869293cf 0xa324f5c17b0bf1) (w 0x7b4258428d83b6 0x27b6097862c8963 0x27be30b89af0b79 0x17fc039817b1315))))))))) (q (q (q (q (q (q (q (q (w 0x27c633b86b10c32 0x1536202854d1045 0x27ce0bd81850b5d 0x1bd4304831b0d8d) (w 0x27c2304c6830dda 0x254c31246c79046 0x1e5e155879692a7 0x20964f988250b61)) (q (w 0x27d633a80730c21 0x262c363c6c70bed 0x27e639d805293ef 0x18024fdc4910b05) (w 0x6144e549fd82ee 0x27fe10382c69397 0x28060c381810bb5 0x280e0c381990ba1))) (q (q (w 0x17842ec89350ba1 0x1c31a45e18bbe 0x173a502c011001a 0x17c2503c18102f6) (w 0x281e50385d1031a 0x1af24f0c6db13c1 0x2812504c5df0796 0xf2c34146c38d86)) (q (w 0x245450485e1126a 0x172c1e585ac8bc3 0x10d421b8a0906c6 0x172e2e1899c86c7) (w 0x265c2e781970b5d 0x25f40c689de932f 0x282e15785b4940b 0x28362f783cb0de9)))) (q (q (q (w 0x1b1e30889f50d8d 0x10e421a84031201 0x1afc31880009203 0x16142a189350bfa) (w 0xd8c2018a0c8003 0x81410889e08c63 0x18c63188900926b 0x17f2480c2110e75)) (q (w 0x82c49149f5893e 0x74411386269247 0x89e13781ad038e 0x10dc50483610df9) (w 0x17421b0c42f086a 0x16b237ec185032e 0x1bf637e85b10302 0x17f23a6c26f0e99))) (q (q (w 0x181a506c5df031a 0x180a507c5eb031a 0x25f6502897d031a 0x5440ab83b30195) (w 0x100c40c86fe940b 0x23c6478860c9033 0x1b0a508c2050589 0x1ac2509c2ad0552)) (q (w 0x34a40cc6751032 0x21ea069c07106ca 0xd9612e83c7005a 0x21cc27a83d908f1) (w 0x1bfc4f843d984e6 0x11e62c285430d8e 0x191433e84031035 0x11e41b04a158d86))))) (q (q (q (q (w 0x27c223cc42f0f5e 0x150c2b789f702c2 0x11e41b085850af6 0x28520b0c42f0f5e) (w 0x1b0c4c0897f0642 0x206e18f881a88f3 0x273c36489150a45 0x18221b1c3630c62)) (q (w 0x14ec2aa857b1096 0x148e21787af0a7a 0x1b1c4f881210ea1 0x10bc3d785230bc2) (w 0x1d422f0c18101ea 0x259c20181210796 0x60436186450cfa 0x18c615689c08c13))) (q (q (w 0xd8e038871106c5 0x1c4635f8a091031 0x206612d80cf093e 0x21ca425c2ad1421) (w 0x130e26184cf0c7a 0x115e27a845709a1 0x13b61de84ed08b9 0x13b41dc8459110d)) (q (w 0x96c49e84570982 0x95c4ba44578986 0x18f622c83c689db 0x21cc27a84ed1199) (w 0x130c22b84cd098a 0x60407a881888af 0xd8c453847c89db 0x60407a80cf04ae)))) (q (q (q (w 0x81c25882c69033 0xab4030815a8963 0x27c40378000919b 0x245616889f70d8e) (w 0x1ebc0b0852306c2 0xeac30684b1119a 0x11641f482ed075e 0xf1c1e0877305ea)) (q (w 0x133c428881904ba 0x13b41118229099a 0x140407a842f08ae 0xeec23141618302) (w 0x1164397436184aa 0x81c1f482ef078a 0x97c39d81b3112a 0xe44265860906c2))) (q (q (w 0x3d421782d7071a 0x584139826b0a02 0x59c3c4852286c3 0x1c4423c820500e6) (w 0x11e60c080f506c6 0xfa4276c3ad09a1 0xf1c1e082f508b6 0x3d4217836104be)) (q (w 0x9ac1398479019e 0x10d217ac50102c2 0x1ebc29185e1122a 0xf2430682070f12) (w 0x11f422f83c1089e 0xbd426684cf04a6 0x9ac1398479019e 0x604280842f02c2)))))) (q (q (q (q (q (w 0xf6410382cc82c3 0x88c26288f104a7 0x584272827310be 0x11e4067836485eb) (w 0x140442f8223099e 0x1cea1b0c2f502c2 0x32c1f486310f4e 0xe341c885e10c12)) (q (w 0x143fb89d50fe2 0x3d4217825f0e2a 0x9ac23c80cf02c2 0xf6628082f506c2) (w 0x1b1c4f882d10001 0x5642a187af0bc2 0x2240f781ed0b0a 0xd7c1c387a10872))) (q (q (w 0x60421785a5040e 0xebc1d5860d0e76 0x27541f482ed05d2 0xf0443d82f70792) (w 0x33c1ec84cf078e 0xbd41b0826b08f2 0x140407a842f02c2 0x115c42683628003)) (q (w 0x9bc0dd825d019e 0x72c26484f48113 0x58612d825d06ca 0xf24069820d12a1) (w 0x130c1868301077a 0x248c0b080cf01e2 0xd920b0c08904de 0xd8c067825b099e)))) (q (q (q (w 0x9bc0448161109a 0x14040c080f50002 0x16dc14685c68003 0x94a044c06f0b7e) (w 0x217c111860d098a 0x91a0b0c7a508ae 0xb6426087d50192 0xaa416384ad11c6)) (q (w 0x12b436e88e28193 0x22b433e4247840e 0xb1c1568a130c8a 0x3261af80c9048e) (w 0xd742df881b0b6d 0x148c0b3806d00de 0x91e0c0842f0f5e 0x238c38284cb10a9))) (q (q (w 0x91c06483130f62 0x115417c884111e6 0x3d4217885f04b2 0x32600085010302) (w 0x95c26688d31309 0x40b080c904a7 0xcec25a40c9819e 0xddc108863f0eb2)) (q (w 0xb24154895e82c3 0x584374428d9096 0x4064825310be 0x133c41f40c98a02) (w 0x704267880084a7 0xb4612d825d04a6 0xb4216cc5490789 0x562064c0010192))))) (q (q (q (q (w 0xab4030870f022a 0x91c1d783ab06be 0x22fc0b083e90f06 0x1b7442a83c909e2) (w 0x234c23084cb0346 0x60407a842f05f2 0x32412a827304d6 0x406780e901e2)) (q (w 0x6cc3ea40618a02 0xb5c1c683910c12 0x186030898482b3 0x5840ac884104bd) (w 0x91e41f825305f2 0x200417d81591081 0x5920acc25f0e2a 0x4542a185290112))) (q (q (w 0x1e8421c80550b0a 0x81c1af8351069e 0xbb4174860d0c86 0x20041e4877307d2) (w 0x8a426783c70782 0x23dc4d48159042a 0x3d421787bd048e 0x9cc03080010302)) (q (w 0x628080c904d6 0xfc41483190789 0x1dc02e809880ab 0x1ba202ac77300aa) (w 0x1d3437440018002 0xfa2000c00100c3 0x140c000408985d2 0x32615688a48003)))) (q (q (q (w 0x238c3c184ad0599 0xa4000844705f2 0x1eec192835482b3 0x12d4163845903da) (w 0x5641bb82111352 0x1ba400085070402 0x234a0b2c25910be 0x8044c28215888e)) (q (w 0x59412a8001048f 0x94e09883fa82cb 0x5940008257048d 0x9cc4b2862682cb) (w 0x8b411a84a6848f 0x9cc12d83c70172 0x91c28c84e108b2 0x9cc3d2825b04ba))) (q (q (w 0x1d6425688e284b3 0xb460de87730656 0xb440e080590cbd 0x6d411a822112aa) (w 0x20fc0e042d1888e 0xb441168005072e 0x80412d825d0a0e 0x1f5217ac00102ca)) (q (w 0x23cc42083c50746 0x1dd422a883f05f2 0x111c469832c85f7 0x141c1a783fa8603) (w 0xc0443d88f7096e 0xbb4174860d040e 0xf0418583e90756 0x2c05a80b9078e))))))) (q (q (q (q (q (q (w 0xc06119825f000a 0x152186c2fb0401 0x25fc1bb883f072e 0xc3410884990402) (w 0x9ac18081bd0a0e 0xbd44c2842f01ea 0x156000816504b2 0x59617c88f305b1)) (q (w 0x1d6202ac0550dd1 0xc4c42a88b7136a 0x23cc47185490e32 0x96623e845505f2) (w 0xb6611981bd0ee5 0x23820b2c45502c9 0x8ce119805912e2 0xd0215fc1ad057d))) (q (q (w 0x6ac0d689450396 0x154137820d0002 0x9bc00082bf0df2 0x9540ac405580aa) (w 0xbd617d825c82b3 0x234c0b0815905f5 0x422385050402 0x25ac4e9415980aa)) (q (w 0x2612180c2730f4a 0x15c151415982b2 0x4643584057843e 0x59c0b180730bfa) (w 0x1ebc21a85850a86 0x15c49e828d0a0a 0x33c06980f101d2 0x15e13987a5085e)))) (q (q (q (w 0x97422c822511d9 0x1ce139824704b6 0xb54463888505dd 0x1b41ad835d06d6) (w 0x10d42c2854302ce 0x3a443b828d0f5e 0x141417c88d301e2 0x1cc067805708de)) (q (w 0x10bc13987a5088e 0x1ce0ac873a80af 0x962069c44f08b9 0x111c0b2421f888e) (w 0x60402b8073043e 0x1be40ac80550002 0x6ec147405782b2 0x9bc10682c7035a))) (q (q (w 0x15e03080568377 0xbe442a83a71121 0x9cc27b850500c3 0x91e17c83c4844b) (w 0x40398225043e 0x56402b83c900aa 0x1bc2000c1590df2 0x1be41e484710926)) (q (w 0x15c1e5800102b2 0x15615789fe8003 0x340db80070dbd 0xb24155828f00af) (w 0x269422781bb00aa 0x954469820080ab 0x15627d844700aa 0x804469816105f5))))) (q (q (q (q (w 0x13ec22384fd00aa 0xfa2000c001130a 0x1561e083c70616 0x1fac039c2d50e3d) (w 0x4374415985f2 0x1f744b484de8003 0x8961398456843f 0x834146c46d0681)) (q (w 0x4499428f8356 0x440cf893c8003 0x170c4de899c8547 0x84a163c18513e6) (w 0x1cc1ae42fb83d2 0xc3624985ea80e7 0x221a189c4990bd1 0x4189432d88d2))) (q (q (w 0x43c1d480aa8003 0x2ae071896d0782 0x80445380e305e9 0x261400082710dd2) (w 0xbd630189de8003 0x133c30682ed00a9 0xd06077825b0446 0x97425884cf0c79)) (q (w 0x894077834104b6 0x896000842f051e 0xb34156820d10f1 0x1cb21a7c7cd0592) (w 0x3bc1b283cf0eea 0x131426784b510e6 0x23c410388bd03da 0x1f3c11184e50f4a)))) (q (q (q (w 0xd860008225069e 0xc01281410e55 0xd9412e83950382 0xd021b1c57701de) (w 0xd8c3de847b0962 0x8941a7842f06c2 0x6ac3e843418002 0xd3c3e782230682)) (q (w 0x5b2112c001044a 0xe5c116434181de 0x8040dd883f05a2 0x141c077825b04ba) (w 0x8964c282250002 0x1ba2168c1250a81 0x1d446a4225844a 0xd8603a84c6869f))) (q (q (w 0x1dca1b1c91b133d 0x1342bb8365804a 0xe1e06e816d02e2 0xb7415f803d0a7d) (w 0x68402c822d046e 0x13417e825b004a 0xe1c06e816d02e2 0x13417e8772846f)) (q (w 0x8dc495816d02e2 0x376000822501ba 0x896000895d1231 0xb2a11bc1250681) (w 0x109c00382ad11b6 0xfa406582e305ce 0x10bc1e288890722 0x9bc139827104d6)))))) (q (q (q (q (q (w 0x9c0b6812912ba 0x8dc11280eb02e2 0x13b2065c00101ba 0x3ae1e3805508b6) (w 0x1dca112c07f0e39 0x8de02680850d42 0x8dc002891110a1 0x3bc0b68171009a)) (q (w 0x242a15fc0cb0002 0x22220e0c0050382 0x1340a08773072a 0x704077816d02e2) (w 0x9bc00080cb057e 0xc5401f40cb81ba 0x242a15fc0950136 0x8a41cc887d01d6))) (q (q (w 0x9c421780ef06c6 0x406580dd04e6 0x3ac0e0836281d7 0x37413780010196) (w 0x3ae156877c8197 0x3bc0b6823702e1 0x32c00088c3070f 0x70402c8170875f)) (q (w 0x41d781c181de 0x37606580dd04de 0x32c1b187770a0d 0x5ca065c0dd0002) (w 0x6f40f1825f0526 0x6f60f7834881bb 0x256a046c01d0119 0x37c4bd416982d2)))) (q (q (q (w 0xa4e105893484bf 0x25921a4c2e71171 0xb744a5426d84da 0x10623a8040875f) (w 0xe221ecc9590f41 0x60c06843898746 0x109e0d9848881a3 0xeba0b4c0af02d1)) (q (w 0x25644e243af85ce 0x109e104842688af 0x153222cc1930cad 0x4dc3b9445d82f6) (w 0x3bc457816d01ba 0x32c28180dd888e 0xb9443640cb8002 0xd1419f84b888bf))) (q (q (w 0x32e0658984868b 0x118644480270fe9 0x11c62df84050b5d 0x24fa23cc4870969) (w 0x9ac4d1447d8416 0x16413782fc8913 0x16607781710382 0x9c402a82ed0021)) (q (w 0xbf405b8a0b08fa 0x16446182d9046e 0x5c4026848909fe 0xd9202ac0ef02da) (w 0x5b40b8804d05fa 0x13ec02a405981de 0x4065805904e6 0xc6c30c4001885e))))) (q (q (q (q (w 0x15628185010c22 0x247a065c9b30c6d 0x101c2fb41c184d6 0x5f42d742378cee) (w 0xb6641d85d084df 0xbf631281750c15 0xd9631181750c0d 0x110223ec2a91329)) (q (w 0x5d413744b7905a 0xf84459426f85b2 0xa8a25cc43d07c3 0x6dc4788007001a) (w 0x1e9427282a1044e 0x13d2113c1e504e6 0x9cc11a82430082 0xa86207843e8083))) (q (q (w 0x80c372849b0d75 0x1bbc24a86e68407 0x17044fe861a8547 0x1bc2e344c1904a) (w 0xd961b285ea8987 0x962262c1750c01 0x238c46981650396 0xa7408b828882cb)) (q (w 0xd8c09a850684b3 0x230c077816d070e 0x24943ff8736870f 0x2222263c37b0eea) (w 0x132602680051222 0xf1c22d823f09a1 0xe64485887d0452 0x5c402684c90ee6)))) (q (q (q (w 0x1b4222dc0ef02da 0x124c14944c98926 0x2aa266c2a90997 0x1b4a055c27107ae) (w 0x1b32138c6610002 0x9ac3e644cf893a 0x13b624e89a089c3 0x1b44a7877b00e1)) (q (w 0x13d617c880880e3 0x43d54519863e 0xdcc2d9452380a6 0x14fe223820105f2) (w 0x21e206ec0dd070d 0x7060dd88830382 0x20f425a81ef0f6d 0x8444948385059a))) (q (q (w 0x2ac29f81ef9132 0x3740dd81c10a46 0x1e1206ec6e9130e 0xbe41b988f3079a) (w 0x225424f89810e86 0x3ac27089950dba 0x6ec22a800101ba 0x37602986e9130e)) (q (w 0x17dc2db806f1045 0x13d44f741c18cee 0x1f94293831f0642 0x1544cc84070aae) (w 0x188430c81db053a 0x15630885f10c4a 0x1e7c1f785190ce9 0x70408c853d0ef2)))))))) (q (q (q (q (q (q (q (w 0x19dc11b85f70cfe 0x14e42a341198d0a 0xcd4118821b0646 0x2f4288850f03b2) (w 0x101c1458147028a 0x18142f4829d04b2 0x17fa05ec4990dde 0x2f436486c50f66)) (q (w 0x14842aa85a31312 0x2f608c898b0a7a 0x3ac3b986dd03c5 0x9ac22d8123009a) (w 0x3bc02c816d02e2 0x13044d74059851e 0x209c29381610b82 0xc6c0ed87e50aae))) (q (q (w 0x1b043d7879b053a 0x9c430d86010d9e 0x46602980010cf2 0x17442d8818900a9) (w 0x9bc05e40558be2 0x2ac0f7807100aa 0x12ec25082490232 0x1562808053051e)) (q (w 0x15407584e110f1 0x140c147805300b2 0x15637480dd130e 0x16624a84970d6d) (w 0x16435c849b0dc5 0x1c61cc871680b3 0x3c16a808306b9 0x217a055c00905a6)))) (q (q (q (w 0x6242d840bd8d56 0x37613782d90be2 0x26540db87611101 0x14c00084890efe) (w 0x11ac22784fb0376 0x261c3748055134a 0x466114897280ab 0x5165008a030c25)) (q (w 0x1dca0a3c1970b71 0x4ac4f641bb81c6 0x2424309817b0bf2 0x4dc09785f08383) (w 0x4cc093858883b3 0x86e0a385da83df 0x184a118c0c10215 0xdc006423793d6))) (q (q (w 0x6ee0dd85d284b3 0x6940d480f50505 0x17c20ddc1bb0342 0x8de11b8193030e) (w 0x9ae34481870c2d 0x9be34881870c3d 0x9c608787c50215 0x4ac141c1870ad5)) (q (w 0x18b2095c2370382 0xe404b42838506 0x134427d823e85b3 0xc6e1d4810c847f) (w 0xc862b684950b21 0x218a19ac49d00a5 0x18ec47040b98172 0x101e14e8740870f))))) (q (q (q (q (w 0x16b222dc23f12e5 0x7ba235c19b0332 0x7060e081370326 0x4ae11b812f0255) (w 0x16e2097c1930b11 0x7be4ed85f90322 0x122630e81870d1d 0x2002270c37706b5)) (q (w 0x13d6002889d0736 0xd6a230c00508c1 0xe44241450f80a2 0xd521b3c367027e) (w 0x12ba241c2d305aa 0x1522228c44f08a2 0x68c46940d381a6 0x146617c889f10b6))) (q (q (w 0x1dd2290c39110a9 0x148e004801301e6 0x14e63ac83390c7d 0x16b229fc2f10ec1) (w 0x3b44334541831e 0x62c0ca85ae8a8f 0x153607388ee8a93 0x1efa2a0c5410b9d)) (q (w 0x65400a455781b6 0xe941d884d08aef 0xcbe197835c8763 0xb3416587b50f6d) (w 0x1b6c35482ee8b4b 0x16de1ea843c8b67 0x5ca2dfc1371021 0x1efa0b9c0ed0102)))) (q (q (q (w 0x8f406645e181da 0x1502066c10d0222 0x125c33f45418a92 0x17b433245ff8cea) (w 0x1a4c24686948bdb 0x183624b85908c13 0x18462f4848d0bd5 0x9e01380230789)) (q (w 0x185e37784970d7d 0x16be0c181790b5d 0x186a30cc12107d9 0x187e37e85e31336) (w 0x14a313c2c71329 0x9ac35941f583ea 0x1b3c0c3869284d7 0x9ac3c884970c63))) (q (q (w 0x1a240cd85bc8c77 0x1234367463d8d66 0x66c2e346438da2 0x18c631886208caf) (w 0x1b3a330c9270d71 0x5d43094665892e 0x14a33bc5f90bb6 0x5fc2e741db83b6)) (q (w 0x1a4c0cc85e88d23 0x1ac60bf86868d57 0x1ae634d84970d4d 0x170232bc6570d9d) (w 0x11ae23585e3032a 0x15ce09085730c31 0x110230cc23b1329 0x26cc2c846bb8702)))))) (q (q (q (q (q (w 0x1b1e27988068d83 0x75e19f834703ad 0x1a421a3c0270f71 0x1994359469182f2) (w 0x1b2617b87248ccb 0x11340d7844f1181 0x1aae35586ce8db7 0x1a3430081790c35)) (q (w 0x3040e64237846e 0x11ac10d868c839b 0x1b7e0bb80148437 0x187a371c9e30d11) (w 0x16fc2d646e59132 0x16fe0c5818f0ba6 0x16240ec88110a91 0x7660ae85bf0b9e))) (q (q (w 0x15262e8818b0be1 0x3b40b880790a81 0x15220ecc8af03b2 0xa322a4c6770d22) (w 0x49c3a2428d8356 0x19de1eb84408b7f 0x17c62f8818f0b61 0x17c2348c6e30d65)) (q (w 0x11041c285af8b5e 0x1af424b86ec8be3 0xa242d088328d7b 0xc044ab885e8513) (w 0x13de1ea84f68603 0x1d622d0c06f02cd 0x8c2304325864a 0x1b8e013851888c3)))) (q (q (q (w 0x44443b808b1191 0x9f41ee80df0e8e 0x1bf602d81528dcf 0x1c1639386fb1195) (w 0x78608b81e1111d 0x1102388c07706b5 0x3a43ce471588ae 0x193e078864e8e2f)) (q (w 0x2861cf80a10acd 0x21aa1cfc397107d 0x7a4415456789b2 0x231416c471990e2) (w 0x44a16cc423111a 0x26e238fc1530dee 0x432392c7e70ffe 0xf5c0a5c43d0296))) (q (q (w 0x1cb61f286ba8e57 0x18b2397c86106b9 0xfc239bc0ed01ce 0x12c0de45718ae2) (w 0x190204cc3590132 0x19a20dec48305e6 0x77414542f388d2 0x175c2f641dd83be)) (q (w 0xa2e492843e83bf 0x26322ebc4210879 0x1d3c4c645ed8d76 0x3c00980148e83) (w 0x135c22388648e9f 0x1364213447588ea 0x1c9a213c4871276 0x18e226bc1210ae2))))) (q (q (q (q (w 0x34003848508de 0x1c6443886dd0022 0x114c26d86610faa 0x159c234866908ea) (w 0xcba229c98710d6 0xb6474802d0006 0x12d2197c1790bf9 0x25043f1446986ee)) (q (w 0xebc33684b888df 0x136e20184348973 0xfba2b3c0230219 0xce41aa43ef880a) (w 0x156c2c988308ae3 0x19863ff87e08ab7 0x1fb21f7c11d07dd 0xc2c285466986fe))) (q (q (w 0x160a185c35906b6 0x19c2078c0e901e2 0x26da1acc68304ca 0x2804346477b87ae) (w 0x168c23f82868efb 0x121c1ec447f8aaa 0x89c16643d98356 0xe2a113c273094e)) (q (w 0x6e4469438b8622 0x1e16023806a8aab 0xb22364c2e30d91 0xc643f947698ed2) (w 0x168218cc10b021e 0x1bdc22b45a18306 0x15b424a86a688af 0x186c0bf877c8f37)))) (q (q (q (w 0x20120a2c1450bc6 0x1b2a3bec66d0fce 0x17415f44898912 0x17d4329405d8006) (w 0x194e24786d48beb 0xb3236ac48f0da1 0x1a6c177479d840a 0x1ad61c083750d6a)) (q (w 0x1aa23cfc4830d35 0xa9c11347a185e6 0xb541ae4227894e 0xcdc1ad42a785a6) (w 0x1e6427b433786ba 0x133c058805504e6 0x974058879912c6 0x1540008273127a))) (q (q (w 0x12b411940018dd2 0x88c11c826d12c6 0x2c613982570442 0x1f5407783b90f05) (w 0x258c26e82730f4a 0x2f401487a1065a 0x128410880b104b6 0x258c42f40b184e6)) (q (w 0x2c445e82350486 0x67437040b184e6 0x2f612d885f0052 0x9428083690059) (w 0x7b44748301096a 0x2f447884b1033a 0x9cc3d284e5117a 0x941038056804b))))))) (q (q (q (q (q (q (w 0x15405882730f4a 0x637480530002 0x4106895100a9 0x9dc02a40018dd2) (w 0x1d82000c6e90002 0x1d5c150843f0b56 0x2602012c37308a2 0x129c1668041040e)) (q (w 0x1ba402a82730e9a 0x89c02a40018002 0x143c39940018002 0x1c443c1402d8faa) (w 0x82c13c82c48083 0x184c0bb85b880ab 0x1ad2058c5af0bf2 0x243cd40bd86f6))) (q (q (w 0x8864c8885a833b 0x115a111c2a50ed1 0x6ac02e422792b2 0x8ce228883480bb) (w 0x782015c9910055 0xc02041e182f2 0x5c41dc89b68083 0x8e61ba807d06ae)) (q (w 0x1b220cec00f0339 0x9d4003424385ce 0x4a40b6425784f2 0xc0ac822084bb) (w 0x6fc46981e305f2 0x8860238a0483c7 0xfc41f581151359 0x64e8800084db)))) (q (q (q (w 0x9ce50384c50bc5 0x56a150c7d909b5 0x4f60a1813d0092 0xf0a180c9e702a9) (w 0xbfe17f84630052 0x198a196c04d0285 0xeb4271435786b2 0x8c606c823086b3)) (q (w 0x2ea1d6c7070399 0xa7c34240bb81b2 0x55214fc7930bee 0x26f4260413d827a) (w 0x26da1f5c61f0787 0x24341ba82391152 0x4e409a862c87e3 0xee01d80a688af))) (q (q (w 0x29e1d586f70ae9 0x1804346818f0b81 0x740b841ef83de 0x24941b740db81b6) (w 0x27241c0877c88c7 0x12bc28a8232894f 0x46427784d08467 0x111422d887d0452)) (q (w 0x21f4114839900e2 0x1d8432985b280e3 0x4663c3841d0832 0xb4c1b984510a7d) (w 0x80c17881188453 0x190208cc0590452 0x103c20e805906e6 0x162208cc6f90232))))) (q (q (q (q (w 0x3c00986150dbe 0x17ec23142038012 0x20b401d87608453 0x10840d681af04f2) (w 0x43201dc41d0832 0x1d82228c111047a 0x1d8222dc6870d1e 0x118e21086030bf6)) (q (w 0x12c62e381770c09 0x2032262c7850139 0x181a267c0010562 0x22da26ec62302f2) (w 0x14428c44e38ffe 0x139638d875906b6 0x13be1c883d10781 0x173c2f181930bb5))) (q (q (w 0x143e0c586008327 0x10fa29fc3050141 0x127c3b845758cda 0x16be39687ec8b57) (w 0x1d2449881c7131d 0x17240c186228b9f 0x4943a245f78d2a 0x17a424a85e68ca7)) (q (w 0x179e1d1810c892b 0x11dc23d83170e85 0x232c37d86fe88ef 0x165e011859688f7) (w 0x11022f3c3a90bcd 0x180a279c4f3098e 0x131c307868f02f2 0x15241eb80b10882)))) (q (q (q (w 0x5e42c446b5846e 0x125c2fe46c98c5a 0x10fc4df843c8bfb 0x15862b088ca8dbf) (w 0x3b412f81970029 0x1b743a446e181ce 0xa432f46fb80ae 0x129646981bf094a)) (q (w 0x273232fc33705dd 0x1bdc29046ff8a72 0x14864e686ff0faa 0x68c1cc80e7107d) (w 0x11340ac808100fe 0x1136249858282b3 0x160e17c88f30cbd 0x4232fc8550722))) (q (q (w 0x5c237fc2a9055a 0xf2c150471b81da 0x2204334836e8543 0x1cb60e782cc8cd3) (w 0x197211ec23d02a1 0x4a43a2465d8dd6 0x1c5638a843e8dd7 0xdba39ec73d0879)) (q (w 0x104421e436d86da 0x886110816e8e93 0xce424688810bd5 0x1ffc2f484950eb2) (w 0x17942ee85df027e 0x140432e45df879a 0x177e32c85de8a03 0x13921d8c4450761)))))) (q (q (q (q (q (w 0x1d361b9865985f2 0x17742ef84950d2e 0x245c2e944958c22 0x18464d985470ba7) (w 0x1c8417782f1108d 0xaec30881928eaf 0x64e23585e31406 0x178a15dc3130ba9)) (q (w 0x103c0de4313892a 0x1d041f18880837b 0x1d043b083e08bab 0x140c32e43af875e) (w 0x140e06a849487c3 0x1a6a308c0d50bb1 0x1d0616982d51012 0x129227dc4fb0cb9))) (q (q (w 0x5040b744a58db6 0x8343c547238e46 0xbac176842c8ed3 0x6f2175c3f10eba) (w 0x1dec05841bd883a 0xf5c4db89cc85db 0x2c43bd879487e3 0x1a22216c2370a92)) (q (w 0x64c2ed432f865e 0xb1e16389048ebb 0x16b62d8817f0b59 0x16b40ca81830ba1) (w 0x16c603687048b5b 0x94e19588bb04a5 0x8b21cac3950cb9 0x134432e422d8976)))) (q (q (q (w 0x137e25d84de89a3 0xe6a223c4bb088d 0xe4432e439b8976 0xe661cc865c8723) (w 0x1f72283c4bb0a0d 0x12ec44845d18976 0x1dc625d88c28e0b 0xfd23bdc4bb1169)) (q (w 0x12ec2bc43f58976 0x59625d81648af3 0x18210fc4bb043d 0x8fc32e40618976) (w 0xe1e25d8386847f 0x13d2230c4bb08c1 0xd9c32e44f58976 0x15362a6865c86cf))) (q (q (w 0x21a23bec4bb126d 0x12ec10a47858976 0x12ee25d84e2842b 0x1972038c0710cb9) (w 0x56432e44e38a42 0x148632f865c82b3 0x1972277c4ef0cb9 0x16bc4e143b18762)) (q (w 0x51e0cc81468b5f 0x5b403e812303dd 0xe241cd412382e2 0xae3be802a8713) (w 0x19763fe814302ad 0x32a0c9c1990325 0x5ec31040cb8a8e 0xb8c044465f8c0a))))) (q (q (q (q (w 0xbbc1a187e28113 0x205c21f83cd0687 0x146a3bec1290822 0xed426f45f38be6) (w 0xefc05680cc8f0f 0x106418483150e96 0x37c37b85d70ec2 0xb34084809e8baf)) (q (w 0x1e4e1eb88128e97 0xf023ccc1e5056d 0x107c1b6479b87ea 0x10f21b6c73d0cda) (w 0x4c0ce473d91f2 0x4c3d0819c8f4b 0x235a3d7c4a1033b 0xdf447543838706))) (q (q (w 0x137c177893b03de 0x1dfc24381b30362 0xc44119851a86fb 0x121c49d82b5062e) (w 0x1d3a119c1b10ba2 0x116c2318009031e 0xdfc40783850623 0x107418882ee86ff)) (q (w 0x11a44e886908623 0x79415a848703de 0x63c00a474f855e 0x1a1c2fd83850f63) (w 0x12d4004800f0026 0xabc0f2874f0baa 0x1d3e24381b3056a 0x175435384970e81)))) (q (q (q (w 0x228438245d58366 0x56a3d9c423111a 0x8cc3d9851b0f0e 0x6c410481e703de) (w 0x1e1e24384fb0366 0x39c0d3804f00b9 0x6cc0d581b11116 0x1943fe813c809f)) (q (w 0xbfc22f804f046e 0xed41d3821f00c2 0x1760d8851b0ba2 0x8dc17f804f0781) (w 0x108c11383a503de 0xf64223837d00ba 0x1e1c27f84791146 0x1dd2027c48709f6))) (q (q (w 0x1a1c141819301be 0x2400780130d3e 0x1d3c2ea877f009e 0xb841bf404f89fa) (w 0xf9c1d78441087a 0x62c2ee405d84ee 0xdfa030c6870bf6 0x1841ef82450832)) (q (w 0x16202ec27700ba 0x7bc10484691262 0x89e243804f04ee 0x121c21384730705) (w 0x9144938656848b 0x89e02782270f5e 0x89c122c9270d25 0x16da113c04f04ee)))))))))) (q (q (q (q (q (w 0x13c113805d0842 0x1f544e6405d8366 0x1ebc26c81b30be6 0xaa113c4870a36) (w 0x263a170c34d0ef6 0x46c01542ff8356 0x114c1a682ff05c2 0x146c26c8447044e)) (q (w 0xad424384fb0492 0xd3402c402b89fa 0x144c435405988a6 0x1bda02cc02b00b2) (w 0x1e94463411b833a 0x109402c811b0e32 0xae0d984a10056 0x146c3d289ab0f95))) (q (q (w 0xb4c16f86ad0fb6 0xf2411985d105ae 0x111c24381b30362 0x16601582b50efe) (w 0x223208dc8a11125 0x46c02c81b31322 0x273208dc487088e 0x137c1d3805910aa)) (q (w 0x46c28d802b0362 0x13ec4c38487056a 0x18bc14b85528057 0x1814349867f023a) (w 0x249c3e380598d8a 0x1dfc015805d09fa 0x261a015c4fb09fe 0x13ec223802b05fe)))) (q (q (q (w 0xfac394402b8492 0x46e155889880bb 0x2400782830d3d 0x228443f84ae823b) (w 0xe6c08e888d118a 0x13ec28a84fd036a 0x145c44c82370846 0xc5c382419d80ba)) (q (w 0x223446288a1095e 0x8dc211819d0026 0x145428b805d1132 0x1760da84fb09fa) (w 0x109401c80130759 0x1ca42448013111a 0x19404f419d828a 0x9e400841b18412))) (q (q (w 0x826009831904ea 0x824113c44f1349 0x1a40608151015e 0xac4027889b0c3e) (w 0x2c212819d04ee 0x18740bd8602815f 0xe404f419d8d96 0x8ce10888c505de)) (q (w 0x8cc06c80c30411 0x2c009806b0187 0x121419f84b48413 0x82413942978422) (w 0x13c2608297033a 0x826057823704ee 0x82430d80c3140d 0x13c0ce829700d6))))) (q (q (q (w 0x2bc11b84c104ee 0x44a057c0130016 0x32061c257005e 0x962104c27504f2) (w 0x82416281130556 0xeac1d980c30ad6 0x8cc01c84c48187 0x281c06188c505de)) (q (w 0x67405786150c36 0x13c26082970422 0xb32061c23704ee 0x5ec2c441138412) (w 0x8c48e42598c6e 0x24017823313ba 0x9cc089806b04b2 0x84414b804f0186))) (q (q (w 0x8dc260819d04ee 0x61400a406b815e 0x216400340c38c6e 0x54406280c304ae) (w 0x2bc0a1889900d2 0x88c1588425082e 0x9dc027850900d6 0x1a410482c880d3)) (q (w 0x9dc027806b0562 0x1ac15886e480d3 0x24ba034c0690287 0xa0c011819d87b6) (w 0x23fc04e814f00b6 0x51401c806b015e 0xf6c0a242238e52 0x467))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,1139543211977072834),(19,14496686215),(21,139104395567159),(22,72846193301955953076748427),(26,7969898747490334834823),(29,76472860120860647828562073),(32,936862535235387531),(34,703177750375228977241928114187),(39,1139547061341233185),(41,46),(42,869298093518168209),(43,1026919682631073959),(44,4422040718791956252649551070421024),(46,76473450430196648017903649),(48,878307490923741217),(52,5132046385739845025331671915044895),(53,76473450430196646474383393),(56,113811735601266),(57,8412692695292820635790),(68,1117015867454496920),(70,114910240563337),(71,309521584070535900715876286496),(76,586846450401634976841080094856),(80,16617236399593237087901235419493253126),(82,282270278373146871828672757766),(83,72846340947973834647601346),(85,113812540997776),(87,76473450430196646474309665),(88,864778000343892001),(92,116010826260627),(93,7748434236364347834515),(94,1013426478417846350),(97,67705232996282978609143839),(100,8412584596254762442891),(101,8264857503684092895328),(102,65289816381322892860866696),(104,2398346971400487747601),(105,9150666051479267909830),(109,87421443186823),(110,711654513233231905),(117,132504104575133),(120,1080964526017429616),(137,8412584589108205265035),(140,139103657795805),(141,1139543209829376145),(142,8265019652512937033761),(145,67707483715244299234992161),(149,58035339135439730027274273),(151,47153494035810483368894497),(158,544759510679549846363074363538),(159,8412728724089973891266),(161,626470505924170947159737434145),(162,1008911880251703329),(163,864770299802165273),(165,68010047157495888950247560),(172,69823841881951980240494706),(176,8892371094902587007121),(178,9150666051479267827827),(180,85222285762590),(185,113810125045895),(201,1008889885924794401),(206,905307647808536721),(207,873790146729820294),(208,7158165463545855164550),(209,124804368777350),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(216,8892267487368790024328),(219,107214464712872),(221,74960559017599351705911430),(222,76473081513331774044373199),(223,1040455772629549190),(224,58035339139943329654644769),(225,126456052375686),(230,972863841443668104),(235,8597178146578054185105),(236,6899798441680232259617),(237,7181131819),(238,1414190210337841178),(239,1116998272919207993),(240,19647221500728248306376718),(241,8523422707027896033462),(247,1008911880117420065),(248,1080969473349263407),(249,86742825904327641916506138),(250,4612095881731566207007),(252,86742825899817444212711450),(255,67707557569739948162424879),(256,1687599),(257,878288799226003489),(260,8412584594056007590027),(266,127007485902963),(269,1008911879848984609),(270,11289920815357093109778),(271,1117027409843110003),(272,465519862299957406928664150155),(273,2821372337038702421626910464578146166324338719),(274,8523422696578978332811),(275,2072805),(276,68917073707742313915228188),(277,851282596369686674),(278,837768498751094899),(280,828748653367812232),(281,8265118736654823309345),(283,1008911880251736097),(284,1013423729169129617),(285,12953493680),(286,6936809037162194616460),(287,74961739721824905826025586),(289,13490135175),(290,1572928),(291,127008090218646),(293,11437499272096421175334),(297,564566854351322172346376364171),(299,8412584594056007590023),(302,120407194837142),(303,87421308977176),(309,8265069192108837552161),(310,104579020079579251822182474),(311,8486367051903113371681),(312,55616786497414924738887814),(313,8264852999535111446559),(315,139104932995265),(321,58034269170230913495998497),(324,309521584070553912365539541018),(325,8412728728488221622417),(326,1135039612752101545),(327,1135039612752240809),(329,869293696008462448),(335,1135009371148263485),(336,309521583664748077784295014425),(337,16913318012),(339,13893132430),(349,1245208),(351,53198934853679317580349574),(355,3914950763908924189811467533164577),(359,12175328513094859710474),(360,113810125070475),(364,42041723991979902756866033048003657868),(365,14794739153262386675778),(373,76170628652453336196546705),(374,68009715170147407175557153),(377,136905372786883),(378,810742502202245148),(381,1080994214576455824),(382,9297870667660967288857),(384,623988277804297955955510034580),(389,8412710712440176369806),(390,131951596265496),(392,5132014198392018519740564326449185),(393,10201333784),(397,7969952822571901829256),(398,65289669010057027776749704),(400,126453636219014),(401,13429734148749316948012),(402,1040451924406165709),(406,8043618172539877081231),(407,7600923335263932129311),(410,103),(411,113813212414094),(416,12282224794),(417,37887460534932656155899285778122096792),(418,1085495068377850032),(419,7969930272687390818439),(420,1135039612752502985),(423,120407194738827),(427,9150449853955188408377),(428,1135043461982658740),(432,111611101716619),(433,100615985447057),(434,8855148809893817745441),(435,68917073694233166850736242),(438,1026944423991722141),(439,1026944424058912962),(444,16926990841650492131713038),(451,69521019991610429048668275),(452,594279228978066643760893263987),(453,8855446081008154804368),(456,14295916658),(458,14698569842),(460,14161174642),(461,981901281160478835),(463,1040451924338589843),(472,1035949424625729650),(481,67706967156870089911959585),(496,1532018),(497,9335079445721964552386),(503,12765583798203610259485),(504,15100747921),(505,995415928669298886),(506,121510196109427),(515,2535600816706162261670368614023197),(518,8412728729038447386818),(521,8080633257327412322444),(532,1135030266232520860),(533,113810125013131),(534,864778000343236641),(537,131955355672778),(546,1884387),(547,1859699),(548,1621353595046060072),(549,14295441555),(550,1080944184179867695),(552,972877035583225992),(555,8080538682834816122944),(556,4612122915974116999197),(557,9335065932722649694272),(558,3579078221848289452046),(560,119856365101171),(561,1139534415615557660),(563,869296994879168658),(564,1085497266461343889),(565,1008889889078911009),(567,39881302521181481522378353767756202124),(568,8043483056850581823504),(570,9335174030110903435433),(571,9150634525732053311656),(573,309512515282083774287235506198),(574,67706967192906584519057504),(575,126035128903319903525101618),(577,13960339651),(581,118761350357193),(586,15100739608),(593,37783396492999085485949016),(594,1040455772629549224),(595,9187505493130475708561),(596,9187577545775973195927),(600,702640713820807199),(603,8412728721890614984857),(604,8892357587951122882713),(605,571997215223580450918095143027),(607,13651153631026661179442),(608,1008893188419747873),(609,648576623611994127),(611,1026944424125579409),(612,131956428505135),(613,869293696008462383),(614,7121294490098776285231),(615,9335169500119573962904),(616,1099002567986659442),(618,13872496542212319518776),(619,27506087995559712257204238),(621,12987070831177367224352),(622,8855148809891133005857),(624,1085481322938507406),(625,72846304054485687295557746),(626,8523368653936427319490),(630,1035926881885814831),(631,117108257243250),(632,131957033476281),(633,1121520016770121873),(634,981898528287678579),(635,136905574064312),(636,896308694488260742),(637,2072690),(640,1794162),(641,1013393482733314071),(643,138553096355955),(645,1026942225639629000),(647,8264843959344669401113),(652,8523368653385798598790),(654,14351864145614343323654),(655,1715937986266988600),(656,571993587781957750082216280166),(657,107214598815896),(658,2547999),(659,3514655),(660,3547451),(661,119860660609174),(665,3514649),(666,3547417),(667,3547421),(668,1040453024588890319),(669,3383583),(671,136128400686889749762659555718424179056646),(672,702645114417717281),(673,3547423),(674,3186995),(675,10671497351),(676,864778000343957537),(677,3383607),(678,118757927313522),(680,3547447),(682,127008761307175),(683,113810125037703),(684,13872496542762679066649),(685,1020135437826175646525613670425),(687,3088705),(688,13023964301730452537376),(689,3547457),(690,3318091),(691,7969682571958972121223),(692,14942313105852063088706),(693,711649014735487006),(694,1035908187906162790),(695,3383643),(696,995409880751382726),(697,27808651527886044909617183),(698,8412728721890346549405),(699,44131105699797613446176793),(700,76171477031524700146016371),(704,3514721),(705,69823288434587174737920102),(708,702641815480746012),(710,1116972981198831736),(711,3039579),(712,80273610948714),(715,114363102060679),(716,14497112214),(719,123708951339206),(720,10551830369978246414353),(721,3416445),(722,623996740321928747607938793624),(725,7084265876919165648943),(726,711652313672458273),(727,8412728727937257513105),(728,354088633525081903613127950367),(729,1080980472493310064),(730,106115489964177),(735,102815008792729),(738,932354533937168400),(741,810742502202146832),(743,9187564045975429071030),(745,5866771764153280413720),(747,626466576952150696560847741081),(751,123709621993496),(752,13892837511),(755,959382729375531144),(758,9335079445721628819601),(760,72846082639478968474411041),(762,1008892088638881825),(763,8855301933380123099169),(766,113260167520284),(767,13825949754),(772,16107700288),(774,80273610948687),(775,1294366),(776,6862873374452841963543),(779,16913121404),(780,8265010636518528974944),(783,1008893188151312417),(787,4543737650481146651058823999266847),(789,837749804301860922),(790,864771402066083904),(792,1008911880251326497),(793,927821796849270862),(794,981864992377716826),(795,1008886590141939808),(796,64080595611984007657504902),(797,1008919579114848289),(798,8265069192107898028065),(799,1040451374650351820),(800,981899081869263046),(801,16107962464),(802,1135006073687965820),(803,1490998),(804,113812742332555),(805,113810125013137),(806,116009685147786),(807,118761148833927),(808,13825916982),(809,87421711753355),(810,123708346933398),(812,1040450275138724034),(813,14020088505352482938909),(814,544759510679549846363074297994),(815,711654510145839137),(816,72846193360509895662207170),(818,15034073184),(820,8892357587952800989378),(822,8412728729037172129949),(827,15101198489),(830,837768498281513018),(840,8265069192108703334433),(843,13825671192),(846,309519768837001462063827255318),(848,127007485812883),(853,1008911879848673313),(856,878307482668359705),(858,864778000343941153),(860,1687747),(861,123709555286161),(862,16644685944),(864,5866771760855215292522),(865,981883686357368922),(867,9187577558973267247304),(868,58034195383254618657267743),(874,131956428562528),(877,15504023734),(878,124806650757288),(879,8412728728487886078105),(880,5866744738157469376545),(881,8523368653385798639754),(883,9187559518732073296025),(884,240),(885,120407194837145),(891,1026942225639678146),(892,1966310),(893,75264524642111064458494120),(894,8117274542246028517515),(895,8412584596254762442899),(896,19647110820264355939139598),(897,3449209),(899,1026940025743884441),(900,309521584070576447957808644128),(901,7379494858986439647366),(902,36574286124865180886564896),(903,29319698112917294823981078),(904,936862535235281035),(905,3088695),(906,1085491219214647472),(907,118761551487123),(909,10671472775),(910,1040456872140914830),(911,37887237383853617200278203406392328328),(912,8412670175645416308881),(913,8043618173089699971210),(914,1026944423119003793),(915,10551947470165694996494),(916,1008911880251637793),(917,8301845566324644954248),(918,106115221495945),(919,981898531508961418),(920,14027399318),(921,72846193301955953345216706),(922,10551974489564368805902),(923,864778549764112448),(924,2629947),(925,16107814959),(926,8412728726288862822557),(927,123709018415257),(928,132506252238926),(929,132506252411087),(930,10671571097),(931,10671562894),(932,123709756735645),(933,65591900428919791275876492),(934,8892371098751481798850),(936,29319845736440270149648410),(937,1134987379708313724),(938,9298028310144627409052),(939,68916594069878401880285329),(940,127007553347786),(941,15101296793),(942,1008911879848075288),(943,9335079445721024839833),(944,9335079445721964413122),(945,19647258430258388293386262),(946,113812004135051),(947,14315123807345938333762),(948,132504104542361),(949,131955221053470),(950,87421711753363),(951,102815008759955),(952,8523233532200489115763),(953,824241204979908742),(954,1597590),(955,14698143891),(956,3416411),(957,119860794826867),(958,564568668072138020312300363928),(959,139104395731117),(960,914317595439652998),(961,7674777888648294695046),(962,981904029939548275),(964,106114684657821),(965,106114684625049),(966,106114214731921),(967,16107421726),(968,13825720350),(969,15101173913),(970,13825998912),(971,139101174407321),(972,9298023808194401697969),(973,995414275307782259),(974,106115221528721),(975,13960241230),(976,136904701403248),(977,106114483200145),(979,132505715417264),(980,113),(981,15033172015),(982,1835104),(984,44131105699797613446176797),(987,9298010295746184970396),(991,113810125013127),(992,55617118538808251510825103),(993,6789163014883785252999),(995,1116998267818156087),(996,8265127720761850642528),(997,571996609764109550677930729494),(1001,1040455772629557383),(1002,8892357580805304344770),(1003,8264857500385557954656),(1005,1116999922856960055),(1007,11585073225236054728730),(1008,1085491220020134095),(1009,66498742214450520209424524),(1012,123708951306390),(1013,127007486197902),(1014,8412728729038447247554),(1015,7084252354570109820987),(1020,14094508182),(1021,123709353934998),(1022,990895282651816076),(1023,1026944424662892738),(1025,8043730777923791315082),(1028,1085491219147604166),(1029,515043509754858294182025461899),(1032,87421510361227),(1033,15101264077),(1034,12953518253),(1035,15101296841),(1038,123709823754385),(1039,127007620407462),(1040,136904298872982),(1047,132505110650929),(1049,14020088512500852293692),(1051,29319698112917294823981070),(1052,8264983604474263158880),(1055,127007687565462),(1057,114363102093451),(1058,900821639964467334),(1060,68916852369334729495330955),(1061,869295894763380881),(1062,106115221495953),(1063,139101174431901),(1065,6789090952341408063623),(1066,127008090243279),(1067,12953452601),(1070,123709823778905),(1079,74961665912330613857763511),(1082,596758433233301074223644999712),(1084,98967590600751),(1088,1085492869623152834),(1092,14094033031),(1093,118761349963929),(1099,1121528813870244045),(1100,132504104698001),(1107,132504104665233),(1109,127008089751687),(1110,309514329630138465305336471574),(1111,12550660243),(1112,87421711663243),(1113,8892357587952868163778),(1117,8412710713539151020189),(1122,8892357580805304238225),(1123,1121521666105114818),(1124,136902151110809),(1127,11806479192865622065184),(1128,5866749245605387747352),(1129,127008761307302),(1132,1135039612752437449),(1134,6494033123002691993736),(1135,113810125045905),(1137,127558852821199),(1138,932325396946477102),(1139,118761551290515),(1142,108864201736338),(1146,127558852665510),(1149,932325396946477086),(1150,102815008792726),(1151,554660008826812758685718421535),(1152,927847637989859375),(1153,120407194804371),(1154,810742502202261534),(1155,864790096045736000),(1158,1135030815786868892),(1159,8264857502583775559738),(1161,9150593986187641815192),(1163,10671595667),(1164,824246152782233734),(1168,6789199049178161004692),(1170,8412728724089973784721),(1171,107),(1173,87421443252359),(1174,8892141388778314014750),(1175,7969898747490334834833),(1177,10603585566),(1180,131951998918686),(1185,8302021236950171861131),(1187,941344690761965702),(1188,7121294485151041167390),(1190,8892199937224012447774),(1193,9298167906338033598497),(1200,7084252339176946802713),(1203,1116991675178483832),(1207,8412728729038312980637),(1211,11437499272096421175318),(1212,1026942225169875094),(1214,54408008319310178454085665),(1215,98967590600810),(1216,927840490828922958),(1217,80273610948655),(1218,1884207),(1219,230),(1223,9187564043226314096808),(1224,1769667),(1225,1035908187906162735),(1226,1008905284121591904),(1227,702645114417979425),(1235,16643981359),(1240,932347937874485393),(1241,87421711687819),(1244,8412728726287990104209),(1245,8412728714190879137937),(1246,106115020071065),(1251,14020088509750865256508),(1253,309514329630174494103362068497),(1254,206),(1256,79),(1259,8117490716677812420753),(1260,6789217056979600720008),(1264,1080962878159519856),(1266,1135026959979126877),(1268,12885426223),(1274,113260167028764),(1276,1966286),(1277,1080944184179867727),(1283,711654513232846881),(1285,139101174341777),(1286,7600761203479598972961),(1287,8855139800492855271457),(1289,8043649714780571410522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c107805d120d 0x51401c81b1030e 0x18da111c06b0e52 0x53c02d810d01c2) (w 0x38441c832c84b3 0xacc062845102a2 0x23fc16c820f132a 0xe40d8841704b2)) (q (w 0x1ca44628223028a 0x1094057811d05de 0xf6c034806b0846 0x1a40a2811d05de) (w 0x1ac2128423015e 0x109411982ee80d3 0x1a403584230c2a 0x23ec2b380868363))) (q (q (w 0x27c04e814f00b6 0x83c02e892c841f 0x51446280390362 0x185417780af0e52) (w 0x1ac211842500d2 0x6c64de894c80bb 0x44c16282570ad5 0xac40a1804f0362)) (q (w 0x2bc034805d04ee 0x1b62027c22700d6 0x171a02ec0530932 0x119447a4069924e) (w 0x2be027878e80d7 0x574210804f0c85 0x17940ba86028227 0x12540ba82288287)))) (q (q (q (w 0x9cc20c841d0286 0x44a0a1c15d01ba 0x13c18681430302 0x5740a1842100a6) (w 0x26cc2a3862c809f 0x1a340a38113922e 0x50e21081450eba 0x151c44c844d00a5)) (q (w 0x51e48b82b11366 0x5c40d8c6e10c6d 0x22240d8420f8e36 0x1094210820f12f2) (w 0x105c21189170736 0x65c2e141b1828e 0x882107c6cb0bca 0x4944588047047a))) (q (q (w 0x213c0a3820f0362 0x2bc1588421122e 0x1f5a057c421009e 0x1d5c332414781ce) (w 0x11ac0cc869f0d96 0x2bc0a2875d0286 0x2be2108423084a 0x1a320a1c1990a1d)) (q (w 0x50e3ae814312c2 0x6242dc87ff0d75 0x1a3c2fc85db08b6 0x2bc0a1841d00c2) (w 0x17940c586028363 0x8863ff85ec841f 0x10740d88541041e 0x6c605780610286))))) (q (q (q (q (w 0x462107c41d0441 0x8860d880010db6 0xb5411c860d0d35 0x83c004800f0026) (w 0x1dec1b7420f8442 0x170c2dd87610443 0x88e207841d0312 0x180c207841d0441)) (q (w 0x88c23180af0bf6 0x13c3078495041e 0x886503861a841f 0x46c50784930be9) (w 0x283424f85f48237 0xb32111c0e70c96 0x82c113c09503a6 0x5bc024811b12fa))) (q (q (w 0x151c111858900ea 0x83c110818d1416 0x13e0d8804f015e 0x46e0a3864b0cc9) (w 0x83c02787ab0be9 0x1802027c2bb015e 0x265c2e085e30312 0x13e057820f009e)) (q (w 0x126430281910b8d 0x6463d680af80a6 0x26020d8c77f0dd1 0x83e1068741004a) (w 0x83c10986a90075 0x1e5c0d88493093e 0x222a01dc04f0322 0xec02941b187ae)))) (q (q (q (w 0xec28b82ca8077 0x172c0c782f48077 0xb742eb420f920e 0x6bc109c3110e7e) (w 0x64420c804f041e 0x6d410941af8076 0x6440d784190076 0x6cc10941af809e)) (q (w 0x1064027803b035e 0x12ec08c403b8322 0x80c20e840f05ce 0x170a027c1910076) (w 0x118c3b0860f02ee 0x64401d8203009e 0x13e24885b28077 0x18b208cc12f0c59))) (q (q (w 0x4be00a86370336 0xaf2019c0330215 0x4e4315419184ca 0x1fbc34c4135826a) (w 0xa9416541af853e 0x6d614186368367 0x852101c72900ee 0xb2107c6c70952)) (q (w 0x14644c9402d80ba 0xb5c1ae807711ca 0x84e1db864f0166 0x88e16b87330dd1) (w 0x11743d6422980ba 0x8ce49386c50c0a 0x1bc211ec35f02a6 0x1c04130826909ee)))))) (q (q (q (q (q (w 0x8f424a88090d2a 0x4067849306aa 0x17e2071c05301c6 0x8f6345868d08ba) (w 0xe3c03680e30c1d 0x8a41d283a70752 0x2c2071c047009a 0x11c421b425982a6)) (q (w 0x54c11e81ff03fa 0x15ec404835506be 0x59c071853b03e2 0x134023805304b2) (w 0x183c1098001019e 0xe941d4838f00da 0xedc32780830452 0x27a2041c35d0426))) (q (q (w 0x207c29040e38002 0x8ca0ffc455042a 0xdcc49386c504da 0x14f414a87790dd2) (w 0xd7c2d0806f01a2 0xcac02580e300d2 0xe3416b89850a32 0x193c041835b063e)) (q (w 0x14c067860f076e 0x20c1db864f0f02 0x1a64c288e48097 0xddc029849301e1) (w 0xb5c28c806906b6 0x12c1db864f0166 0x20e220814480d3 0xb5c1ad81ff130d)))) (q (q (q (w 0x12c03b8255076e 0x83c0b2406980d2 0x111c1d383b70df2 0x1c841bb83710722) (w 0x12c03b82d706b6 0x193c03481a100ba 0x12e05982d7076e 0x1a4c33f81f90c09)) (q (w 0x249c2614069924e 0x61c34a40d180a6 0x12e1dd804a81c7 0x3c60d7829f0ce1) (w 0x1bc0fe82630e01 0x17bc33785cd0d32 0x30e061856a80df 0x68632688d30df1))) (q (q (w 0x1741c783bb0445 0x6bc19581a0835f 0xc820d0c395088e 0xb5c0d087d50b2e) (w 0x1934469838f0166 0xe5422381af0656 0x207c2c141a180ba 0x139422a864d0dc6)) (q (w 0x6be16b83bb076e 0x12c01481bf0385 0x234c4c34029888e 0x1ba2014c4470052) (w 0xeec0148391005a 0x8c397404b85ae 0x6bc0d083bb0642 0x2cc02580290722))))) (q (q (q (q (w 0xb5c28c83208047 0xedc01180ed0166 0x8e01183bb0c92 0x1741dc83d100e5) (w 0x12e011848a8053 0x261a039c44509a1 0x10ca059c02310aa 0x18c193800f0e3e)) (q (w 0x13401441a180ba 0x1c1c1e8802d0342 0xee407e81030202 0xc079800f0166) (w 0xa64fc805d0002 0xb24059c05d0191 0x3f602e87248193 0x1da406480eb0411))) (q (q (w 0x400180f30052 0x2744319402980ba 0x40601480e10193 0x15c36e88d309d9) (w 0x14c075805d04ea 0x17417740578202 0x68602e875e8203 0x4fa0d7c05d0e0d)) (q (w 0x1743ff413f80ba 0x4602e80108387 0x1a006c05d0019 0x174463400780ba) (w 0x7f602e888083f3 0x1bda0ffc05d1165 0x17445d420f80ba 0x85602e88488427)))) (q (q (q (w 0x2492111c05d0e39 0x1743ea422980ba 0x8f602e850a8467 0x26ea12ac05d12f1) (w 0x174112425980ba 0x98e02e84c6844b 0xd9a136c05d0e65 0x1741f1427780ba)) (q (w 0xa5e02e87ec8507 0x19b214fc05d12dd 0x17446242a580ba 0xace02e85ec8557) (w 0xa2a15ec05d1371 0x17425c428b80ba 0xb6602e830a85a7 0x1c8216ec05d06dd))) (q (q (w 0x1740f142e180ba 0x95e02e825683c7 0x129a053c05d014d 0x17427142e780ba) (w 0xbfe02e86fa85df 0x15d2185c05d0dfd 0x17436f430d80ba 0xc5e02e86688623)) (q (w 0x94a18cc05d0b5d 0x1740de425380ba 0xc8602e84b6837b 0x1df2193c05d0685) (w 0x1741b6434380ba 0xdb602e873c86cf 0x8221b7c05d0cc1 0x174206420980ba))))))) (q (q (q (q (q (q (w 0x1bbc0cb82a080bb 0x17a436285c70dda 0x7fa150c9270f5a 0xb7c17482e3054a) (w 0x3dc29f80f885bf 0xcec0d743718666 0xdf632c8759096a 0xdfe42a8023048d)) (q (w 0x7e41bf43838792 0x1a921d5c897074f 0x6f421d43ad924e 0xdfc1078758837b) (w 0xece22383e0875f 0x16b21dac2ab0969 0xede0a2854901fa 0x184a04cc07d0131))) (q (q (w 0x16b42ed85b902fa 0x185435885dc8773 0xf66009811c8777 0x70a074c0e9073d) (w 0x3f42e6439f903a 0xbf40c0817d0da6 0x101a17ec6af0c4a 0x14940b143df8812)) (q (w 0x70c1c543e3849a 0xd741aa83bd00ee 0x34e17c80d286ab 0xf5c0e681d3021d) (w 0xf9415241d38182 0xf02188c36d0622 0xeb416d435d81b2 0xe2e1d6856885b7)))) (q (q (q (w 0x14721dec3ad0ecd 0xeb405243e5875a 0x2861d680a0814b 0x9ca1b8c3ad06e1) (w 0x2c014427382ba 0x88613982208053 0x119a0c9c42f0325 0x70409542738002)) (q (w 0x70600085a48257 0xeb61bf8785107d 0xdfc01683a30429 0xb64c3800f05f2) (w 0x1a0430381e10b91 0x7c449c84930d2a 0x1b403b807f00a6 0x1be203bc001005a))) (q (q (w 0xb419580770fd6 0xb8c178835480ef 0x786195800f04a6 0xc0f08023070d) (w 0x8d411641f18a02 0x238c278825b02ae 0x7840238023088e 0x7c43f5837f075e)) (q (w 0x2c00780770262 0x141401685010656 0x179c422810e8017 0x2612011c3a30752) (w 0xc016c447037e 0xe28080530016 0x135410c83e50779 0x95c4ec400b849a))))) (q (q (q (q (w 0x25410582050c8a 0x173434c802f00ce 0x1b4c4a98185030e 0x4043c980778c4a) (w 0x13bc35787530486 0xc2a0f0c2fd0bde 0x7c6060815b0f1a 0x7c44e6833f05b1)) (q (w 0x61c2e6869900ce 0xf5c3698953030a 0xe643fc83c10202 0x13bc31286af03c2) (w 0xa8a0f0c2fd0bde 0x7c61cc89cd107e 0x6142e6807b0c2d 0x1d4c01383d70da6))) (q (q (w 0xbf42f781e103e2 0x1e4c2f741e18c4a 0xc2c3fe41f185fa 0x1dc04a8753006e) (w 0x6042f781870d32 0x1b4c0c285cd00ce 0x26c19f89530c4a 0x1b4c0c285cd00ce)) (q (w 0x1bca03bc9530c4a 0x82e34c82110f52 0xb140a881090f35 0x1d4c060830b0ffa) (w 0x1dc04f807b006e 0x78435782e10416 0x61c34c806705d2 0x17340c085ef12a6)))) (q (q (q (w 0x18940f886d3030a 0xbdc3a940778c2e 0x1abc06380ad0202 0x842258752813f) (w 0x27c497810d0202 0x6bc4a983c50782 0xc8204fc6af00ee 0x1dc357809f04c6)) (q (w 0xefa04fc2fd0bde 0xc5418481cd0736 0xc8420882a50836 0x61430586d3087a) (w 0x6bc04f85cd02ee 0x78403b82fd0bde 0x135a03bc6250d5e 0x9642f5409f871a))) (q (q (w 0x17dc0c3817f0da2 0x1a5431186a909ba 0xa6c0ee8510815b 0x5c20080a08213) (w 0x3dc21a8439060a 0x153c299858101f2 0xde412683e30086 0xdc2021c0d50302)) (q (w 0x10d421c8017023e 0x160407c81630e6a 0x3540c085330a4e 0x100425e8750802f) (w 0xf9416d821d023e 0x2fc296852f0a8a 0xc1c00c80a30742 0x8bc0c080f901ee)))))) (q (q (q (q (q (w 0xc0c00580a48033 0x10e408f801b0802 0x16140b18735086a 0x6429885350a76) (w 0x1564275824f045e 0x10c00b859b0a9e 0x2e1e5818101aa 0xa0200bc27b05fd)) (q (w 0x8ec1588017051a 0x8440758899114e 0x5e374800101ea 0x237c1bb814d0135) (w 0x1adc108889900fa 0x127424f80170df2 0x249c0c6860500a6 0x3d435581810c1e))) (q (q (w 0x5c200bc42f124e 0x3d44cb82d10dc2 0x20448b80148033 0x265c2de82d10032) (w 0x14c24f860f002e 0x5e07a81970302 0x6fa00cc2d10ba6 0x643b6856d0346)) (q (w 0x14c24e82d10002 0x27ec31940198bc2 0x26f43b489808037 0x14c24f873b01d6) (w 0x6600b80190d2e 0x3ac4de8769058d 0x188a021c42f0c3e 0x10c3d485c9030a)))) (q (q (q (w 0x7dc02940198032 0x6405740a1850e 0x28e3d486068033 0x155c00a80d70245) (w 0x16f40f7872905a2 0x5c3ae8053093e 0x18b2052c42f0032 0x1e5421585570246)) (q (w 0x2940cd80df0e52 0x10bc00c875d0e52 0x38c31140a5802e 0x18940c38698815f) (w 0x19415a815a817f 0x3de3a086a881c7 0x3ca08fc48d092e 0x3ce3ba899107ae))) (q (q (w 0x48e3ef87390321 0x536070802f08a1 0x32a00bc0170575 0x1efc31b40cb922e) (w 0x199448b82d1028e 0x204431b4147802e 0x151c14288af121e 0x60610884c882c7)) (q (w 0x14c0c08227057d 0x151c03a816f0092 0x51c30081890b82 0x170408d80170626) (w 0xc4c0a386010312 0xa0c1cf411b802e 0x24040e041478566 0x4c05b8821028e))))) (q (q (q (q (w 0x1c8c0a0807d02d2 0x127c319416982ba 0x6163bb89828303 0x3f416a82390301) (w 0x46c0c28169122e 0x1f40c041698a8e 0x5b40b780e7030b 0x5ba073c54702d2)) (q (w 0x5a62a388af030a 0x141427f82eb0301 0x151c0b48127115e 0x1cea073c11b01ce) (w 0x124486880b070a 0xd3c40881470472 0x39c00783611366 0xa7c3f140498236))) (q (q (w 0xd9c10040e7879a 0x49e24f849301ee 0x17141b9859f05b9 0x18140c485bd0b92) (w 0x249c24e80f7024e 0x11da093c49f0926 0x29c11e820d0eb2 0x7f438a83d307aa)) (q (w 0xc4a053c3730e86 0x12408d8017024e 0x29c1b9879e8093 0x12402940a7869a) (w 0x18540be85ba8093 0x5c3d186188237 0xb14425847c824f 0x1acc47a86cc828f)))) (q (q (q (w 0x7240b4c49f093a 0x5c09382cd03aa 0x124c07b412780a6 0x14c09380fd093e) (w 0x429180fc81ef 0x5c07b82110992 0x10f207bc0530092 0x75c1a24127873e)) (q (w 0xd94108838505ba 0x5d42fd81270f52 0xc4c07b82210c1e 0x273207bc049002e) (w 0xc4c08d812786ce 0x3dc30f80dd002e 0x264409340178092 0x1234258404987ae))) (q (q (w 0x183c05181770b92 0x2732024c0170092 0x9ca024c049014e 0xdfc06c83b107c2) (w 0x10f44e68277027e 0x12206ec3d70882 0x6da024c01707e2 0x2644081884b137a)) (q (w 0x2644081884d0eea 0x1e3400b40f78eea 0x19c39886388207 0x25404e820904ae) (w 0x31c08280fb11ba 0x4204ec2c5027a 0x21a071c0c101c6 0x19c02d810105e2)))))))) (q (q (q (q (q (q (q (w 0x9c19683c502ae 0x274063810701f6 0xb1413a80e3027a 0x19432240878562) (w 0x38e162815704ea 0x3ee15482ad0c89 0xcb402680d900ed 0x1943fe809c80ef)) (q (w 0x38c13a864500ee 0x40c04380fb058a 0x27203bc01701ee 0x55c32e87fd009a) (w 0x9d4361808780ca 0x21a04eca13058a 0x51c13a8995055a 0x3dc03b809d0806))) (q (q (w 0xff408180170092 0x165423f859080ef 0x9f44b3857909d2 0xb34003829504c2) (w 0x265428082170862 0x2cc18580fb0cfa 0xb2c15882a9055a 0x5c000864700ee)) (q (w 0x94203bc1030092 0x57c2a885290142 0x85c41982890b52 0x25da043c0010c8e) (w 0x16a40af855110ae 0x23244b388330512 0x3ec33e8501042e 0xac415482ad1292)))) (q (q (q (w 0x43238017052a 0x27616580770206 0x15c4f0848d0b21 0x25fa02bc2cd000e) (w 0x28633e857303b6 0xd644b3808709a1 0x2841c683c107ba 0x3ec36e867d00ae)) (q (w 0x2cc1858a130456 0xac415482ad1292 0x1dc04e82cb052a 0x6cc08180170002) (w 0x1de070885280af 0x24c3fe82d91399 0x8c4087808b0122 0x2732043c0c501b2))) (q (q (w 0x5440ad820f1086 0x6a4014805b021e 0x9d40628077010e 0x14c00b80f70996) (w 0x15c02984cd00ae 0x24140bd899480af 0xc6c1e0407785ea 0x16d403b4087819a)) (q (w 0x15c024801700aa 0x188c234879080ab 0x1dc0f6865f091a 0x15400b82790586) (w 0x22e02b80490c36 0x213448240918f3a 0x1da045c08b0122 0x1de02480570206))))) (q (q (q (q (w 0x17f2048c65f0d9d 0x11a4048866502f6 0x1240f682050116 0x15602a807700ae) (w 0x22c02b817b0145 0x12402a864300aa 0x15413a88a680ab 0x5ec3034055802e)) (q (w 0x15424986d10c46 0x156029804900ae 0x15e00b80490786 0x38412b8033000d) (w 0x36401480c28067 0x12402a84c1002e 0x9e431389488053 0xb1203bc4c1055a))) (q (q (w 0x22e13c810b039e 0x1cb2048c0a502d1 0x38401a409384f2 0xc3c1e2403587b6) (w 0x24c01e409d87b6 0xa402a8017013a 0x42c03b82ca807b 0x15402b8029007a)) (q (w 0x265203bc0170092 0x10e26082070086 0x42c13c80770c86 0x15c00b8029007a) (w 0x15400c804900aa 0xcc10386e88053 0xb2c00b802900ae 0x15c0148033055a)))) (q (q (q (w 0x12402a80170982 0xce10680428053 0x36003800d0185 0xa406080330f16) (w 0x12402a84c1002e 0x15c019878900ae 0xce02480550982 0xa406088150019)) (q (w 0x12402a84c100ae 0x71c048400d802e 0x12402a82cd03a2 0x62006c00d00a6) (w 0xdfc359403d80aa 0x1b4424784910d9a 0x5c0068107007a 0x3601980290092))) (q (q (w 0x40d181bf1325 0x9e4490402980a6 0xce05480110f16 0x1d1c02685570051) (w 0x213c3e140298e8a 0xa40428257000e 0x1d1c02680df0066 0xbec28d40298e8a)) (q (w 0x1dfc37382cb043e 0x37c01481ab055e 0xec21282548053 0x37c3a2802907ea) (w 0x13ec00b800d0f2e 0xa403e89cc8053 0xa600b800d0e8e 0x14c3a3807d0401)))))) (q (q (q (q (q (w 0x37c3df82008077 0x524138403d80a6 0x6431b40438592 0x1d143a3804d0066) (w 0x37c3ba803b01ba 0xce00b800d007a 0x8fc03981590109 0x15343aa83dd06b2)) (q (w 0x22bc3b68399016a 0xec01e8033034e 0xa43a28747009a 0x3406f877509de) (w 0x36c3854033802e 0x904087810b07b6 0x37c3a3823b0592 0x5c13a81ad001a))) (q (q (w 0x22a019c0330077 0x22bc3b680a90572 0x13406f81ab034a 0xae2024c7450e8e) (w 0x1f0202ac7450522 0x12402a80430292 0xb340f287470eea 0x10e3a280df0592)) (q (w 0x1261a983510695 0x2143a582ab0e75 0x7b40f5804900a6 0x443a3804d0586) (w 0xf0401d804304f2 0x1dd42258101078e 0x6c421480df0ff2 0x5c3b68745016e)))) (q (q (q (w 0x15600687770052 0x7a40f380490109 0x10a402a82cb0b6a 0x6c43fc83c70202) (w 0x1db400880b70896 0x1d143a3804d0eee 0xa401d804304f2 0x5c00680df0eea)) (q (w 0x18cc17c856c8023 0x14c476860d093a 0x1d6c31b40498282 0xa7414483fd0812) (w 0x12409d8135042e 0x12608a80df0b12 0x6c41b382d30711 0x37c12e877501fa))) (q (q (w 0xfb42c784be80ab 0x128c149801880af 0x15c1c683c10792 0x85c02a86370806) (w 0x9742df86350c56 0x1d4c08a82cb0092 0xec021827d0b1a 0x432380290066)) (q (w 0x1d143a3804d0022 0x6600b800d01be 0x18dc1e4851f138d 0x12606f81b10782) (w 0xb94011807d0191 0x37c31a80490736 0x1eda011c4d3009a 0xa54011813b0252))))) (q (q (q (q (w 0x1d4c2c681a70032 0x98413e87750022 0x1d1c02680df0086 0xa400b800d0e8a) (w 0x2222008c03b0066 0x11843a3874507f2 0x343a380330022 0x127c31e400d802e)) (q (w 0x3403c80530102 0x5b400e872b0023 0xf5c008401781da 0x74076801708a2) (w 0x16f2008c0ed02e2 0x14c2d58195093e 0x1efc0b8821b092a 0x3b4002800d0a8e))) (q (q (w 0x6242fc40118022 0xc7200bc5410b72 0x194080800705ee 0x25a003c00900ce) (w 0x90c1524019804e 0x341a387290886 0x6200ec0110012 0xee422182a50062)) (q (w 0x24006801d028a 0x3404140198022 0x53c01a401d8022 0x8e0048443054a) (w 0x44408680c7000d 0x8c394802f029a 0x3400c801d01c2 0xbc04340078022)))) (q (q (q (w 0x1c2a480b101c2 0x1e0088005001a 0x18ea00cc26f0d99 0x19c017809700f6) (w 0x1ca411b8009035e 0x4400383d7001a 0x7607e83b8800f 0x1c0a280238a92)) (q (w 0x1e0088009001a 0x2c41eb82a50879 0x2400683b90e52 0x9e00383150022) (w 0xbc0a287fb0451 0x34010801f004e 0x7e00380110012 0x44004800d0045))) (q (q (w 0x31c09f89cc8043 0x38408680070012 0x21c00f802107ae 0x1401080e107ae) (w 0xb844e64005803e 0x7c070810d018e 0x143948237028a 0x1c004800d0022)) (q (w 0x8624880ac803f 0xf4415582e104d6 0x140a28729003e 0x340048011000e) (w 0xe5c09683fa800b 0xed424680ac800f 0x3143cc82b703da 0x18c437e841302ae))))))) (q (q (q (q (q (q (w 0x4740da805b0262 0x8dc0a28005000e 0x1e284800d0e52 0xc008c00d0c75) (w 0x7e0068005036a 0x30410981af125d 0x7c009802781b2 0x8dc0a28007082a)) (q (w 0x1b4a003c00d0e52 0x1c00fc4fd017e 0x3400f4007801a 0x55c0628798803f) (w 0xc241f9805b0dfa 0x40401c8097012a 0x1441948413035e 0x1ca411b814500b6))) (q (q (w 0xa628482d5001a 0xc02013c415004d 0x2ec0138155046a 0xa40da80c1072e) (w 0x1ca411b8145000a 0x9e28482d5001a 0x9c098812d0369 0x3411b8007003e)) (q (w 0xf5c3a44007800a 0x15ac0bf8495003f 0x9e002800d0c5a 0x3c00e801f000d) (w 0x76003800d004e 0x1524058800f0631 0x1b242b5401f801a 0x14006801d003e)))) (q (q (q (w 0xf5c1ae401d800e 0x7e1cb800d0a92 0x3f421e83d70771 0x74009801f0822) (w 0x10f2003c00d000e 0x10441fd82d50686 0x8a42a08608803b 0x204c220840b062e)) (q (w 0x7e0068061087a 0xa2c4a185410c59 0x7c1e681c300ba 0x740308777000a) (w 0x76006816d01be 0x16240c581b10929 0x7409c812908ae 0x763bb8005001a))) (q (q (w 0x63c2e582390035 0x6a40d381a503fa 0xfd41fb84570b12 0x1400681390252) (w 0x741ca82d70eee 0x62c12f816c8037 0x7e3bb80050b12 0x7c3a2834f0a81)) (q (w 0x6241a785b8803f 0x17e43168745092a 0x1ddc002800d003e 0x205c193830c803f) (w 0x6c00f87450822 0x6e00e82d7071e 0x18b40cc825f04b9 0x1ddc002800d0c6e))))) (q (q (q (q (w 0x86a00ec0070036 0x3400e86eb069e 0x18da00ec0070036 0x37c0b580750232) (w 0x3400e814303de 0x1c00d8777000a 0x4a408c87c8803b 0x1ddc00d801d0272)) (q (w 0x1e002800d000e 0x14c03e849f0d21 0x37c0b8800d03de 0x1cda00dc00d0286) (w 0x26cc00680df0326 0x73c01f401d8c96 0x273200fc0970136 0x6c065801b003a))) (q (q (w 0x1448b812e803b 0x3410d8653001a 0x273200dc01b003a 0x9e0e1801d86da) (w 0x1dd40d8819511a1 0xb5c00786870b76 0x402014c005001a 0x37c0d88731074a)) (q (w 0x5e00b8494805f 0x10f40068027005e 0x39a017c0290386 0xc61eb812500c6) (w 0x177c01885770c59 0x107c48b844307ae 0x5a018c005001a 0x1344014017801a)))) (q (q (q (w 0x37c0d8874702da 0xc416e4033802e 0x52a018c0290066 0xf5c3a28747011a) (w 0x6940ca849504be 0x3431680150352 0xd648b8029000a 0xe63a281fd08dd)) (q (w 0x11c01c841f005d 0xd409282d11162 0x1c01980290062 0x6a413f40078036) (w 0xe4c087803706c6 0x8a444583a90bce 0x16642798005001a 0xf5c22080df07ae))) (q (q (w 0x1e540c589f48053 0x34009843f053e 0x1422080c900a6 0x7a017c029092a) (w 0x141e981c3067a 0x1f411c844105aa 0x21e2017c029005e 0x239c0d481a7034a)) (q (w 0x2644002822900a6 0xf3402780bc8063 0xe141bd83810062 0xbe003801b005e) (w 0x6c003838513f1 0x70c02f801e8063 0x1433b844107a6 0xc200fc075001e)))))) (q (q (q (q (q (w 0x1c017801f06ea 0x3f42a440078036 0x7e00780fc8037 0x13743b58491065d) (w 0x7c018c42d005f 0x7e1c28007001a 0xe14003800d0061 0xb9c38b81ba8063)) (q (w 0x1400682290386 0xf5c4c8403386f6 0xce00680330776 0x1407e801301e5) (w 0x1c00f80310066 0x7340e98946803f 0xc61eb800501b2 0x15ac00a81830c59))) (q (q (w 0x761eb801c802b 0x140188015001e 0x1c00f83b90162 0x1c006863b001a) (w 0x6424780ae803f 0x6436a800d06fe 0xdac1bb81af06fe 0x340a2872907b2)) (q (w 0xc42019c01f000e 0x2c40188015001e 0x7c01983750772 0x7e0038005001a) (w 0xa94019c04b0fd1 0x2c41eb84431322 0xd600683b90e52 0xa9421681790145)))) (q (q (q (w 0x110c3a180330c1e 0xce003801f001a 0xcc01bc3350031 0x7c241800d000e) (w 0xf5c00680368067 0x6a019c0070066 0xd401981450776 0x6e00f8007001a)) (q (w 0x514019c3bb0045 0xde003800d006b 0x7e01b801f0ced 0x7c135849b0031) (w 0x6600d8007001a 0xf0408080b713ad 0x6e06c80c10896 0xce41d780070021))) (q (q (w 0x112c00982a50202 0x1a8431d40118032 0x19c00d815307ae 0x340ce81010022) (w 0x112c06c8013000e 0x732008c0c10032 0xf5c0e9865509f2 0x1400680110e52)) (q (w 0x36435a80d9000e 0x2732008c007001a 0x7e00c801b86fe 0x1400882030c75) (w 0x34003801f07ae 0x442c1863a8023 0xf5c1e883db07b2 0x1154003800d003e))))) (q (q (q (q (w 0x3400380350032 0x344938630800f 0x112c11484408023 0x1b2200cc3d71322) (w 0x264400c856b057a 0x441eb8005001a 0x5401884408033 0x341eb80190162)) (q (w 0x340198011000a 0x3d401140158022 0x3400a800f0022 0x6433b84948033) (w 0x84344401f8022 0x4400f8375070a 0x74058401f801a 0x4400c8495003e))) (q (q (w 0x660068015001e 0x341db831105d9 0x6400a800f0022 0xf5c2f8802e803b) (w 0x3c0068019076e 0x9c00e8011002a 0x341db83d71026 0x6400a800f0022)) (q (w 0x60200ac0290023 0x4402988af000a 0xb7c0134019800e 0x20440b680df002e) (w 0x27e400c800f026e 0x97a00bc0070022 0x18b447e89b10aee 0x4445780170eca)))) (q (q (q (w 0x66002800d000e 0x7642c480150f61 0x5c3b2862d0032 0x444578005001a) (w 0x4ac0b64015800e 0x50c0f780df02c6 0x1c0088005001a 0x6640894005802a)) (q (w 0x16fc3ae821b0196 0x1c0088015000a 0x3fc04c4005801a 0x229c1bb84690c96) (w 0x14c37482010422 0x24ac3b686c0800f 0xac4bf4007800e 0x1da4000866b0f2e))) (q (q (w 0x164403f8746801b 0x4602982010aae 0xb3c19185650b15 0xfbc08480450662) (w 0x181408a829d0cb6 0x14c24f876d02da 0x35c00385c7000a 0x15bc2d189030d8a)) (q (w 0x15ec2be85370a52 0x1b144f284db0b0a 0x1425080111206 0x1e374800d0dde) (w 0x22ac02680b70b21 0x1d1c06f888b0e8a 0x1e00389870792 0x1dbc2c881370e89))))))))) (q (q (q (q (q (q (q (w 0x1e003867f007a 0x802006c01b130d 0x111c000805303c6 0x364c3800d07a2) (w 0x1bba008c0d90345 0x171c27d80531396 0x18841bf81610792 0x261c00686c5000e)) (q (w 0x3428086e9139a 0x1e00683e10cfe 0xd7c19284fb13c9 0x14ec2bd84350872) (w 0x56431080d502ce 0xcdc0f1806d088e 0xbe41d383c9079e 0x19ac00286a706fe))) (q (q (w 0x261400385e90002 0x36029820100a6 0x2614075828f12fd 0x3402984cf0dd2) (w 0x140200ac605000e 0x112200bc54b12ee 0x660e2838b0b0e 0x13ac1828333073a)) (q (w 0x3e421c84350ab2 0x99c298857b0b26 0x1436b80170796 0x34376826700a6) (w 0x433580070bd2 0x226403582a0802f 0x261410081b909f6 0x152c4bb824f0dd2)))) (q (q (q (w 0x1bb41338053085e 0x19ac00385e9001a 0x181400a82a90002 0xffc00c4015802e) (w 0x10d427583070666 0x15ec2c980f90872 0x5c36280150a62 0x99c02980050dae)) (q (w 0x1bb41e580010cd6 0x5600385e9001a 0x1bbc4f2870907c1 0x19ac133800509fe) (w 0x3437683cb0002 0x141433f80070bd2 0x80200ac0150cfe 0x5b409285910bc2))) (q (q (w 0x33c06a8621122e 0x14c3358605002a 0x5600385e90002 0x91c41f852b1225) (w 0x14c21789850402 0x5e00380cf001a 0x13f41d188d907d1 0x26141008247107e)) (q (w 0x10bc00b80530dd2 0x5e00380cf001a 0x101400cc5010d89 0x6e4035401b802a) (w 0x1544381824f09d6 0x261410085850afe 0x99c029801b086a 0x3437680170796))))) (q (q (q (q (w 0x433580070bd2 0x1554127401b800a 0x261410085850aa2 0xf2c1338053086a) (w 0x17a400686ed002e 0x14000866b000e 0x1bba003c01b088e 0x101420486c509fa)) (q (w 0x136a003c015000e 0x1c4c125400d8ac2 0x48a00ac46509d6 0x19c32e40178532) (w 0xbe431f85390e22 0x14e40ff401b86ee 0x761b9874d079a 0x1e0a00fc9270cfd))) (q (q (w 0x7cc1af82950036 0x4840ae8727106e 0x14c1bf83c905f2 0x1b427080d08037) (w 0x1c9c00d80688043 0x1eb449386930042 0x4843e982f900a6 0x6e4e68447003e)) (q (w 0x273400d87410049 0x11b4252401b93a2 0x6c4e6844711c6 0x1a4c0fa86ee8037) (w 0x6e00d801f124e 0x2aa011c5710c81 0x13ea012c48306ee 0x7d435f40278036)))) (q (q (q (w 0x9c4e886750d12 0x1b404f886e8053 0xd6c17182e9063e 0xae17c863f0eb2) (w 0x20fc067870f0f55 0xac1af82330722 0x741bf83c90242 0x7c00d802900a6)) (q (w 0xae014815d004a 0x8cc136833b0965 0xf440d781fb08ca 0x1c0c2ec82c109d6) (w 0x16142bf800b0ac6 0x19ec1e484db08b2 0xcec43a400b8c52 0x19e41b9836f1012))) (q (q (w 0x1a1433183570016 0x2e1e486710d06 0x1f8419d83c910e9 0xdcc01188090c82) (w 0x20fc44480108047 0x1b40f184d7071a 0xd6c1748089063e 0x57431f87590082)) (q (w 0x1a32008c2f906fe 0x33c037847b115a 0x6bc1c881df107e 0xd7c1bb83690466) (w 0x741bf80530022 0xdfc17c82ef0016 0xac01480270036 0x1abc3ed85b08017)))))) (q (q (q (q (q (w 0x1a1c33982a70cce 0x9c014802b0016 0x233c2af84e68017 0x12d425781fb08ca) (w 0x20bc273401189a6 0x169c2b18703119e 0x44240850d0b52 0x1b12008c4d30532)) (q (w 0x52005c00b124e 0x234c47183c90372 0xe0c047401586fe 0x14005401b8532) (w 0x34c1bf400b8dd2 0x9e27e800a803b 0xc46980e9033d 0xae01280298fa6))) (q (q (w 0x191c00ac2650029 0xae0ae802a805f 0x1bb2018c6e9088e 0x18443e54033924e) (w 0x19cc1bf82f9035e 0x1c341af8035864a 0xd5c27e868509a6 0x111c33c83830cc6)) (q (w 0xcc00589cd0062 0xc42238033005e 0xbe002800b139a 0x912018c4470051) (w 0x1404005402f805e 0xac005402f805e 0x111c00e89cd088e 0x760058501139a)))) (q (q (q (w 0x103c1a486b9052d 0x1812015c02f0016 0x134c2ae811708fe 0x185c10b81910246) (w 0x3c435e85ff0ca2 0x185a019c01d004e 0x140c27e85ff0d3a 0xcc32382d303be)) (q (w 0xce00e802f0016 0x1abc1fd8115002d 0x19cc27e86ad0cce 0xac01982d705aa) (w 0x14044fc801d0016 0xd200bc7950016 0xdcc223868306ae 0xa5c3f086470792))) (q (q (w 0x1d0400580270692 0x740178017069a 0x77c28187628057 0xac10b80f107ae) (w 0xd2414b87e10c8e 0xd343a0800b004e 0xce00e802f002e 0x152c37a855b0bdd)) (q (w 0x77c281824d0d3a 0xac10b803305a6 0xa5c3f083c90c8e 0x2c1b987410692) (w 0x9c00b834d005e 0x5c2238165003a 0x14122800b0a02 0x2174008400b930e))))) (q (q (q (q (w 0x238c0e584a48023 0x76223801791a6 0xfa2013c44702c9 0x1dd41d1823306fa) (w 0xae1bf87a7107e 0x1b3a017c2f30755 0x1ba2003c927000e 0x1e4e68007014e)) (q (w 0x912019c11f0d4d 0x111c00a4035800e 0x80433f86ed09f6 0x14c01a89850932) (w 0x12140fc8474802b 0x92422385cf131e 0x1ba400a84a10f42 0x6a00ac98709f6))) (q (q (w 0x80437786ed0f8e 0xd400f80530932 0x144c38015000e 0xe0c00680188037) (w 0x1a4c33f86ef0f8e 0x14c24c82010f56 0x261c00d8007002a 0xbe4011400d800a)) (q (w 0xa5c00840198a02 0x261c1a4803300b2 0x19fc00386930dd2 0xc3400c80150dde) (w 0x1a4c37687c706e6 0x1c02984990402 0x261c00683490066 0xbc00286e9002a)))) (q (q (q (w 0x191c4e689870dd2 0x1c005860e801b 0xf7c12e8604800f 0x19fc2c886ef01ca) (w 0x14c1c184fd0932 0x3400389870ee2 0xe02989a70006 0x21d2005c027130d)) (q (w 0x12ac05c84ad04c2 0x238c1e383ad0056 0x1c22382f901de 0x3401a800b0706) (w 0x14c4d38003130e 0x1dca001c0530f56 0x1c411282230102 0x34001801181de))) (q (q (w 0xc2001c007130e 0x2c4c3834d0e82 0x8a00ac003001a 0x6617c85df04d2) (w 0x5428381a1037a 0x2c1b98741006a 0x444c38003069a 0x269c0038987001a)) (q (w 0x261a001c00500a6 0x27343748003005e 0xa003c3e10007 0x4dc001400b8276) (w 0x460998002801b 0xa00ac4ff0005 0x744e640038766 0xbc374401b930e))))))) (q (q (q (w 0x760298985139a 0x33c3d586550031 0x150c2c0816709b6 0xf24273859d0b36) (w 0x134c36284650042 0xa447182f906fe 0x261437686930dde 0x6c0008015088e)) (q (w 0x14c24c801d139a 0x1402989330dd2 0x1607684f48003 0xd044e6802d00a5) (w 0x273400081730002 0x67c469856c802b 0x4008800d0346 0x40058004801b))) (q (q (w 0x14c24e8015001a 0x24000c007139a 0x1e0078000800b 0x2004c0130001) (w 0x2422689cd004a 0x1a8a005c007000a 0x2c48c8017093a 0xc0028001139a)) (w 0x2980070012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h80 h87 h95 h107 h111 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,Z2331,Z3952⟩,⟨Z344,Z1444,Z2753,Z4061⟩,⟨Z600,Z1795,(R u127 (R u125 Z3162 125) 127),Z600⟩,⟨Z784,Z2055,Z3762,Z784⟩⟩,⟨⟨(R u65 Z118 65),Z1264,Z2371,(R Z3976 u117 117)⟩,⟨(R u1 Z411 1),Z1527,Z2859,Z4090⟩,⟨Z634,Z1866,Z3321,Z634⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2137 34),Z3873,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1331 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4012⟩,⟨Z486,(R (R Z1631 u31 31) u64 64),(R u125 Z2943 125),Z4124⟩,⟨Z669,(R u98 Z1943 98),Z3465,Z669⟩,⟨(R Z966 u87 87),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3909,(R Z966 u87 87)⟩⟩,⟨⟨Z281,Z1394,(R (R Z2645 u119 119) u123 123),(R Z4033 u87 87)⟩,⟨(R u107 Z547 107),(R u98 Z1732 98),Z3016,Z4152⟩,⟨Z735,Z2019,Z3618,Z735⟩,⟨(R u18 Z1095 18),Z2262,Z3930,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1224,Z2345,Z3959⟩,⟨Z353,(R (R Z1470 u31 31) u61 61),Z2795,Z4067⟩,⟨Z611,(R u98 Z1826 98),Z3177,Z611⟩,⟨Z788,Z2060,Z3814,Z788⟩⟩,⟨⟨(R u65 Z128 65),Z1277,Z2378,Z3985⟩,⟨(R u65 Z437 65),Z1538,Z2897,Z4096⟩,⟨Z648,Z1887,Z3339,Z648⟩,⟨(R u82 Z903 82),(R u98 Z2152 98),Z3879,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1341,(R u34 (R u18 Z2557 18) 34),(R Z4018 u87 87)⟩,⟨Z504,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2948,Z4132⟩,⟨Z703,(R u98 Z1950 98),Z3560,Z703⟩,⟨(R u82 Z998 82),Z2223,Z3914,(R u82 Z998 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1413,Z2678,Z4038⟩,⟨(R u107 Z554 107),(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),(R Z4158 u117 117)⟩,⟨Z761,Z2040,Z3637,Z761⟩,⟨(R u82 Z1115 82),Z2275,(R Z3935 u117 117),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1228,Z2359,Z3965⟩,⟨Z391,(R u125 Z1483 125),(R u63 (R u55 Z2814 55) 63),Z4073⟩,⟨(R Z616 u80 80),(R u98 Z1836 98),(R (R Z3201 u61 61) u64 64),(R Z616 u80 80)⟩,⟨Z792,(R u107 Z2093 107),Z3854,Z792⟩⟩,⟨⟨Z174,(R u18 Z1308 18),Z2448,Z3993⟩,⟨(R u65 Z446 65),Z1542,(R (R Z2907 u119 119) u128 128),Z4104⟩,⟨Z653,(R u34 Z1911 34),Z3432,Z653⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3897,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z4024 u87 87)⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),(R Z2962 u123 123),Z4137⟩,⟨(R Z718 u80 80),Z1991,Z3579,(R Z718 u80 80)⟩,⟨(R u82 Z1009 82),(R u107 Z2253 107),Z3919,(R u82 Z1009 82)⟩⟩,⟨⟨Z310,Z1426,Z2682,Z4050⟩,⟨(R u107 Z558 107),(R u107 Z1777 107),Z3117,Z4163⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2044,Z3735,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1126,(R (R Z2302 u47 47) u61 61),Z3940,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1251,Z2367,Z3971⟩,⟨Z402,Z1504,(R u63 (R u55 Z2821 55) 63),Z4078⟩,⟨Z622,(R u98 Z1840 98),Z3221,Z622⟩,⟨Z796,(R u107 Z2106 107),Z3861,Z796⟩⟩,⟨⟨Z185,(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z4004⟩,⟨(R u65 Z452 65),Z1551,(R Z2911 u128 128),(R Z4109 u117 117)⟩,⟨Z659,(R u98 Z1936 98),Z3458,Z659⟩,⟨Z917,(R u107 Z2205 107),Z3903,Z917⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1389 u95 95) u123 123),Z2630,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u107 Z542 107),(R u98 (R u65 Z1695 65) 98),Z3003,(R Z4144 u117 117)⟩,⟨Z722,(R (R Z2008 u111 111) u119 119),Z3596,Z722⟩,⟨Z1025,(R u107 Z2257 107),Z3924,Z1025⟩⟩,⟨⟨Z331,Z1437,Z2696,Z4056⟩,⟨Z590,(R u107 Z1789 107),(R (R Z3122 u123 123) u128 128),Z590⟩,⟨Z780,Z2051,Z3756,Z780⟩,⟨(R u55 Z1145 55),(R u125 Z2321 125),Z3946,(R u55 Z1145 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1202,Z2332,Z3954⟩,⟨(R Z347 u87 87),Z1446,Z2776,Z4063⟩,⟨Z601,(R u34 Z1811 34),(R u127 (R u125 Z3163 125) 127),Z601⟩,⟨Z785,Z2056,Z3763,Z785⟩⟩,⟨⟨(R u65 Z125 65),Z1265,Z2374,Z3977⟩,⟨(R u1 Z414 1),Z1528,(R u55 Z2860 55),Z4092⟩,⟨Z645,Z1875,Z3325,Z645⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2145 98),Z3874,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1332 82),(R (R Z2487 u80 80) u128 128),Z4014⟩,⟨Z489,Z1643,(R u125 Z2944 125),Z4126⟩,⟨Z670,(R u98 Z1944 98),Z3467,Z670⟩,⟨(R Z969 u87 87),(R (R u107 Z2220 107) u123 123),Z3911,(R Z969 u87 87)⟩⟩,⟨⟨Z282,Z1400,(R (R Z2646 u119 119) u123 123),Z4034⟩,⟨(R u107 Z548 107),(R u98 Z1735 98),Z3017,(R Z4153 u117 117)⟩,⟨(R (R Z747 u31 31) u47 47),Z2020,Z3619,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1109 82),Z2266,Z3931,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1225,Z2356,Z3960⟩,⟨Z385,(R (R Z1471 u31 31) u61 61),(R Z2804 u117 117),Z4069⟩,⟨(R Z612 u80 80),(R u98 Z1827 98),(R (R Z3198 u61 61) u64 64),(R Z612 u80 80)⟩,⟨Z789,Z2063,Z3816,Z789⟩⟩,⟨⟨(R u65 Z129 65),Z1282,Z2379,Z3986⟩,⟨(R u65 Z440 65),Z1539,Z2898,Z4098⟩,⟨Z650,Z1893,Z3375,Z650⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3881,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),(R Z4019 u87 87)⟩,⟨(R Z509 u66 66),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u125 Z2955 125),Z4134⟩,⟨Z704,Z1955,Z3572,Z704⟩,⟨(R u82 Z1000 82),Z2242,Z3916,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1421,Z2679,(R Z4045 u117 117)⟩,⟨Z555,(R u98 Z1740 98),(R (R Z3096 u59 59) u64 64),(R Z4159 u117 117)⟩,⟨(R (R Z772 u80 80) u111 111),Z2041,Z3639,(R (R Z772 u80 80) u111 111)⟩,⟨(R u82 Z1119 82),(R (R Z2297 u47 47) u61 61),Z3936,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1231 u87 87),Z2362,Z3966⟩,⟨Z398,(R u125 Z1492 125),(R u63 (R u55 Z2815 55) 63),(R Z4074 u117 117)⟩,⟨(R Z617 u80 80),(R u98 Z1837 98),(R u125 Z3209 125),(R Z617 u80 80)⟩,⟨Z793,(R u107 Z2094 107),Z3858,Z793⟩⟩,⟨⟨Z175,(R u82 Z1316 82),(R (R Z2456 u47 47) u64 64),Z3994⟩,⟨(R u65 Z447 65),Z1545,(R Z2908 u119 119),Z4105⟩,⟨Z656,(R u34 Z1916 34),Z3437,Z656⟩,⟨(R u82 Z912 82),(R u98 Z2161 98),Z3899,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1369,(R u98 (R u82 Z2587 82) 98),(R Z4025 u87 87)⟩,⟨Z517,(R u98 (R u65 Z1689 65) 98),Z2966,Z4140⟩,⟨(R Z719 u80 80),Z1997,Z3589,(R Z719 u80 80)⟩,⟨(R u82 Z1010 82),(R u107 Z2254 107),Z3921,(R u82 Z1010 82)⟩⟩,⟨⟨Z320,Z1427,Z2690,Z4052⟩,⟨Z559,Z1778,(R (R Z3118 u123 123) u128 128),Z4164⟩,⟨(R (R Z776 u95 95) u111 111),Z2045,Z3737,(R (R Z776 u95 95) u111 111)⟩,⟨(R u55 Z1133 55),Z2307,Z3942,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1259,Z2368,Z3972⟩,⟨(R Z403 u80 80),Z1509,(R u63 (R u55 Z2823 55) 63),Z4080⟩,⟨Z625,(R u98 Z1841 98),(R Z3229 u128 128),Z625⟩,⟨Z797,Z2115,Z3863,Z797⟩⟩,⟨⟨Z187,(R u82 Z1325 82),(R (R Z2482 u111 111) u128 128),Z4006⟩,⟨Z455,Z1606,Z2912,Z4110⟩,⟨Z660,(R u98 Z1937 98),Z3460,Z660⟩,⟨Z952,(R u107 Z2211 107),Z3905,Z952⟩⟩,⟨⟨Z275,(R (R Z1390 u95 95) u123 123),Z2636,(R Z4030 u87 87)⟩,⟨Z543,(R u34 (R Z1729 u2 2) 34),Z3004,Z4146⟩,⟨(R Z723 u80 80),(R (R Z2009 u111 111) u119 119),Z3614,(R Z723 u80 80)⟩,⟨Z1038,(R u107 Z2258 107),Z3925,Z1038⟩⟩,⟨⟨Z333,Z1438,Z2697,Z4057⟩,⟨Z594,(R u107 Z1790 107),(R u127 (R u125 Z3151 125) 127),Z594⟩,⟨Z781,Z2052,Z3758,Z781⟩,⟨Z1182,(R Z2324 u111 111),Z3948,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1222,Z2333,(R Z3956 u117 117)⟩,⟨(R Z349 u87 87),Z1447,Z2793,Z4064⟩,⟨Z605,(R u34 Z1812 34),(R u127 (R u125 Z3166 125) 127),Z605⟩,⟨Z786,Z2057,Z3764,Z786⟩⟩,⟨⟨(R u65 Z126 65),Z1273,Z2375,Z3980⟩,⟨(R u1 Z423 1),Z1529,(R u55 Z2862 55),(R Z4093 u117 117)⟩,⟨Z646,Z1880,Z3333,Z646⟩,⟨(R u82 Z901 82),(R u98 Z2148 98),Z3875,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1334 82),(R Z2537 u117 117),Z4016⟩,⟨Z497,(R (R Z1653 u80 80) u95 95),(R u125 Z2945 125),(R Z4128 u117 117)⟩,⟨Z694,(R u98 Z1948 98),Z3553,Z694⟩,⟨(R u18 Z986 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3912,(R u18 Z986 18)⟩⟩,⟨⟨Z287,Z1401,Z2647,Z4035⟩,⟨Z550,(R u98 Z1736 98),Z3071,Z4154⟩,⟨(R (R Z748 u31 31) u47 47),Z2031,Z3620,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2267,Z3933,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1226,Z2357,Z3962⟩,⟨Z386,(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2808 55) 63),Z4070⟩,⟨(R Z613 u80 80),(R u98 Z1828 98),(R (R Z3199 u61 61) u64 64),(R Z613 u80 80)⟩,⟨Z790,Z2064,Z3823,Z790⟩⟩,⟨⟨(R u65 Z130 65),Z1286,Z2380,Z3988⟩,⟨(R u65 Z441 65),Z1540,Z2904,Z4100⟩,⟨Z651,(R Z1901 u117 117),Z3412,Z651⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3895,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),(R Z4021 u87 87)⟩,⟨(R Z510 u66 66),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u125 Z2956 125),Z4135⟩,⟨Z705,Z1958,Z3575,Z705⟩,⟨(R u82 Z1007 82),(R u107 Z2250 107),Z3917,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,Z1424,Z2680,Z4048⟩,⟨(R u107 Z556 107),(R u98 Z1742 98),Z3111,(R Z4160 u117 117)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2042,Z3668,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2299 u47 47) u61 61),Z3938,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1235,Z2364,Z3968⟩,⟨(R Z400 u80 80),Z1500,(R u63 (R u55 Z2817 55) 63),Z4075⟩,⟨Z618,(R u98 Z1838 98),(R u125 Z3211 125),Z618⟩,⟨Z794,(R u107 Z2102 107),Z3859,Z794⟩⟩,⟨⟨Z176,(R u82 Z1319 82),(R (R Z2458 u47 47) u64 64),Z3998⟩,⟨(R u65 Z449 65),Z1546,(R (R Z2909 u119 119) u128 128),Z4107⟩,⟨Z657,(R u34 Z1924 34),Z3439,Z657⟩,⟨(R u82 Z914 82),(R u98 Z2163 98),(R Z3900 u87 87),(R u82 Z914 82)⟩⟩,⟨⟨Z244,Z1375,Z2594,(R Z4027 u87 87)⟩,⟨Z518,(R u98 (R u65 Z1692 65) 98),Z2968,Z4142⟩,⟨(R Z720 u80 80),(R (R Z2005 u111 111) u119 119),Z3591,(R Z720 u80 80)⟩,⟨(R u82 Z1011 82),(R u107 Z2255 107),(R Z3922 u87 87),(R u82 Z1011 82)⟩⟩,⟨⟨Z328,Z1432,Z2691,Z4053⟩,⟨Z565,(R u107 Z1780 107),(R (R Z3119 u123 123) u128 128),Z4167⟩,⟨Z778,Z2046,Z3739,Z778⟩,⟨(R u55 Z1139 55),Z2309,(R Z3943 u87 87),(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1260,Z2369,Z3974⟩,⟨(R Z404 u80 80),Z1510,(R u63 (R u55 Z2824 55) 63),Z4084⟩,⟨Z628,Z1850,Z3317,Z628⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2134 34),Z3864,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1328 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4008 u117 117)⟩,⟨Z460,(R (R Z1629 u31 31) u64 64),Z2922,Z4112⟩,⟨Z667,(R u98 Z1938 98),Z3462,Z667⟩,⟨Z963,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3906,Z963⟩⟩,⟨⟨Z276,(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z4031 u87 87)⟩,⟨Z544,(R u98 Z1730 98),Z3007,Z4148⟩,⟨Z724,(R (R Z2010 u111 111) u119 119),Z3615,Z724⟩,⟨(R u18 Z1083 18),(R u107 Z2259 107),Z3927,(R u18 Z1083 18)⟩⟩,⟨⟨Z335,Z1439,Z2699,Z4058⟩,⟨Z595,Z1791,(R u127 (R u125 Z3153 125) 127),Z595⟩,⟨Z782,Z2053,Z3759,Z782⟩,⟨Z1190,Z2329,Z3949,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1223,Z2339,Z3957⟩,⟨(R Z352 u87 87),(R (R Z1469 u31 31) u61 61),Z2794,Z4066⟩,⟨Z607,(R u34 Z1815 34),(R u125 (R Z3175 u117 117) 125),Z607⟩,⟨Z787,Z2059,Z3799,Z787⟩⟩,⟨⟨(R u65 Z127 65),Z1274,Z2376,(R Z3982 u87 87)⟩,⟨(R u65 Z434 65),Z1530,(R u55 Z2865 55),(R Z4094 u117 117)⟩,⟨Z647,Z1882,Z3337,Z647⟩,⟨(R u82 Z902 82),(R u98 Z2151 98),Z3876,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1337,(R Z2539 u117 117),(R Z4017 u87 87)⟩,⟨Z498,(R (R Z1654 u95 95) u128 128),Z2946,Z4131⟩,⟨Z695,(R u98 Z1949 98),Z3559,Z695⟩,⟨(R u82 Z997 82),(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z3913 u117 117),(R u82 Z997 82)⟩⟩,⟨⟨Z288,Z1404,Z2670,Z4037⟩,⟨(R u107 Z551 107),(R u98 Z1737 98),(R (R Z3092 u59 59) u64 64),Z4157⟩,⟨(R (R Z749 u31 31) u47 47),Z2039,Z3632,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1114 82),Z2268,Z3934,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1227,Z2358,(R Z3963 u87 87)⟩,⟨Z389,(R u125 Z1480 125),(R u63 (R u55 Z2811 55) 63),Z4072⟩,⟨(R Z614 u80 80),(R u98 Z1829 98),(R (R Z3200 u61 61) u64 64),(R Z614 u80 80)⟩,⟨Z791,(R u107 Z2091 107),Z3837,Z791⟩⟩,⟨⟨Z172,(R u18 Z1297 18),Z2435,Z3992⟩,⟨(R u65 Z443 65),Z1541,(R (R Z2906 u119 119) u128 128),Z4102⟩,⟨Z652,(R Z1903 u117 117),Z3417,Z652⟩,⟨(R u82 Z909 82),(R u98 Z2158 98),Z3896,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),(R Z4022 u87 87)⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R u125 Z2957 125),(R Z4136 u117 117)⟩,⟨Z715,Z1985,Z3578,Z715⟩,⟨(R u82 Z1008 82),(R u107 Z2252 107),Z3918,(R u82 Z1008 82)⟩⟩,⟨⟨Z308,Z1425,Z2681,Z4049⟩,⟨(R u107 Z557 107),(R u98 (R Z1745 u66 66) 98),Z3113,(R Z4161 u117 117)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2043,Z3733,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1121 82),(R (R Z2300 u47 47) u61 61),Z3939,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1248,Z2365,Z3969⟩,⟨(R Z401 u80 80),Z1503,(R u63 (R u55 Z2820 55) 63),Z4077⟩,⟨Z621,(R u98 Z1839 98),(R u125 Z3213 125),Z621⟩,⟨Z795,(R u107 Z2103 107),Z3860,Z795⟩⟩,⟨⟨Z184,(R u82 Z1322 82),(R (R Z2459 u47 47) u64 64),Z4000⟩,⟨(R u65 Z450 65),Z1548,(R (R Z2910 u119 119) u128 128),Z4108⟩,⟨Z658,(R u98 Z1932 98),Z3452,Z658⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z2200 107),Z3902,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z249,Z1381,Z2624,(R Z4028 u87 87)⟩,⟨Z539,(R u98 (R u65 Z1694 65) 98),Z2992,(R Z4143 u117 117)⟩,⟨(R Z721 u80 80),(R Z2007 u119 119),Z3595,(R Z721 u80 80)⟩,⟨(R u82 Z1012 82),(R u107 Z2256 107),Z3923,(R u82 Z1012 82)⟩⟩,⟨⟨Z330,Z1433,Z2695,Z4055⟩,⟨Z588,(R u107 Z1781 107),(R (R Z3120 u123 123) u128 128),Z588⟩,⟨Z779,Z2047,Z3741,Z779⟩,⟨(R u55 Z1142 55),Z2320,Z3945,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1262,Z2370,Z3975⟩,⟨(R Z405 u80 80),Z1516,(R u63 (R u55 Z2826 55) 63),Z4086⟩,⟨Z633,Z1852,Z3318,Z633⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2135 34),Z3866,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1329 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4010⟩,⟨(R Z484 u2 2),(R (R Z1630 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z4113⟩,⟨Z668,(R u98 Z1942 98),Z3463,Z668⟩,⟨(R Z964 u87 87),(R (R u107 Z2218 107) u111 111),Z3908,(R Z964 u87 87)⟩⟩,⟨⟨Z277,(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z4032 u87 87)⟩,⟨(R u107 Z545 107),(R u98 Z1731 98),Z3015,Z4150⟩,⟨Z725,Z2011,Z3616,Z725⟩,⟨(R u18 Z1094 18),Z2261,Z3928,(R u18 Z1094 18)⟩⟩,⟨⟨Z341,Z1442,(R u55 Z2704 55),(R Z4060 u117 117)⟩,⟨Z599,(R u107 Z1792 107),(R u127 (R u125 Z3154 125) 127),Z599⟩,⟨Z783,Z2054,Z3760,Z783⟩,⟨Z1191,Z2330,Z3951,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
