import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133602810945683) (lf 1117024664621220008) (lf 141838208024582)) (node (lf 7600842271574581174406) (lf 139101174472877) (lf 139104664330421) (lf 7600842271574581174406)) (node (lf 10671579283) (lf 15906480331) (lf 3195205) (lf 10671579283)) (node (lf 12416524455) (lf 1777753) (lf 133054732320846) (lf 12416524455))) (node (node (lf 92919001325703) (lf 16443220149) (lf 7584210991) (lf 92919001325703)) (node (lf 14161436819) (lf 576496490458316832) (lf 4722911483303528431672) (lf 14161436819)) (node (lf 8117414155484147122316) (lf 114363102445710) (lf 102264782405656) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 14161633435) (lf 138553901154406) (lf 11879686315))) (node (node (lf 13624500363) (lf 106115288604825) (lf 132506990739632) (lf 13624500363)) (node (lf 87421443301511) (lf 113812943986823) (lf 2072701) (lf 87421443301511)) (node (lf 35736342749213) (lf 1728595) (lf 105563719991326) (lf 35736342749213)) (node (lf 11879702695) (lf 6376054815) (lf 11879702695) (lf 11879702695))) (node (node (lf 25840603750407) (lf 846779546229620890) (lf 1099011914909499570) (lf 25840603750407)) (node (lf 119307280490633) (lf 15638077641) (lf 1007735) (lf 119307280490633)) (node (lf 864779649745649808) (lf 14832836821) (lf 1523770) (lf 864779649745649808)) (node (lf 132503030849681) (lf 127008761233574) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 9799024774) (lf 133052988022930) (lf 549499634256003114) (lf 9799024774)) (node (lf 7674638256168252850312) (lf 7084401006900703232156) (lf 1135041812513849524) (lf 7674638256168252850312)) (node (lf 12550627467) (lf 14027432077) (lf 3219847) (lf 12550627467)) (node (lf 12416524425) (lf 136903762043081) (lf 126458199326806) (lf 12416524425))) (node (node (lf 110512261243017) (lf 64874944544806) (lf 7449927759) (lf 110512261243017)) (node (lf 99516339658901) (lf 12953460897) (lf 136905574121688) (lf 99516339658901)) (node (lf 423355959239458830) (lf 62127843385361) (lf 1245208) (lf 423355959239458830)) (node (lf 11879686285) (lf 14765605018) (lf 11879686285) (lf 11879686285))) (node (node (lf 95118293049483) (lf 864792845361676440) (lf 1990771) (lf 95118293049483)) (node (lf 118208171532423) (lf 118211393151111) (lf 139104664527037) (lf 118208171532423)) (node (lf 35736342732825) (lf 16309199059) (lf 126454441230366) (lf 35736342732825)) (node (lf 1450033) (lf 1884387) (lf 1450033) (lf 1450033))) (node (node (lf 87420906365063) (lf 68723570860061) (lf 66528306159701) (lf 87420906365063)) (node (lf 7969714099905612644488) (lf 15638012041) (lf 909407) (lf 7969714099905612644488)) (node (lf 1482921) (lf 14832803989) (lf 136351925076026) (lf 1482921)) (node (lf 106114751733905) (lf 62129454243881) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 139104396091565) (lf 10134610055)) (node (lf 10403094675) (lf 1581231) (lf 8121147479) (lf 10403094675)) (node (lf 121506572230805) (lf 1695823) (lf 105562780467216) (lf 121506572230805)) (node (lf 3154485291) (lf 136903761928345) (lf 1884262) (lf 3154485291))) (node (node (lf 9597722763) (lf 1515577) (lf 4722875450107926216784) (lf 9597722763)) (node (lf 1237015) (lf 1745097) (lf 136904768684216) (lf 1237015)) (node (lf 10805829775) (lf 114912858284177) (lf 138548666662936) (lf 10805829775)) (node (lf 15906218125) (lf 14832803997) (lf 15906218125) (lf 15906218125))) (node (node (lf 112711552868493) (lf 549472143847866410) (lf 4501537041969656250418) (lf 112711552868493)) (node (lf 963857191877664902) (lf 1035941177416278150) (lf 139104597409980) (lf 963857191877664902)) (node (lf 88521357631633) (lf 133605092909203) (lf 138549069316126) (lf 88521357631633)) (node (lf 62126769446929) (lf 4353927054535982596134) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 113811198713999) (lf 103916399665309) (lf 139104933028083) (lf 113811198713999)) (node (lf 1269787) (lf 113813212455051) (lf 8658067521) (lf 1269787)) (node (lf 6912598055) (lf 4353854988144777674774) (lf 1572928) (lf 6912598055)) (node (lf 7084346957107568115856) (lf 136904835915977) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 13355901063) (lf 12685090997) (lf 138554371571884) (lf 13355901063)) (node (lf 12013723795) (lf 1433759) (lf 974951) (lf 12013723795)) (node (lf 6936696433977169445004) (lf 114912858267791) (lf 131951059927056) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 1117012018828214424) (lf 2064508) (lf 102816082649227))) (node (node (lf 10403045515) (lf 66524279021593) (lf 132507057856721) (lf 10403045515)) (node (lf 2080563207) (lf 56630687948871) (lf 8389615675) (lf 2080563207)) (node (lf 720663361889681550) (lf 941365585509941392) (lf 1277980) (lf 720663361889681550)) (node (lf 495422350444281894) (lf 139103053717661) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 1171471) (lf 12685107379) (lf 133605898215603) (lf 1171471)) (node (lf 101715094462613) (lf 14564270279) (lf 1056891) (lf 101715094462613)) (node (lf 88521223381137) (lf 14564368595) (lf 131953073193006) (lf 88521223381137)) (node (lf 106114751783081) (lf 127558852821190) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113811198697607) (lf 139100906021021) (lf 139104664576181) (lf 113811198697607)) (node (lf 10537361555) (lf 1679437) (lf 3293443) (lf 10537361555)) (node (lf 126455515512999) (lf 972895731106496662) (lf 138551351017536) (lf 126455515512999)) (node (lf 7718002739) (lf 136905372803241) (lf 7718002739) (lf 7718002739))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 549499634927288394) (lf 1138823)) (node (lf 6493974569610265067656) (lf 139101174472861) (lf 1135043461982863572) (lf 6493974569610265067656)) (node (lf 10671579275) (lf 13758980237) (lf 3342661) (lf 10671579275)) (node (lf 15637749927) (lf 66526426882073) (lf 136353267253326) (lf 15637749927))) (node (node (lf 110511187370119) (lf 16443154581) (lf 909415) (lf 110511187370119)) (node (lf 7748434236364146507923) (lf 576496490458251296) (lf 4722911483302723125304) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 113813011087502) (lf 105563317338136) (lf 8117414157133615890572)) (node (lf 12684992683) (lf 14765670602) (lf 136355548954736) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 136902151184553) (lf 132506990543024) (lf 7453250302387237781643)) (node (lf 118208171548823) (lf 127008023060679) (lf 4722929499901061333052) (lf 118208171548823)) (node (lf 18144022437905) (lf 14430150867) (lf 113260301500446) (lf 18144022437905)) (node (lf 97318524477583) (lf 6375989279) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 43433863667727) (lf 1548349) (lf 133605831098546) (lf 43433863667727)) (node (lf 119309428007061) (lf 14027399305) (lf 1007711) (lf 119309428007061)) (node (lf 864779649745617040) (lf 16443449557) (lf 126456320278586) (lf 864779649745617040)) (node (lf 106114751766673) (lf 1908841) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 9597689991) (lf 1089973376486105234) (lf 1941613) (lf 9597689991)) (node (lf 7674638256168252833928) (lf 9298023808194401697964) (lf 1135043461982617780) (lf 7674638256168252833928)) (node (lf 6862900449933387776138) (lf 15906611405) (lf 86871082516496) (lf 6862900449933387776138)) (node (lf 15637881001) (lf 119311441666201) (lf 133055269191766) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 64874944544790) (lf 7449927727) (lf 900812294115631238)) (node (lf 117108525703317) (lf 869298094524989600) (lf 136905574121656) (lf 117108525703317)) (node (lf 423355959239426062) (lf 132505178595533) (lf 126454038577176) (lf 423355959239426062)) (node (lf 15906250925) (lf 14094516378) (lf 15906250925) (lf 15906250925))) (node (node (lf 112710479093899) (lf 1116998273120764072) (lf 4501537042520553046098) (lf 112710479093899)) (node (lf 711652314142883974) (lf 127007486173319) (lf 139104664395965) (lf 711652314142883974)) (node (lf 35736342732817) (lf 14295916691) (lf 131951999451166) (lf 35736342732817)) (node (lf 35737416622097) (lf 1982691) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 96216999387271) (lf 68723839311901) (lf 66528306159669) (lf 96216999387271)) (node (lf 7969822190145161576596) (lf 8560262142083443769480) (lf 576527830432464990) (lf 7969822190145161576596)) (node (lf 1482925) (lf 9003002018649834406036) (lf 138550948364346) (lf 1482925)) (node (lf 132504104607913) (lf 136905372803303) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 132507057627309) (lf 11208351879)) (node (lf 12013707411) (lf 1581215) (lf 991351) (lf 12013707411)) (node (lf 103914386137229) (lf 4058707078566841466894) (lf 113259361976336) (lf 103914386137229)) (node (lf 3959791659) (lf 977398781112287384) (lf 1966192) (lf 3959791659))) (node (node (lf 10403029131) (lf 4362543129) (lf 4722875450107926216752) (lf 10403029131)) (node (lf 2080579607) (lf 1745101) (lf 1121530463204868280) (lf 2080579607)) (node (lf 10671579287) (lf 132505178595473) (lf 102265050841116) (lf 10671579287)) (node (lf 8707709976289488486540) (lf 16980353229) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 549472143847866394) (lf 134706483716307) (lf 112711552966797)) (node (lf 963857191810515078) (lf 1035945575462789254) (lf 139104597278908) (lf 963857191810515078)) (node (lf 88521357598865) (lf 16309182611) (lf 105564793733166) (lf 88521357598865)) (node (lf 106114751783085) (lf 4353927053985891008550) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 113810124955787) (lf 139100906021045) (lf 136905641320661) (lf 113810124955787)) (node (lf 32437673631771) (lf 13758980235) (lf 8658034801) (lf 32437673631771)) (node (lf 127005338443943) (lf 119311441748167) (lf 126456722931776) (lf 127005338443943)) (node (lf 8855301943827497320616) (lf 136904835915945) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 13356032135) (lf 12416622741) (lf 925807) (lf 13356032135)) (node (lf 14161207443) (lf 105565599940766) (lf 974935) (lf 14161207443)) (node (lf 8117288054694580748428) (lf 114363102478534) (lf 138548129792016) (lf 8117288054694580748428)) (node (lf 102266259734699) (lf 14832787659) (lf 131956831289446) (lf 102266259734699))) (node (node (lf 11476787339) (lf 106115288703129) (lf 132507057856689) (lf 11476787339)) (node (lf 5838725143) (lf 12027664488512367419398) (lf 1007731) (lf 5838725143)) (node (lf 1318945) (lf 1080978823360118928) (lf 138548935098396) (lf 1318945)) (node (lf 495422350444281870) (lf 139103053652125) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 25840603766799) (lf 12685107355) (lf 134156727894226) (lf 25840603766799)) (node (lf 119307280507029) (lf 15638012103) (lf 1056887) (lf 119307280507029)) (node (lf 106113677893785) (lf 14832804051) (lf 136351119769646) (lf 106113677893785)) (node (lf 97318524493969) (lf 127558852821158) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 6420178585566483398790) (lf 106115557138589) (lf 139104933028053) (lf 6420178585566483398790)) (node (lf 102814874558603) (lf 7315497035) (lf 3350935) (lf 102814874558603)) (node (lf 126455112851590) (lf 118761685926038) (lf 1687630) (lf 126455112851590)) (node (lf 11289920815357093109778) (lf 132506789159081) (lf 11289920815357093109778) (lf 11289920815357093109778))))) (node (node (node (node (lf 1204359) (lf 102266662445202) (lf 549499634927288362) (lf 1204359)) (node (lf 7674566190327676371080) (lf 139100905971869) (lf 1135043461982863540) (lf 7674566190327676371080)) (node (lf 12550660251) (lf 14832771277) (lf 3211591) (lf 12550660251)) (node (lf 12416589993) (lf 136903762043093) (lf 138552290541646) (lf 12416589993))) (node (node (lf 92919001391241) (lf 9002857885867424759956) (lf 909391) (lf 92919001391241)) (node (lf 86321931657363) (lf 576496490189815840) (lf 136905641238745) (lf 86321931657363)) (node (lf 1302559) (lf 1712209) (lf 113259898847256) (lf 1302559)) (node (lf 15906218155) (lf 120960373571738) (lf 138554572243056) (lf 15906218155))) (node (node (lf 86321394720907) (lf 136902151184537) (lf 132506722107568) (lf 86321394720907)) (node (lf 118207768879239) (lf 118210990497927) (lf 4722929499901061201980) (lf 118207768879239)) (node (lf 35736342749209) (lf 133605092925651) (lf 117658348077086) (lf 35736342749209)) (node (lf 11879702671) (lf 1859683) (lf 11879702671) (lf 11879702671))) (node (node (lf 87420906365067) (lf 35738222026781) (lf 2007157) (lf 87420906365067)) (node (lf 119309428007049) (lf 15638143177) (lf 974959) (lf 119309428007049)) (node (lf 160532187676712) (lf 14564368533) (lf 131953878499386) (lf 160532187676712)) (node (lf 132504104607917) (lf 66528037642343) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 11208302727) (lf 133053390676114) (lf 8389533805) (lf 11208302727)) (node (lf 3422773267) (lf 9298010295745849426076) (lf 8121147507) (lf 3422773267)) (node (lf 86322065875085) (lf 14832738445) (lf 95667175669776) (lf 86322065875085)) (node (lf 15637749897) (lf 136903762043033) (lf 136353804124246) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 64874944446486) (lf 7449731119) (lf 900812294652502150)) (node (lf 954862087250813074) (lf 178126521466952) (lf 136905573990584) (lf 954862087250813074)) (node (lf 10805829787) (lf 114912858316945) (lf 131951596797976) (lf 10805829787)) (node (lf 12684992653) (lf 1810525) (lf 12684992653) (lf 12684992653))) (node (node (lf 95118293082253) (lf 1116994424494424216) (lf 4501537042520553046066) (lf 95118293082253)) (node (lf 963857191877664914) (lf 127008023044231) (lf 139104127525053) (lf 963857191877664914)) (node (lf 35736342700049) (lf 16309215443) (lf 133051511095326) (lf 35736342700049)) (node (lf 62126769446959) (lf 1892455) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 113809185431687) (lf 106115557187741) (lf 68727329415253) (lf 113809185431687)) (node (lf 7969822190145161576584) (lf 1663051) (lf 8658067577) (lf 7969822190145161576584)) (node (lf 12081004712) (lf 1761367) (lf 113262583201856) (lf 12081004712)) (node (lf 132503030800529) (lf 132506789404873) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 13355835527) (lf 12148170901) (lf 139104127393965) (lf 13355835527)) (node (lf 14161191059) (lf 1532079) (lf 7986896983) (lf 14161191059)) (node (lf 121506572181645) (lf 114912858300615) (lf 117657408552976) (lf 121506572181645)) (node (lf 3959808043) (lf 1117012018962530456) (lf 1982578) (lf 3959808043))) (node (node (lf 11476770955) (lf 8120705081) (lf 4722875450107926020144) (lf 11476770955)) (node (lf 47830836387863) (lf 14228750536) (lf 8389615731) (lf 47830836387863)) (node (lf 10671579279) (lf 132505178579089) (lf 105563585773596) (lf 10671579279)) (node (lf 1433647) (lf 14832738461) (lf 1433647) (lf 1433647))) (node (node (lf 918828891648401546) (lf 549472143847800858) (lf 134706483716275) (lf 918828891648401546)) (node (lf 1253401) (lf 7047028807) (lf 139104060407996) (lf 1253401)) (node (lf 106113677910169) (lf 1089988771796639890) (lf 1425454) (lf 106113677910169)) (node (lf 97318524526737) (lf 128108608643271) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 113811198697611) (lf 103916399599773) (lf 136905641320629) (lf 113811198697611)) (node (lf 10671595675) (lf 13893197963) (lf 8658034753) (lf 10671595675)) (node (lf 127005338427527) (lf 118211661586583) (lf 131954281152576) (lf 127005338427527)) (node (lf 8855234388183685070992) (lf 128108608430249) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 7584211047) (lf 7305658333200028598407)) (node (lf 12013756563) (lf 1581121) (lf 2039929) (lf 12013756563)) (node (lf 8117414157133615939732) (lf 936862535504150670) (lf 85772107743256) (lf 8117414157133615939732)) (node (lf 95669055742090) (lf 14832787611) (lf 133056342933606) (lf 95669055742090))) (node (node (lf 13624270987) (lf 136902151184565) (lf 132507057660081) (lf 13624270987)) (node (lf 87421443301523) (lf 118211393167559) (lf 8255332411) (lf 87421443301523)) (node (lf 18144022470681) (lf 1080978823360086160) (lf 95668115193886) (lf 18144022470681)) (node (lf 495422350444249102) (lf 1135028616360984732) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 43432789811215) (lf 103916399648923) (lf 134156727894194) (lf 43432789811215)) (node (lf 101715094462601) (lf 13490512009) (lf 1056879) (lf 101715094462601)) (node (lf 106113677893777) (lf 16443416787) (lf 105565599039546) (lf 106113677893777)) (node (lf 132503030849705) (lf 1044962122311188646) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 7600842263877932630150) (lf 139101174472885) (lf 139104933028021) (lf 7600842263877932630150)) (node (lf 10537361547) (lf 14027432139) (lf 3326245) (lf 10537361547)) (node (lf 126455515504774) (lf 118761685827734) (lf 126457662455886) (lf 126455515504774)) (node (lf 102816485367955) (lf 136904835670185) (lf 102816485367955) (lf 102816485367955))))) (node (node (node (node (lf 1204363) (lf 133053390684339) (lf 549499634927091754) (lf 1204363)) (node (lf 7674638247921714299016) (lf 139100905906333) (lf 1117027414004367540) (lf 7674638247921714299016)) (node (lf 12550627475) (lf 15906513101) (lf 3318163) (lf 12550627475)) (node (lf 15637815465) (lf 119311441764505) (lf 1753174) (lf 15637815465))) (node (node (lf 110511187435657) (lf 7986421799) (lf 909359) (lf 110511187435657)) (node (lf 117108257235091) (lf 12953559225) (lf 136905641238713) (lf 117108257235091)) (node (lf 423355959239458838) (lf 62127843418129) (lf 117657945423896) (lf 423355959239458838)) (node (lf 12685025453) (lf 14765670554) (lf 138555109113976) (lf 12685025453))) (node (node (lf 95117487743115) (lf 136901614182553) (lf 1085497268139327664) (lf 95117487743115)) (node (lf 118208171532435) (lf 127008023109831) (lf 139104664527069) (lf 118208171532435)) (node (lf 35736342749201) (lf 118211795902611) (lf 1294366) (lf 35736342749201)) (node (lf 792729753094504590) (lf 7718363235) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 113809185431691) (lf 68723839311931) (lf 68727597867123) (lf 113809185431691)) (node (lf 6789122479188201341064) (lf 14564270217) (lf 974943) (lf 6789122479188201341064)) (node (lf 1417385) (lf 16443482325) (lf 133053390143546) (lf 1417385)) (node (lf 132503030833297) (lf 62129454243913) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 13355786375) (lf 3825639475) (lf 139104396091597) (lf 13355786375)) (node (lf 10134659219) (lf 1581243) (lf 8121147495) (lf 10134659219)) (node (lf 103914386186389) (lf 15906480269) (lf 102264245534736) (lf 103914386186389)) (node (lf 8560118009301034123400) (lf 136903762026649) (lf 138552827412566) (lf 8560118009301034123400))) (node (node (lf 1812062219) (lf 64874541793302) (lf 1974385) (lf 1812062219)) (node (lf 954862087519248530) (lf 1679561) (lf 1121530463204868280) (lf 954862087519248530)) (node (lf 10805829783) (lf 132505178595529) (lf 136349643374616) (lf 10805829783)) (node (lf 15906349229) (lf 16980353237) (lf 15906349229) (lf 15906349229))) (node (node (lf 112710479126669) (lf 1531963) (lf 4501537042520552914994) (lf 112710479126669)) (node (lf 963853893275631750) (lf 963883583378350214) (lf 139104597410012) (lf 963853893275631750)) (node (lf 88521357631641) (lf 14430134419) (lf 136350046027806) (lf 88521357631641)) (node (lf 62125695688721) (lf 4353927054535982596166) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 113810124972175) (lf 139101174472891) (lf 68727329415221) (lf 113810124972175)) (node (lf 7969822190145161560200) (lf 13893214411) (lf 8658067569) (lf 7969822190145161560200)) (node (lf 1368103) (lf 4353854988144777773078) (lf 117660629778496) (lf 1368103)) (node (lf 132504104607889) (lf 132506789404841) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 11208417415) (lf 16443154611) (lf 131957301805228) (lf 11208417415)) (node (lf 10403111059) (lf 1532063) (lf 974963) (lf 10403111059)) (node (lf 121508719730837) (lf 114912858300559) (lf 1179664) (lf 121508719730837)) (node (lf 102815948431499) (lf 1117012018962432152) (lf 2031736) (lf 102815948431499))) (node (node (lf 13624254603) (lf 8120639513) (lf 4722875450107657584688) (lf 13624254603)) (node (lf 5838675991) (lf 1630279) (lf 1024123) (lf 5838675991)) (node (lf 10671546511) (lf 132505178546321) (lf 117658213859356) (lf 10671546511)) (node (lf 61026184060943) (lf 16980353181) (lf 61026184060943) (lf 61026184060943))) (node (node (lf 918828892453707914) (lf 549471593488007194) (lf 134706483585203) (lf 918828892453707914)) (node (lf 84122774184073) (lf 14027399367) (lf 1139544861982818492) (lf 84122774184073)) (node (lf 106113677910161) (lf 7852433491) (lf 126455514972206) (lf 106113677910161)) (node (lf 132503030849709) (lf 128108608413863) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 113810124955783) (lf 139100906021037) (lf 139104664576213) (lf 113810124955783)) (node (lf 102814874558611) (lf 113263389532298) (lf 8657969217) (lf 102814874558611)) (node (lf 95668787273862) (lf 118761685926086) (lf 136352327729216) (lf 95668787273862)) (node (lf 1466419) (lf 136905372803273) (lf 1466419) (lf 1466419)))) (node (node (node (lf 84122371432583) (lf 12685058197) (lf 7584211023) (lf 84122371432583)) (node (lf 14161240211) (lf 576496490458316848) (lf 4722911483303528562776) (lf 14161240211)) (node (lf 8117414157133615939724) (lf 114363102478478) (lf 86871619387416) (lf 8117414157133615939724)) (node (lf 102266125508746) (lf 14832722075) (lf 136354877866086) (lf 102266125508746))) (node (node (lf 13624369291) (lf 136901614280857) (lf 132506990739664) (lf 13624369291)) (node (lf 118207768879251) (lf 127007486189767) (lf 1007675) (lf 118207768879251)) (node (lf 18144022470673) (lf 1080978823225868432) (lf 102265185058846) (lf 18144022470673)) (node (lf 495421800352890894) (lf 6376054863) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 43433863553039) (lf 12550824091) (lf 134156727763122) (lf 43433863553039)) (node (lf 101715094446217) (lf 14564335817) (lf 1056863) (lf 101715094446217)) (node (lf 106113677861009) (lf 14295916693) (lf 113262180548666) (lf 106113677861009)) (node (lf 106114751783057) (lf 127558852591782) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7600842271574581174410) (lf 106115557073053) (lf 136905641074869) (lf 7600842271574581174410)) (node (lf 12550643867) (lf 14832738507) (lf 3309875) (lf 12550643867)) (node (lf 11879653543) (lf 118211594469526) (lf 131955220676686) (lf 11879653543)) (node (lf 133603213615283) (lf 1117020816129196200) (lf 133603213615283) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15522d4c34d06ed 0x154a2d5c517039e 0x14422a9c1cf03a2 0x14362a9850d039a) (w 0xc7a288c2df0569 0x155a2a9c32305ae 0x15622abc59b0842 0x155e2ab841d0856)) (q (w 0xf4a2d6c1cb0549 0xf942cb45af82e2 0xe2c15a45b18b22 0x16d620e84ea8b67) (w 0xc82200c1830801 0xbf428845b78022 0xad22ddc3210b73 0x6e22dec32d0662))) (q (q (w 0x73415245bf82e2 0x170e062837c8b83 0x171620d84230b35 0x163624d84930b19) (w 0x167a2ddc5bb0645 0xea22e3c4930932 0x6540dd45c98072 0x173629e853f0b97)) (q (w 0x222e7c1470a2d 0x99c14f45d18406 0x175610e848a8ba7 0x175e16b82df06f9) (w 0xb442ecc32b0569 0x2cc09545db85ae 0x177e10882048bbb 0x17860d181a509a1)))) (q (q (q (w 0x12c22f1c283023d 0x11c422f45e5871a 0x17a61fb84a88bcf 0x14f614982910a79) (w 0x17ae07c80fd0011 0x140a2f6c4f10b31 0x17be27e82ad09f6 0xea22f8c2c70635)) (q (w 0x16ca2f9c3b305de 0x1cc2bd45b3870e 0xefc2c345f58012 0x17e624985828bef) (w 0x15ba2fdc09701a5 0x126c2a2456f8936 0x17fe1d982b48bfb 0x165a300c38d0959))) (q (q (w 0x1312301c571046a 0x124c2a744b5896a 0x59427d84fc8c0b 0x13f617a83a889f7) (w 0x151a303c4710959 0x124c2bb46098782 0x183624985968c17 0x12a2307c47108b9)) (q (w 0x13b42cb461188e2 0x185627985968c27 0x165a30bc40f0885 0xf7a30cc57109ea) (w 0x2ba30dc17307de 0x87e10f8369022e 0xc8418d803d00f5 0x187e17a83a28c3b))))) (q (q (q (q (w 0x150a310c41b0a95 0x99429d4623884a 0x444057453b84ce 0x161a088c09106d2) (w 0xf1c2ca46098c12 0x189e1da811a8c4b 0x18a61c3834706f5 0x18ae0bf81830889)) (q (w 0x110c22082e107fd 0x185630a85928c5b 0x18be16f82e50889 0x18c620d84270ab1) (w 0xcfa319c4270aa9 0xc8231ac2b10566 0x65412a46378596 0x93231cc26904ab))) (q (q (w 0x16b2126c16702d6 0x7e412945ad89be 0x158407982690c77 0xd401d80828c7b) (w 0x18fe2068404806b 0xde2320c40b0881 0x5ac12543798686 0x6040bc424b82ce)) (q (w 0x190e0fc844c82f3 0x6ea322c18b05d5 0x6540df46478392 0x192e1b280ae8c93) (w 0x6ea326c2e70055 0x12d2327c4e90396 0xb5c169465184d2 0x195600c83208ca7)))) (q (q (q (w 0x2232bc1f904a1 0x8dc11646598202 0x1976119822c8cb7 0x194e1918653063d) (w 0x8b232fc1f70455 0x8d4297466182de 0x6542ad46638466 0x4141d3455b8ad2)) (q (w 0x199e11b84a08ccb 0x95a334c32f0569 0x6fa335c4e303f2 0x8cc293466d82e2) (w 0x194429c466f8ae2 0x8dc0aa85288ca3 0x151a0aac5970c06 0xa82338c57b0786))) (q (q (w 0x7e4114467384ca 0x19d60fc84508453 0xe8c2ffc3af0bfd 0x17de2fb857a8cef) (w 0x8aa33cc1710379 0x7e4115467b8166 0x19d633a85608cfb 0x19aa33fc107074d)) (q (w 0x19ae2ca8561032a 0x1a0626a8221099d 0xd52341c4e907a5 0xcbc190468586ba) (w 0x1a2621e84168d0f 0x10fa28ac1530a29 0x138c204468b87da 0xd9c26a468d89d2)))))) (q (q (q (q (q (w 0x15640e585188d1f 0x6e22acc1b5039a 0x8dc2bb41b9832a 0x1a4e15f83208d23) (w 0xeaa34ac2bd06f9 0x103421a4697869a 0x1a661638322886b 0x14d234dc039063d)) (q (w 0x6c1bf453584d2 0xd8415a469d802e 0xc142eb837b0d3f 0x1a8e15e831a8d43) (w 0xffa352c2d906f5 0xffe21f8443030e 0xdfa353c3630569 0xd841d346a98592))) (q (q (w 0xbfc1d346ab856a 0x1abe1ad82b48d5b 0x12a4258821d0911 0xc1435786a08d63) (w 0xf42350c2bd0752 0x84412446af82e2 0x117c23284a08d67 0x12413f81188d6b)) (q (w 0x5962f781648d6f 0x133a262c4650989 0x5c411745ef86c6 0x1aee262845e8d73) (w 0xdea35ec4df0549 0x16cc2e146bf869a 0x1b061b3845a8b87 0xa8a361c349074e)))) (q (q (q (w 0x62c25646c584ca 0x1a941bf418b8952 0x1ab635683aa8d4b 0x2d61e080b5024d) (w 0x1b1e17082d707bd 0xbda364c1af099d 0x1b2e1d383a3007e 0x1062366c4f50541)) (q (w 0x7ac22046cf8616 0x3c16e802c8da3 0x1b4e1f58444805b 0x187236ac2c706fd) (w 0x1a6a36bc3210026 0x197c22f469b807e 0x1b6e05d81268db3 0xab236ec3e3079d))) (q (q (w 0x7c07345038a06 0x1b8621c84a88dbf 0x1b8e1bb801906f5 0x1b9618f80150635) (w 0x1aa416480110645 0x1b8c16883768dcf 0xc6c37282d285a3 0xc2c18083a28dd3)) (q (w 0xf6c0c084b08dd7 0x6c16746ed87e6 0xf82167c3d907b6 0x12a2200c3d90802) (w 0x11c426746ef87d6 0x1bce05981268de3 0x122a37ac5ff0de1 0x1bde22d8463042e))))) (q (q (q (q (w 0xf9424784f3093d 0x1be605d822a893f 0xf3a37dc1090755 0x15409043cf8572) (w 0x1bf61d784ce8243 0x10fa37fc2c706ed 0x8cc152470187d6 0x18a605f86288e07)) (q (w 0x18e20aac1550ce1 0x107421846398972 0x10c624d84ea883b 0xab2000c4f90001) (w 0x2156c5090a02 0xc1c34440018a0e 0x140627885d289f3 0xffa283c3c10db5))) (q (q (w 0x99c15143ff881e 0x600084fe8a13 0x1b0227fc2ef0dd1 0xd7423145d386b6) (w 0x6ac20c468988ba 0x105a360c43f088a 0x1bba36dc4d3035e 0x1b5c1ef470588e6)) (q (w 0x1c1e01d819c8daf 0x4e2384c49309d5 0x2ec095470b8162 0x1c3e1e3844a8e1b) (w 0x22388c35d09a5 0x119422547138026 0x1c5e1e384028e2b 0x130a38cc4bb09d5)))) (q (q (q (w 0x534152471b881a 0x1b6e36d84ce8e3b 0x11ec267471f88f6 0x1c8e07885068e43) (w 0x121a392c34106f5 0x24405647278442 0xdfa048c123023e 0x1c9c26a4729802a)) (q (w 0x5bc1ed4727899e 0x1cb6061837a8e57 0xee61dc83bb0569 0xf621ddc3610bdd) (w 0x10fa2f7c2c307da 0x1102397c2db05ae 0xdf2398c44305c2 0xd1422d47338186))) (q (q (w 0x11e422e473588ee 0x1ce613d816c8e6f 0x21239dc0c506fd 0x5fc0bb473d8606) (w 0x1d0616185fe8e7f 0xf6a3a1c2170409 0x13523a2c3e105b6 0x1040ce474784b6)) (q (w 0x131c22d4749834a 0x1d36166837c8e97 0x1d3e1d4809f06a9 0xea2392c0b10e49) (w 0xd54003809f05ee 0x23c05747518d96 0xad2047c0ed01de 0x1d323a9c3b50762))))))) (q (q (q (q (q (q (w 0x6c0bb474d8192 0x1d5e20784ce8eab 0x1d561ed875507b1 0xfac377835d0d61) (w 0x1d6e37687548eb3 0xad23aec3f70569 0xf623afc389070a 0xb64167476187e2)) (q (w 0xe3c15a42cf87b2 0xd9c35847638722 0x1d9e1f586ef0ecb 0x14461b083050a21) (w 0x12c23a7c74f0745 0xfac3ad4769848a 0x1dae07c83a68eb7 0x12c23b6c28709a9))) (q (q (w 0x79c223476f830a 0xecc37847718826 0xd34375875e8ee7 0x1dd618282b48dd7) (w 0x1bae3af86eb0ee5 0x13423b9c04d0105 0x103c37847778822 0xd242ff8779856a)) (q (w 0x1df600180ca8ef7 0x1ba23bfc2c707b1 0x1d3a374c31b05b2 0x16dc1be478185de) (w 0xd7415a45b78592 0x1e1623d82b48f07 0x1e0238fc71f0569 0x1c8415a47818566)))) (q (q (q (w 0x1d4c1d447218bfe 0xee01d831e8f0f 0x5da3c4c01302ed 0x29c051478b8006) (w 0x12d623384b48f1b 0x1a7a156c2ad0a09 0x11cc22d450585fe 0x1e46180843e8f1f)) (q (w 0x1e4e19583eb0be2 0x1b02334c32b0cd1 0x1e5615a832f07ee 0x1112351c32f0d45) (w 0x69c2684797830a 0xbbc2f847998886 0x1e7610982048f37 0x1b423c8c7910d81))) (q (q (w 0x9741d3479f87de 0x11dc1a484d308c2 0x11861a9876a84bb 0xf7a3b5c2cb07bd) (w 0x25c36a47a182fe 0xb9420047a3813e 0x1194227440187b2 0x1a7634e81768f4b)) (q (w 0xad23b0c2bf0ec1 0x2743ce47a7860e 0xb0419047a984b6 0x1cce2d987328f57) (w 0x12a23d6c4a5099d 0xfdc21f87af898e 0x1ece23c84d28f63 0x10fa3dac47909a1))))) (q (q (q (q (w 0x8aa3dbc2b50616 0x1eb421f47b98162 0xd6436547ad881e 0x13423dec2b50f77) (w 0xc0c02a47bf8356 0x5c04d80088607 0xdf41ac85ba8f83 0x10d23e1c6a90592)) (q (w 0xcd430b44358836 0x1f160e083de8c2f 0x70e00981c30e7d 0x1cfe1b1835908b5) (w 0x134a3e3c0750645 0x27c1d147c98426 0xa1426947cb8752 0xe541588396850b))) (q (q (w 0x69c0d584d4872b 0x5ee0c1817a872f 0x1f360ff847508b9 0x1523e7c1a70885) (w 0x1f4608d811d035a 0x17cc3e9c2bf0569 0x50426f82a08fab 0x3e429c82650a8e)) (q (w 0x14a23ebc1070ac2 0x8cc30187d9871a 0xdec2b887d70fb7 0x1f5e304834f012e) (w 0x16523eec4e304a5 0x9a43ee81f90d76 0x1f2c1d685ff0b32 0x3c427184df05de)))) (q (q (q (w 0x25c1bf82bd013a 0x14e43048671069e 0x1aee083856101f2 0x19ac3eec2910aa9) (w 0x1aec15a836308be 0x27408380f10fae 0x25c1bf82bd06f6 0x19ae3048671069e)) (q (w 0xe9435dc0970011 0x1f7e0ca84048faf 0x1f86164806d0641 0x6f23f1c5ff074d) (w 0xf1420447e582de 0x182437387d68fcf 0xe41d246e78ce2 0xbd418d83230a22))) (q (q (w 0x1b9e28886e68faf 0x5923b2c7650951 0x112c0c9846f08da 0x138c27384e9080a) (w 0x1d403c800882cb 0xfa41f381648327 0xf9e38a84a882cb 0xfa61bb87c106f9)) (q (w 0xf2a236c66107c1 0x165c11b846d0db2 0xe1c1b183850a52 0xb1c37f80b109ce) (w 0x11b633886090daa 0x11943af86670b2d 0x137c34b845f05de 0x2643d1838109ce)))))) (q (q (q (q (q (w 0x4400480bf0a52 0x1bfc3eb846d0b76 0x19c430486d5058e 0xbbc37385f088df) (w 0xf2c1ec82e5056a 0x1bfc3eb846d08de 0x19c430482c70daa 0xdfc373831a88db)) (q (w 0x19c430483770fae 0x155414a856088df 0x8b4115817103f2 0x2c4236859109ce) (w 0xdfc3af8597046e 0x11bc17785b30a52 0x165430483770ce2 0x264008800888df))) (q (q (w 0x11bc39f84630b76 0xddc1bf83c90fae 0x11be23686710c12 0x158422f82690989) (w 0x14e40048107013a 0xeb418287530d36 0x1ab433b83a30b32 0xb2427184df05de)) (q (w 0x1824338846f057a 0x26430f8008898b 0x1cfc34485d306f6 0x11b426282b50792) (w 0x19c423782bd0592 0x138c31e44c58c12 0x18f62a385990b2a 0x15542b881710cb9)))) (q (q (q (w 0x139c31e8295051e 0xdec29c80b10b22 0xaf42ff83610762 0x18a4294846d098a) (w 0x19c423782c90012 0x19ac1d3463d8c12 0x11bc16480090c7a 0x18b231ec6710c12)) (q (w 0x1942316c16703ae 0x12c2328c3ad0762 0xadc27384e90dba 0x11b42c884c50c4a) (w 0x1986304838508de 0x9a427184df0e35 0x65402d864e8ccf 0x75c0f285550ae2))) (q (q (w 0x102c220818502da 0x164c19985170986 0x1a6c29c82690cce 0x119423f83a501fa) (w 0x138c26f84a90eca 0x19841c28599098a 0x11bc15e82f50cee 0x18f42a386090ce2)) (q (w 0xadc27384e90dba 0x11b42c884c50c4a 0x137c328446d88de 0x11b42cb861f08ce) (w 0x19dc2cc86fb0ac2 0x11bc15e863d05ea 0x13142ca86090ce2 0x1a6c335800888cf))))) (q (q (q (q (w 0xeac16483a3060a 0xaf423382b505de 0x119e304867108de 0x6ec0ca87470ac1) (w 0x16ac2aa84e90b32 0xc9402c84df086a 0xc6c16f82b5060e 0x1e403685ab0742)) (q (w 0x16ec1a780390012 0x119c30483730686 0x13a40de446d8ce2 0x1552237c1b50b56) (w 0xc6c196846f00ea 0x4c3af800905de 0x1641f0840102de 0xd0c1a786710b76))) (q (q (w 0x10bc233860906e6 0x19c40c985ba8803 0x18241b98343069e 0x10d42cc446f88ce) (w 0x11b427e867088ff 0xcfc2f9847e898b 0x10bc33884df05be 0xcfe23785ab08da)) (q (w 0xbbc3af85b1086d 0x13a426f833f0636 0xf2c20083730ce2 0x16ac3048467069a) (w 0x17042b8433f88de 0x140c27d828f0472 0x50c24f846908d6 0x64429485970ac2)))) (q (q (q (w 0x1a342d9875f032a 0xca418d82ed05de 0x145c19f8325064e 0x137c262800900da) (w 0xe042ca834f0ce2 0x1894237855506e6 0x151c1e584010b22 0x16ec3048467069a)) (q (w 0x18241b983430ce2 0x102c21f419188ce 0x189427184e90806 0xad42f782e50b22) (w 0xbb417785b90796 0xd0c0c88593069a 0x8e623386090ce2 0x8e418d86a30bb1))) (q (q (w 0x19c41b981910b26 0x64630484670686 0x1d42f985ab08fd 0xc8c00880090072) (w 0x119c1a784df06fa 0xcb419281910c12 0x8e6338832b0b26 0x137c20681650839)) (q (w 0x119c1a685950682 0x5962c882f90c12 0x138c2738715099d 0x119c1a685950682) (w 0x15840b285990c12 0x2431283a90212 0x8e416382c90b22 0xc9419583070b26)))))))) (q (q (q (q (q (q (q (w 0xad41a6834f0ce2 0x59630484670686 0xc7c11cc5c90011 0xd3c33881650b6e) (w 0x5960c8860908ce 0xdf419180110471 0xd3c3388165057a 0x5960c8860908ce)) (q (w 0x15542b882330b59 0x145c0a18295051e 0x242e185290662 0xad415e834f05ea) (w 0x59417784670686 0x19d42a386090ce2 0x16541a084e309ce 0xfa436385910c4a))) (q (q (w 0xd0c17782b5057a 0xd340c8867105ea 0x16dc0b2860908ce 0x6440b282f50012) (w 0x1824233834f0ce2 0x1d42d7855482cb 0xc6c18f8009056e 0xd3c27384e90dca)) (q (w 0xe6c33885f10b22 0x1894304846702ca 0x19c42f88591069a 0x182423381650736) (w 0x8e63f286c68323 0x189421b83e70b61 0x13a426f82390b22 0x16541a084e309ce)))) (q (q (q (w 0xb842888325069a 0x16c19785930b56 0xad419885170aaa 0x119c1a18165060a) (w 0x151c33881910c12 0x8e40c983228473 0x64418282b5057a 0xd3c1a181650736)) (q (w 0x596304867108ce 0x16620c8c2fd0671 0x1d4c2ff853904d2 0x8e611982a08327) (w 0x8cc11542f989be 0xea41ad8774864f 0x1d0c22d43298756 0x99411c432d88c6))) (q (q (w 0xcc61a684628473 0x7dc0fc833f8b2a 0x116c10b846287cf 0x81423143e9869a) (w 0xc9a200c34d07d2 0x40c32c432789ce 0x1aaa217c165083b 0xa640b244678d5a)) (q (w 0xf840c1817688d3 0x52c362446b87b2 0x72c0a686bc88db 0xccc28b446f8466) (w 0x7340e5859308ff 0xc8c1768408893f 0x59427184e900de 0x131438e8516898b))))) (q (q (q (q (w 0x127c26f83e1078a 0xca227dc4690aaa 0xb1c18a80cf012e 0x35436384fb0596) (w 0xc6420e813881ab 0x59406a84fb0596 0xc5420e832881ab 0x2227dc1650596)) (q (w 0xc5c09c80c1017a 0xc5e0b2832905ea 0x3d42b0846d0a71 0x13f60b284df020a) (w 0xc5c294823301a9 0xf14262851709fa 0x164436384fb07c2 0x155424f816f02e2))) (q (q (w 0xa5c2b040d588d2 0x59406a8195098b 0x158206ac4690aaa 0x172c2b044fb832a) (w 0x1bc28b81cb052e 0x15540b284e900b2 0x52417c44fd88d2 0x1f8c3a985390a76)) (q (w 0x2f404d8529074e 0xafc17a85610012 0xc8418f82970596 0x16440b284fd0272) (w 0x354234855502e2 0x107403b863685f3 0x5c42c880d505f2 0x356234855502ca)))) (q (q (q (w 0x11a42aa84e304a9 0x3d429c826501e2 0x9560b281050ac2 0xc5c1c882e10961) (w 0x8c430182330a52 0x1c2a17cc255053a 0xc5e0de822d00b2 0x139c274849f05f2)) (q (w 0x354234855502ca 0x7b404440d584aa 0x15420b8077004e 0x2415a80ad02da) (w 0x2541af82230362 0x47c26984d505ea 0xedc1d383a9023a 0x9942cc85390be6))) (q (q (w 0x137c14f850104c6 0x88e06a825502ca 0x30405e82f50011 0x59409c831f017b) (w 0xbbc1da83a88183 0x14e405280eb0ec6 0x4dc28b85f508da 0x14a4060806f00ee)) (q (w 0x88c11886030466 0xc4414e816509be 0xb2111c0d504aa 0x2240c683210182) (w 0x164c28b844500de 0x88c0e481cd0396 0x11a42aa816501aa 0x59414b856104aa)))))) (q (q (q (q (q (w 0xdec3528466805b 0x2406ac34f0183 0x4dc2fb806900ca 0x11bc28b422382ca) (w 0x95623485550446 0x5c41e283e10b21 0x139c274831708a2 0x11a42aa816509c6)) (q (w 0xd343ed859503f2 0x541bf837d0682 0x15842fb829d0026 0x72c0b28137052e) (w 0x11a42aa82230a2e 0x1ac4301429f805a 0x1664399850105b6 0x1d4c1db83b50716))) (q (q (w 0xa7426f846d0a72 0x59414b85610bee 0xd6c23485550396 0xf434b83a90756) (w 0x954294829f00fa 0x17dc23482230a2e 0x19f42ca407d805a 0x1584273834d0447)) (q (w 0x14a411980b1052e 0x9560b285f70186 0x88a14fc2c308d5 0x59414b856109ce) (w 0x88c3f384008447 0x9541d582ed032a 0x30c06385290466 0x13a403e81390162)))) (q (q (q (w 0x17dc234855509c6 0x59414b8561005a 0x5c4273868280fb 0xf141f382528447) (w 0xadc16685910446 0x11a42aa84e306fe 0xb341f042238bee 0x9560b781710b22)) (q (w 0x88c1a6863b0b29 0x10bc099853904ca 0x158403e80f101ea 0x17dc0b284e3052e) (w 0xa4c2b8402d805a 0xb60b2802d00fb 0x22111c2e507bd 0xb1c1f042f9818e))) (q (q (w 0xf9e0ca85be862f 0xc8c18f82d70651 0x119e16182b4885f 0x15c2235c2c708d5) (w 0x5942d581cd02ae 0x55e2348555005a 0x592236c2a30ae1 0x143a237c02d025a)) (q (w 0x4bc0b2449f839e 0x1a8419144e7805a 0xab415d44fd863e 0xaee0e68702855b) (w 0x16ea097c12f0059 0xf42280c35906e6 0x1a5415a43d1878e 0x3041a185010a07))))) (q (q (q (q (w 0x140417784fc8a03 0xca2237c46f09ce 0xb6c1be44e78bae 0x72428444fd85ca) (w 0xad42cc830b0886 0xb409d84df0bfe 0xa5c2b082930ae2 0x1f6c258450182ca)) (q (w 0x15c4016823102aa 0x55615281650526 0x140427e84450392 0xeac1a184e70b26) (w 0x4b409d84df0752 0xa4c2b8846f005a 0x137c0aa44e782ca 0xa4c2b8802d0276))) (q (q (w 0x9540dc415582ca 0xad417980090796 0x1554274815509fa 0xa5c2b0834308d2) (w 0xb409680c1069a 0x8e429c425582ca 0x145c0a981510a52 0x137c2b082550396)) (q (w 0xa5c23485550276 0x59401682930ae2 0x95623784e70473 0xea427e81930545) (w 0x7342b0823902aa 0xa5c096857104aa 0x4ec0b284df0526 0x11bc2348555005a)))) (q (q (q (w 0x35608080d482ab 0x594097816502aa 0x6542718250825f 0x594098812e82ab) (w 0x11a42aa412f805a 0x3d41db83a88327 0x4ec26f82ba8473 0x53c2948193005a)) (q (w 0xb40b282650a72 0x11b203ec16500fa 0x4ec0b284df0526 0x1f603e8157005a) (w 0x13120abc35b06a9 0x1f62c9816500fa 0x48212ac1710b21 0x13543428411012a))) (q (q (w 0x5441db84d3074e 0x99c132858f0a6e 0x2562c5865704c6 0x11e420880ad0241) (w 0xe9c26a846106ba 0x53c0a883b709a6 0x2b613182650a6e 0xa840e585150cdd)) (q (w 0xb409d84df0546 0x59414985710326 0xb043434121825e 0x99c056858e82a3) (w 0xbd40ca80950242 0x64c271842f05de 0x15c409885f700fa 0x4b414b85610526))))))) (q (q (q (q (q (q (w 0x2560978165005a 0x2b615a83490fc5 0xd4c1e4874b074d 0xc8400487d50e5e) (w 0x2b4158832f02a2 0x1f421782f505de 0x594016812d0262 0xc82090c12f0bee)) (q (w 0x72e19786c105b6 0x72c15a87e70d85 0xbb427184e90242 0x17dc03e842f05de) (w 0xb40968131032a 0x59414b85610326 0x5540c9407d825e 0x158403e859503f2))) (q (q (w 0x1f8a090c165052e 0x4b615883af0e22 0x53c29480b7064d 0x7e409082650a72) (w 0x158404a807d0b2a 0x59414982970ae2 0xfac1ed402d805a 0x25605b865a80fb)) (q (w 0xb4a090c2bf0445 0xb64169412f85b6 0x53e1fb843e8263 0x55602f80630a15) (w 0x5542a1805b0a25 0x596031812a82ab 0x64e05d849b06dd 0x110422283070831)))) (q (q (q (w 0x99634784868397 0x1212151c02301d1 0x144045426584ca 0xeac35682f680a3) (w 0x106623884d0864f 0x11a6076864b01cd 0x1012236c30b082d 0x11b4269446f878a)) (q (w 0x1b8c065446d89a2 0x75c0b6448586f6 0x137e07e83a8890f 0xcee19d82af0679) (w 0x18aa19ec2b30671 0xfec1ed83d905ae 0x79c0f6816c89c7 0x13a601380e889cf))) (q (q (w 0x5fc15544fd82be 0x17fc26a45018302 0x14de1f584408a2b 0x42a2c5c4110f9d) (w 0x9cc268458f807e 0x90c25545ad88fa 0x16c623e84ce8b5f 0xf6a2e4c3370569)) (q (w 0x28410245d987e6 0x17d630985988be3 0x14a22f6c5ed0ae1 0x82a1c1c5970706) (w 0x82e10b84570142 0x17de1bb82db05a1 0x7ac304c1e502d9 0x116c04c87428c27))))) (q (q (q (q (w 0x1a2439f834506f6 0x18de1fc81ca8c4b 0x151a31ec13d0de5 0x11e414245cf8b9e) (w 0x193e05480ee8c97 0x1a9a2e5c4270b95 0x144428a84d3060e 0xacc1c9465185be)) (q (w 0x6ac27c4659855e 0xc0e01b830289f3 0x1bf22e7c5cf0ae1 0x13c4284465b88ee) (w 0x198619a87708a13 0x53a21ac4ef0869 0x13b425a4667865e 0x64e1e08192896b))) (q (q (w 0x1f7a1e0c3c10e19 0x59c31b44ed897e 0x13fe15784fe8c6f 0x20212ec3af04b9) (w 0x34203fc07f0006 0x13b2040c0cd000a 0x13dc15d40cd884e 0xaee27b85c081a3)) (q (w 0x105a24ac4950e31 0x443944417834a 0xc002810a89db 0x6c1eb817a8217) (w 0x5ee17684028037 0x1040d2c1a5033d 0x100e020865287af 0x15a04bc0970195)))) (q (q (q (w 0x9943bb4057861e 0xe6c1bb42658822 0x17061a6845a861f 0x1a7a335c34d0dc5) (w 0x19be1bd837f05b2 0x12b2338c3c70809 0x142a33ac47b06c2 0x8f40b6450b839e)) (q (w 0x16be25585af0cfb 0x95a341c6c909a5 0x15f212bc3a901e2 0xd5c156468782e2) (w 0x12ac2648440855b 0x12c4328844486af 0x1a3e0f583f90d1b 0x1a5615a840f0a29))) (q (q (w 0x126435746a188f6 0xad2351c427078e 0x1344269840f0cea 0x19d634683f70d42) (w 0x19d4268843b0955 0x3361e380cc8d1b 0x5b2350c3eb0ea9 0x1a3c34686a788fa)) (q (w 0x5b233ac67503ca 0x19d4346c27d0502 0x1aae23884aa8d1f 0x12fc0ca8427080d) (w 0x18ee25e863a8d5f 0x1a3c0f583f906ad 0x10440b643578cea 0xd5c121823d0ceb)))))) (q (q (q (q (q (w 0x12640b882288d1f 0xd5c121867c8d63 0x110425387768cfb 0x19f414081e506ae) (w 0x12642ce43578d1e 0x2ec05985268b3b 0x7e424b822a8a4f 0x47401980548cfb)) (q (w 0x125c11440338246 0x50e0a185168453 0x109c2b083e70b21 0x167e0b8859e87cf) (w 0x1112347c02d09d5 0xd3406046bd8666 0xb6c17285a88183 0xb5c16f85a88d87))) (q (q (w 0x2417a85f68d8b 0x16a422f83d50132 0x14141b385d30cd6 0x30434b86c3056a) (w 0x1b0e1a683a70d5a 0x18f2364c0bb0459 0x514150463d81e6 0x11f430c46d98466)) (q (w 0x18c0de46dd8bda 0x16c09546e5885a 0x156428685748dcf 0x7ce0c281f28a1b) (w 0x156611f824702d9 0x15d615c84290625 0x1d52379c3530cfd 0xbd418f46fd82fe)))) (q (q (q (w 0xfac255470380ce 0x5ce0b985d88e17 0x13c613384f10541 0x1e522ecc4e50c7d) (w 0xf8c32044ff89fe 0x7160e2831e8c7f 0x94a278c23509e1 0x6406942538972)) (q (w 0x190605280d28973 0xf22386c7310bfd 0x13dc152471187e6 0x1c6623884d28e2b) (w 0xad238dc1cd0a11 0x1c76221862f0616 0x18ea394c1ef0d79 0x103c15a472f81e6))) (q (q (w 0x1d0e23d86688e67 0x15122d7c3f30b5d 0xd8438e45458a4e 0x1114209875c8e3b) (w 0xcd42e444138886 0x13423a5c4130b93 0xee23aec21d0432 0x181c355871905ca)) (q (w 0xfb419b84448773 0x1dc623e846c8ecb 0xa820bdc17b0dd1 0x40fd46e9846a) (w 0x7ee02d83c08003 0x224ac4270929 0x126c37c4001811a 0x14da3bac1f7011b))))) (q (q (q (q (w 0xf023cac1af034e 0x10b42bd47a380c6 0x1f5e02c83c08f9f 0x15f2174c2e90055) (w 0x164a3edc42d0856 0xb941c947df89de 0x1f9625684ab06c2 0xccc1fc81ed0889)) (q (w 0x198c34885228fcf 0x149c05b851e8cc7 0x8fc256451f86da 0x10ac33c469188fa) (w 0x1be611a86f88cf3 0x15fa2c0c4bb0b01 0x11123f4c42d0842 0x153a3f5c2b507f6))) (q (q (w 0x3cc28346e98dd2 0x1fbe39881908fdb 0x47a3f8c3eb0961 0x85c0b647f3809a) (w 0x1fde13181b28feb 0x46a3f9c2870fe5 0x1b923fcc3b10156 0xfbc2224227844e)) (q (w 0x124624886f88dcb 0x12b237cc0450109 0x16923fdc23f08ea 0x8d42c145a5896e) (w 0x126c24c85888ffb 0x91c1f984aa8b13 0x11040d781ca8fff 0xa2c0d6811a9003)))) (q (q (q (w 0x200e23a84aa835b 0x1672402c1a102d9 0x12fc2b3459d892e 0x2ec11745678976) (w 0x20261408264900f 0x5b22afc4bf0abd 0x203611d880b8482 0x152a407c4bf0a7d)) (q (w 0x12dc2b5450b8a16 0x12dc2a84811897e 0x127e24f85649027 0x15a22a6c4bd0a99) (w 0x4fc29c45658926 0x20560f1816c827f 0x205e0ae81e30555 0x181c39f83fd0725))) (q (q (w 0x5ac40448198d56 0x1bde39f86f69013 0x1ce240bc27f102d 0x574155481b84fe) (w 0xb1c1be481d84da 0x11b63df846c903f 0xdec1bf82d90731 0x7ac1f781ca8733)) (q (w 0x206c15541cb82ce 0x40c06047bf82b6 0x15e0d880569043 0x20520d8c1b50a19) (w 0xefc2ba450d83d2 0x15d61ab8808877f 0x992364c49b0d91 0x124c04a426582d6))))))))) (q (q (q (q (q (q (q (q (w 0x51e0a386e6812b 0x592373c42d0375 0x109c32441658786 0x95e25e82568787) (w 0xcf2324c1e70e95 0x12fc290433d8562 0x1d2e21081bc8a43 0x15ea404c4230b41)) (q (w 0x151a214c5910852 0x158a09fc517027e 0x4f429c48158846 0x208e1a683a2827b) (w 0x15822a6c54d0a7d 0xd9c22f4825897e 0x20a607e8786904f 0x20ae052815901cd))) (q (q (w 0xe9a416c34508bd 0x1934073482f876e 0x9c042464d81d6 0x20ce21185729063) (w 0xad201dc0410075 0x1334386404187fe 0x1c3610b87c887ff 0xc6a2eac3670ba9)) (q (w 0x58c01947c98cd2 0xfc01c8652906b 0x20e610c8288906f 0x27e04e809f08c5) (w 0x134a381c3330e05 0x1c7a41dc6830512 0x11dc416483d8be6 0x20fe1ba83aa905b)))) (q (q (q (w 0x3a2420c2f30745 0x2104365484386be 0x21163a383a89083 0x1512423c0b30cf9) (w 0x340bb451f8a3e 0xf7c175862b0382 0x16a2006c3ed088a 0x1acc22e446788ce)) (q (w 0x18da2a2c4ad0316 0x1a841f583db02fe 0x2de05b867c9093 0x3a4076821b015d) (w 0x1c260168708815f 0x158a425c1950dcd 0x441be45638cf2 0x50c2a3484d802a))) (q (q (w 0x11d437741438a52 0x14a40a68516909f 0x214624c8590829b 0x15f20e7c1cf0cf1) (w 0x2642ef457d8932 0x12a41ea845a8cf3 0x1036206859290a7 0x170a275c57d09d5)) (q (w 0x5042a3457d858a 0x15ea2e1c5710a72 0xb40934855884a 0x29405f80e8824f) (w 0xa7e14f82b490af 0x1a3a0a6c14d0ae1 0x177c32748598c1a 0xb42da485b840a))))) (q (q (q (q (w 0x209e1ad88268b6b 0x1662094c02d0251 0x6041ef485d881a 0x2186078812890bf) (w 0x166a275c02d09d5 0x1f7c2cc459b82e2 0x177601685dc8fbf 0x4aa431c0b302c9)) (q (w 0xb41b8412b805a 0xdbe016836e86e3 0x10c2189c02d0625 0xb431e4431805a) (w 0x125601684948c7b 0x4a2016c02d028d 0x147c1b7414781e6 0xdc628f837090cb))) (q (q (w 0x1de2209c1e50825 0xbaa2f4c4710bd2 0x4aa005c0150016 0x13740dd486780b6) (w 0xade15b831290d3 0xc4e0e682270575 0x46a435c2990aa9 0xa542aa486d808a)) (q (w 0x21c626d82a490df 0x49a10ec21d0491 0x19c190487381e2 0x12b41fb878290eb) (w 0xfdc22247838962 0x21e623d86ee90ef 0x6ae38081ab0da5 0x1a3a43dc4210d1d)))) (q (q (q (w 0x1444045487d885a 0x384045487f81d2 0x4141d440e18236 0x41c04d8326820b) (w 0xbe606482f8820f 0x220619b83350e41 0x112a441c21909a5 0x15a442c4db09b2)) (q (w 0x221e18f8087006e 0x17b4004869b0be5 0xbfc1cb469b8b6e 0x1a6c003807b063e) (w 0x16de2f681d70b6e 0x15542db829707cd 0x1b7415a816d03ae 0x12b433483f707f2))) (q (q (w 0xf9e0e484b10fe2 0x104425486dd02d9 0x16de2f6866707ee 0xad4207875d02d9) (w 0xf9c2f681850b6e 0x10fc25387990c32 0x6142db82b5081e 0x18641f386690bda)) (q (w 0x110c1fb873287cf 0x186433483e7088a 0x13dc2b843e78bda 0xf9e1f384a78b26) (w 0x9240e3872d0535 0xd6c1bb83190036 0x69c13b858b0952 0x12b410c816d0346)))))) (q (q (q (q (q (w 0x129c30c847b0316 0x5b420884cf0bda 0x11ec256818b0432 0x17b41f384a70c32) (w 0x164435885948347 0x1a6e2ff84d289ef 0x186423d81a30bda 0x68e2f683e70562)) (q (w 0x1d5c14d82ff0389 0x129412784a70bda 0x1d7c3348443087e 0x7160d184a7070a) (w 0xbfc18f80590b95 0x15540f8858b09ae 0x72425283f90532 0x103c221843f038a))) (q (q (w 0xe142f6875f0cd2 0x5b20e2c1a3094e 0x17b42d684d104ee 0x7c40e2856083e3) (w 0x103c21f84a507f2 0xe14253875f0cd2 0x68e30c81a30bda 0x100a0e2c47b0951)) (q (w 0x66c0cf800300ea 0x7c61fc81f0833f 0x5b21f3c3f90f2d 0x17b42c584038432) (w 0x1ac60fc808c89af 0x1e5e33383f70f5d 0x1354340858b02d9 0x100a444c5ed0f33)))) (q (q (q (w 0x134c0c584ad0d06 0x17b423d83af1117 0x1e5e3cb85fe911b 0x16dc447c3e70961) (w 0x1d3c17782b507ee 0x17b433487970bd2 0x5422dbc4a7111a 0x16dc30c400b8016)) (q (w 0x1c5c2c845b78346 0x17a61e585950ec2 0x102c26e84d90e32 0x129c2f682e5087e) (w 0x16dc30c82df05da 0x137426c85e88e2f 0x10fc30c82ed0816 0x16dc17284a705be))) (q (q (w 0x117c1f386b28bd3 0xe6c26385e90d56 0xb7c172843f0e2e 0x18641c885ed094e) (w 0xf9c26b45e98b6e 0x132425586b38c32 0xb9421f86190bd2 0x16dc16f85ed094e)) (q (w 0xac416c84a70f92 0x1abc43545e98b6e 0x14a2357c6650ac2 0x1abc2e78547016a) (w 0x3c430c87630b0e 0xeec1ac840b0fc6 0x16dc0d185ff056a 0xbbc17685ed0bd2))))) (q (q (q (q (w 0xd643bd8354816b 0x68c2ff86770f96 0x2d42f685e90b6e 0x221205ac619094e) (w 0x1d7c0bd41a3878e 0x103c20584dd09b2 0xf243078595078e 0x1acc38585910e1a)) (q (w 0x10440b686dd09a6 0x129c3f385ed1112 0x1acc2568619016a 0x10440b686dd09a6) (w 0x186425387e71112 0x129a0bdc5ed016a 0x17b21ddc0b50666 0x5ec25386190f2e))) (q (q (w 0x7f413045b78776 0x1c1c00485cb0ac2 0x21d41cf805900da 0xad416c87c90b76) (w 0x7242f6840f099a 0x1f9c1b0864902da 0x1c740f085550c32 0x2d41dd817b0b6e)) (q (w 0x1bc14d439f894e 0x199c2d68505063e 0x19240f0816d073e 0x1f9c2db83610e3a) (w 0x2d42f68619094e 0x15ec037c3bb02f6 0x177c17284aa816b 0x183c22d877b0142)))) (q (q (q (w 0x3cc29c417b88e2 0xa642e785470a0e 0x13dc1db855503c2 0x1d7c26b858709a6) (w 0x12ac2078231030a 0xf240bd843f088a 0x17b430c84a7049e 0x17fc3d687bc873f)) (q (w 0x1d44263839e8777 0xac4172814f0712 0xf240bd83bb055e 0x129c30c806f0bda) (w 0x12940f8417b849e 0x7c62538619087e 0x161c26d829706e1 0x11c4263875085cb))) (q (q (w 0x161c15c82e486e3 0x7c420787630ebe 0x17b42c8817b0ac2 0x2d425386190702) (w 0x9840dc856082f7 0x5dc001819d073a 0xf7c0b781c10aaa 0xd8422f82b505b2)) (q (w 0x135c0b684d30422 0xf2c23886ab030a 0x724207875f059e 0xfac36987010356) (w 0x1bc2f684dd02f6 0x190a0bdc4a70c32 0x145a0dcc4db09b2 0x21120f8c0b500be))))))) (q (q (q (q (q (q (w 0x129c2f68511087a 0x1bc0bd82df0322 0xae442585608573 0x16c427381c9016a) (w 0x129c30c85ed087a 0x1eea15cc17b0a22 0x1bc167c5c9066a 0xb960bd8511094e)) (q (w 0xd041cfc4650e1d 0x136c26c83a3099e 0x165419c83070322 0x129c037833d0ef2) (w 0x16440c8c6190bda 0xb9419c83070a6e 0x129c30c806f0572 0xae60bd82df0a22))) (q (q (w 0x1bc15c82cf03e1 0xae60bd8511094e 0x75c0ee85b102d9 0xb3e25386190bda) (w 0xb3c22084a50ead 0x15541728339060e 0x5ec28882df0572 0x1bc2f68619094e)) (q (w 0x1bbc2fb84a882f7 0x69c32487ee8573 0x135423d82890b16 0x1bc2f684cf0d02) (w 0xb9620786ca859f 0xe9c33280f5059e 0xb3e2f6806f0746 0x17b436e875d0965)))) (q (q (q (w 0x5ec3b7433982f6 0x6e219ec4a707ee 0xf2c3ad8591078e 0x11940dcc59502f6) (w 0x5b40eb81a709a2 0x18442b08731067a 0x17fc1fb833902f6 0xd0430c85ed059e)) (q (w 0xfdc3d78297094e 0xd0430c82cf0bfe 0xcf6253817b0bda 0xcdc0e481f10dcd) (w 0x15840ca814f0e62 0x129c30c82cf0bfe 0x1ebc14b886b0bda 0x17b416785ff07ee))) (q (q (w 0x53e30c84a702f6 0x12a42c884650345 0x165415883550bde 0x18640bd86110796) (w 0x17b420782f7000e 0x71415a41a380de 0x18640bd840f0346 0x20e425941a38bda)) (q (w 0x17fc23d810509a6 0x8e430c817b056a 0x5ec25441c58bda 0x3342aa41f18c32) (w 0x17bc2b082990b22 0x7c42638371020a 0xf2c0d181c50562 0x5ec03786110b2a))))) (q (q (q (q (w 0x103c208840b0c32 0xf3c2c341058bda 0x16441a18595078e 0xfdc1f582b50ef6) (w 0x136c207810507c6 0x186419e84a709ba 0x1652082c14f0bda 0x1dec2c88757073e)) (q (w 0xfdc1f587210bfe 0x17b430c84db09b2 0x16440c884468347 0x198426a8795034e) (w 0x17b430c82af0766 0x13540d384408323 0x132c25441c58bda 0x1cc40eb81b883e3))) (q (q (w 0x7140f884d108ca 0x5ec30881910e42 0x6462b085ed0c32 0x5b42ff876f0e61) (w 0x17b419c817b0322 0x1e9426741918c32 0x13642b081f90322 0x68c308859509b6)) (q (w 0x129c19e814f020a 0xa5c2f6861902f6 0x53e23d86e0820b 0x5b41ae88830f05) (w 0xfe420882e5056a 0x1bc222844307ee 0x17428b81e10c2e 0x18642a380630aaa)))) (q (q (q (w 0x17b4253810502f6 0x22040a785c88323 0x151c02e85170322 0x5ec25381050c32) (w 0x172443b414f8bda 0x7840a783af0bfe 0x18c02e85550a2e 0x41425385ed0a8e)) (q (w 0x1ec415a405d8c32 0x5ec25383b3075e 0x5b20a7c5ed0c32 0x10f40ee81d70672) (w 0x161a0c8c619094e 0x2c405d81a38bae 0x6e6082854702ca 0x186425383f70881))) (q (q (w 0x6440dc8554838b 0x53c25484c7038a 0xebc2e182b507ee 0x129c0bd83b3076e) (w 0x53e2f68619020a 0x4142a3805d0781 0x1d6c1e3859080bb 0x7e42b08191852a)) (q (w 0x1364225844f078a 0x1864253817b09b6 0x5ec44585ec8373 0x129c0bd8190838b) (w 0x113a0c8c3c50c32 0x12120f8c22b0e4a 0x112c12383410cfe 0x158413b819102da)))))) (q (q (q (q (q (w 0x136411881f103f2 0x11940bd810509b6 0x714238859508fa 0x17b40a7805d0b0e) (w 0xd0438741918c32 0x12c43f885f70b22 0x129c03784db09b2 0x11c42ca846502f6)) (q (w 0x53c02e8587038a 0x6e202ec6190bda 0x64426a82e50682 0x1194238859500ba) (w 0x1864253806f038a 0x1db202ec5ed029e 0x5142b8406f8822 0x19020c8c5470a52))) (q (q (w 0x63c07780ed002e 0x7b412380250bca 0x1b7414241b987f2 0x1bc0c881b902da) (w 0x17409d85cf0b86 0x186408284a702f6 0x1bb202ec14f0bda 0x1be1fc86110796)) (q (w 0x5b202ec05d0169 0x11f42bd86690356 0x2d6377887900de 0x1a9a082c05d0d1d) (w 0x12c4254841107ce 0xfe433a414f887e 0xfe40b6417b829e 0x172c2b141b9829e)))) (q (q (q (w 0x110c3cb8396838b 0x1a6a0bdc17b0372 0x5ec23e84ad0432 0x1c820a7c14f07ee) (w 0x1d0c19586e10cce 0xcbc2ff414f829e 0x6e625e868e82f7 0x8120f8c4290d1d)) (q (w 0x1564050877704ee 0x151422d845d0d22 0x13aa11cc60708e2 0x10a402e80b5029e) (w 0x1602142c0b5029e 0x53c14283c90472 0x1ff42b640b5816a 0xa16277868e8473))) (q (q (w 0x1a3a167c3330885 0xcd404542e58b1a 0x89c43842f7809e 0xcd611e8802844f) (w 0x876254821d0961 0x181a142c4b70509 0xbbc3e943398ec6 0xcf62de831f0642)) (q (w 0x1dc2142c41b0509 0xd841c9437182d6 0xeee11a86cc873f 0xf3e1ee81c30641) (w 0x1721eec4270d1d 0x18bc399443d851e 0x117c0c283590882 0x11c41fc86ab0c22))))) (q (q (q (q (w 0x112e25b83dc888f 0x1c4a227c42b0b7d 0xca41d586c706a6 0x117c1b385bc86a7) (w 0x24080809d00f6 0xc6c1918353073a 0xd9c12f845e80f7 0x1b1c3a982b50216)) (q (w 0xe7403d80770026 0xc6c182832306a6 0xa3c0d881bc8027 0x6fc0ca849e80f7) (w 0x18c40b7807b037a 0xca42aa832f0d8e 0xc6c00980670072 0x412009c32300b2))) (q (q (w 0xa4c02e407b853a 0xe8c2c783a68217 0x5060a08672853b 0xd4e2b482350ab9) (w 0x11ee02e86210d1d 0x1b3a24fc34d0b39 0x1a3a253c1af099a 0x13842ec44a9892e)) (q (w 0x12f617a842e8967 0xee0e3803b0349 0xea0d2c05b039d 0x1af416783210036) (w 0x6e19981e100e2 0x1fc201dc05d07b9 0xbf439e40718ec6 0x7860ac84e8839f)))) (q (q (q (w 0x1552266c2af0af9 0xfd417544d782ca 0x13a6119867a87eb 0x39c07582e70d3d) (w 0x13ae07b811881d7 0x1c72277c5bd0d25 0x155c34744f78a22 0x173c07d886c8a0b)) (q (w 0x1a3a2a2c13b0b86 0x20440f84559891a 0x123e24785b483e3 0x1fc41b1862f0725) (w 0xc41b43638e16 0xc8c17e83208727 0x164c2d5874a8ac7 0x1606238846c8afb))) (q (q (w 0x1f8a2c7c3b30f01 0x11122cec2b10686 0xa543a445ab87f2 0x12ec2ca45ad84c2) (w 0x16d625f855c8b63 0x13522dbc3f10bfd 0xd2422f45bb8602 0x21d430e45bf88ee)) (q (w 0x176641785c28b97 0xcf4287c4bf0a1d 0x16402d80630abe 0x136425045e98792) (w 0x90415544a189c2 0x16b41d445ed83d2 0x9e407f83b709aa 0xa5c14785c28b5b)))))))) (q (q (q (q (q (q (q (w 0x20922d6c8250b5a 0x12dc2cc45f7851e 0x1876238845a8c33 0x17b205ac3570169) (w 0x187c42045ed82be 0x187e30f86ca8c43 0x1772083c007020d 0x126435c4145828a)) (q (w 0x13be15884ee8bbb 0x1a3a2e5c0030b95 0x13cc24744f589ea 0x13ce2d68618891f) (w 0x222d6c38d0cd5 0x12dc2d3464180ce 0x190e14b88248b4f 0x5b2330c1710129))) (q (q (w 0x9cc0b64665835e 0x105c130466784ee 0x134c20c839d0616 0x62c1e483eb0cce) (w 0x16c430784710c22 0x165c339c8250c32 0x64c2a746758702 0x64e33a83410c86)) (q (w 0x19fe269830b0831 0xfcc1f88667056a 0x1e2c1ef469188e2 0x105c16c819d088e) (w 0x98415a82950bc2 0x134c20c839d0616 0x19cc1ac869108e2 0x1864412860f0792)))) (q (q (q (w 0x91c432419d8b62 0x1a44355819d0cce 0x183c33983c906b2 0x13841a086750326) (w 0x190c1b686190b62 0x179c2cb4193904a 0x105e2d8819d8c32 0x64e2d881930339)) (q (w 0x151a0cec29509ad 0x13cc14a85550f46 0x15c2223c8250c86 0x74438a44d78bee) (w 0x164c3d585bd0a2e 0x13cc1e0805902a2 0x64c24e85f70c06 0x2b41a482f50012))) (q (q (w 0x135c2f983a70752 0x16c430c88250de6 0x111c2bd84f30e46 0x155443385168327) (w 0x118c1e4829509de 0xf0402c85530736 0x2ec41284f30b62 0x15ec0c986190bfe)) (q (w 0x64e3218547088e 0x1ad20e8c2cd0011 0x161c27084d9069a 0x1aea223c5b10326) (w 0x119c3f1867705e6 0x16a41bd83c90586 0x20b41a683310cd6 0x16c40c985870c32))))) (q (q (q (q (w 0x111e223838108c7 0x3041bf810103a1 0x111a080c34d1042 0x132c1d341d1846a) (w 0xa3c2b8425b84b6 0x17a4094444783a2 0xa442aa8293101e 0x74419884470b6a)) (q (w 0x161c30c882d09e6 0x105a094c5b10326 0x16c40c98587069a 0xc7a094c12903a3) (w 0xdda20bc5530f4e 0x12840e8444788a6 0x117c23284630702 0x16c40c98587069a))) (q (q (w 0xa3c11b8520893b 0x179c2d9849d0cc6 0xd3423181d10d5a 0x64c2c3812901e2) (w 0x6fa094c5b10c32 0x9f43d9405f80be 0x74633c845e837f 0x14a2231c47310a5)) (q (w 0x1c340b6413d827a 0x6b60d6811c893b 0x128638c86650de1 0x1bc2265c2bb0b25) (w 0x14a226bc719035e 0x99c36c44ef828a 0x148605f882a89e7 0x11a22dac5b310ad)))) (q (q (q (w 0x344292446982c2 0x17427985708bc3 0x28e05f80a289e7 0x14ec299826b0ad5) (w 0xea40ab83aa84d7 0x14ce17a882882af 0x1eda29dc7630ed1 0x145a2b5c3610a22)) (q (w 0x52e29c85710296 0x3a22d5c1dd0b55 0x13aa0a9c01f02a6 0x16c42ac44eb814a) (w 0xfac2b587668ab3 0x3b410d80e88bd3 0x190e208868a8bef 0x1b92333c4710315))) (q (q (w 0x199c0b6467383d6 0x19e602d87dc8ceb 0x1a2e356875f0571 0x7fe2d881ff0251) (w 0x1a4629b83070da5 0x1c6430386670805 0x103c1d984d48807 0x7041a6869c8c0f)) (q (w 0xfb431783df0c56 0x194430382b50586 0x18260e586088383 0x13b20a4c1490a71) (w 0x135c201462b869a 0x14dc0bf86a08807 0xce43f2417f80fa 0x634174453788e2)))))) (q (q (q (q (q (w 0x18be1ac80e885d3 0x146628c805b0a95 0x166233fc4710cfd 0x1a4e2b085930e36) (w 0x1fda32ac0110ca9 0x1a6e15282a10392 0x1b8a317c35f0c5d 0xa5c196469d8dee)) (q (w 0x156c204432d869a 0xcb41e282970532 0xbe408183ab05da 0x13941a68101018e) (w 0x165424d858709c2 0xcb624985c7092e 0x119a272c4930a9e 0x1ab4345875f08e6))) (q (q (w 0x4061a681010266 0x161c08087930ebd 0xcb424b85950936 0xb5c22385ee8ab7) (w 0x872223c6c1056a 0x1bbc30484530e5a 0x6141f58611109e 0x121c424421d8fe2)) (q (w 0x213c3f88185043a 0x40210ec3eb0c22 0x1c1410e86d30cd2 0x126c2c3832d0ab6) (w 0x111a080c4970b2a 0x1d7c38286ef0c22 0xa6a10ec3eb0d22 0x6140b681d703ca)))) (q (q (q (w 0xa6a223c7f1109e 0xcd43044453849e 0xfac2b5877908a6 0x8742238389070a) (w 0x125c2ca824f0202 0xf6a229c49b0b0e 0xdcc3e244878dfa 0x11d4385821108be)) (q (w 0x114c0ee81d702da 0x161c1f5821d088e 0x93c24b85950936 0x1d041ef41018202) (w 0x5c3e141dd8876 0x111e18b846b0f12 0x1832229c5630569 0x12b2080c8510202))) (q (q (w 0xd14239837b03a2 0x156e1fc888e88d7 0x12ba163c2c708a5 0x9fc0b641d183a2) (w 0xad4231837688a7 0x104426a44af8ebe 0x56407045ef84ee 0x1a2e0c387a081c3)) (q (w 0x1652348c7950515 0x123414245598ab2 0x1a9e1ae86da8d3f 0x1652357c5890d1d) (w 0xedc2f1467f8cfe 0xec43af84668bc7 0x219c2a346b3876a 0x8c404646b58a2e))))) (q (q (q (q (w 0x145c02d857c8d73 0x7ec287425584aa 0x17414784fa83f7 0x143e1f186a289f7) (w 0x85c385844f0b21 0x7242fa816d047a 0x15f602e81e503d6 0x103c05980eb0a51)) (q (w 0xaa424e84d10a8e 0x1740f281eb0526 0x15f410a82170162 0xa4c2a346bb89f6) (w 0x1b2e02e80bb0d7b 0x7940b682110d75 0x8ba35dc05d03d6 0x80425c46cf89b6))) (q (q (w 0xf7c0a183cb01d6 0x10ec20786b507b6 0xa4c154849d09a2 0x5bc10a82170422) (w 0x7dc36781710b22 0x7ac0f2816d0d76 0x1740f784fb0afa 0x12740ee84d08403)) (q (w 0x5bc0b885910402 0x5b410b86bb0d9e 0x7ac0fb84fb0afa 0x21a20eec05d03ca) (w 0xc840aa42018392 0x7743ef42a980b2 0x81c2c0861487bf 0xf7c147846d042e)))) (q (q (q (w 0x116a0eec05d03ba 0x2841efc40b08de 0x81c10284710832 0x137426c861506e2) (w 0x11ba21dc05d051e 0xf7c268446d8816 0x81405084dd09b2 0x138c2ee859087bf)) (q (w 0x10442c387f50176 0x11dc15a87310d4a 0x7740fb83df08aa 0xa4c27d843b0a8e) (w 0xa3c10280a10132 0x11bc2e943df80ba 0x127626e84d9056a 0x17740b786c70b21))) (q (q (w 0x68a25cc4db045e 0x68e25c80b10d96 0x16a425cc8070b0d 0xfb416d859102e2) (w 0x102c24e81a3088a 0x85c38684d109ee 0x7dc26d860707be 0x13ec21d854703ba)) (q (w 0x164210bc05d0526 0x1d1422282db8a1e 0x140bb85ff0346 0x81c10681690e1a) (w 0x10ec10b85950796 0x13ec0da805d051e 0x19ea0bbc1dd03ee 0x8c4122852909b6))))))) (q (q (q (q (q (q (w 0xa4c2a385f503ee 0xf2a0d1c17700ba 0x776424870b08aa 0xe34300820b06f5) (w 0x2cc05d85290b0e 0x7742c885dd0162 0xa3c0fb81b50346 0x5dc2a385f50fbe)) (q (w 0x5b20bbc05d0526 0xaa20d1c05d03d6 0x21c1b587350262 0x129c26480570082) (w 0x111422183fb031a 0x24c0d186e50792 0x5b400280070142 0xa041ab879d040e))) (q (q (w 0x84c02e826f0506 0xb3a02bc05902ee 0x145c0f787e70cca 0x151c031805b0af6) (w 0x15ea043c05d0bea 0x151c031805b08fe 0x5dc109808700ae 0x98c27d825080af)) (q (w 0x158426c81f702ee 0x21e0bb805d04de 0xa340b887950b21 0x24e2fa824f0786) (w 0x9fc2c881cb02d9 0x15841e1809302e2 0x17402b8087087a 0x5b202bc1770426)))) (q (q (q (w 0x1874043c3c90b5e 0x1e7410380a108e2 0x18543ef826f0502 0x15a049c21300ba) (w 0x1740bb80930526 0x24e32b859480af 0xfac42483350795 0xf4431f84048143)) (q (w 0x136c26c8595078e 0x5de0b884fb09ba 0x15ec1df83310b0d 0x145c192866900b6) (w 0x11d40b686490826 0x17422e86890c6e 0x42c2a385f500ae 0x5de0bb83cd0792))) (q (q (w 0x13ec0bb81c9089d 0x1824236844082ef 0x13641f588490142 0x1642050c05d09ba) (w 0x6d42fa80a102ee 0x137433640a189f6 0x9f424084d282ef 0x1044207816d056a)) (q (w 0xf2c1e741a380ba 0xfb415f81bf088a 0x1e6420881a302da 0x16420e5c05d0ce6) (w 0x13740e581dd8cda 0x82e2bd80a109f6 0x77210bc68102d9 0x16c0eec4fb09ba))))) (q (q (q (q (w 0x85a128c5470a2e 0x8ba10bc05d0f3e 0x2ec2b081f90e56 0x10e43bf8587051e) (w 0x16541e58575042e 0x16c105825109b6 0x28402e85470a2e 0x82c33485bf0af6)) (q (w 0x151c28b805b00ae 0x85a128c57b0142 0x72c2c842178346 0xccc0df8595019a) (w 0xb3c14785610816 0x174050857b03de 0x57444340cd84a2 0x63410580590112))) (q (q (w 0xccc20880cd02da 0x9440f78729059e 0x3362bd805d0142 0x3320e5c68d00b9) (w 0x1772066c05d0526 0xf3c222420b83f2 0x17fc33483ed057e 0xbec1564251875e)) (q (w 0x1024226845105aa 0x2e435183d3080a 0x5c41e3820b0176 0x13640fc82510b22) (w 0x2e62bd84dd09b6 0xf2c05c828f0ac1 0x151c06684fb0892 0x2e602e80a10216)))) (q (q (q (w 0x82e0b681e50885 0x117439b8669098e 0x1b5a128c05d0d12 0x19a41f682bf0e52) (w 0x117c207835b056a 0x82a154c05d09a2 0x131c1b384790cd2 0x165412883c90552)) (q (w 0x6d40e5810b0172 0x174050857b00ae 0x131c15440b9819a 0x174149879f094e) (w 0x19a426384428217 0x42c1e4882708ba 0xb6a085c05d03d6 0x82e02e86d10f3e))) (q (q (w 0x1740f5817b0dc9 0x5ec338859082f7 0x165426e84d90816 0x15ec06680b90216) (w 0x6d427d80570142 0x2e408585950416 0x15c0da857b019a 0x1cc428a40b98142)) (q (w 0x172402f8516819b 0x1a2402fc17109ba 0x1644221820b0b2a 0x15c27d879f0792) (w 0x42e02e81eb0172 0x13ec344805f0fd5 0x1740f580b900ae 0xf24050810b081e)))))) (q (q (q (q (w 0x18c35e405f879a 0x11bc22e417b80ba 0x13ec26e84d90992 0x284085840b00ae) (w 0x137426c84068417 0x1b2c09d812a84a3 0x1b1c36285010b0e 0xa4c2df8547056a)) (q (w 0x103c05c805702f6 0x17c2c886e50216 0x82c02e81eb0142 0xc9426e82b680bf) (w 0x16441f786e507b2 0x17c1e5817b02ee 0x17405c84fb03d6 0x14542ff81a280bf))) (q (q (w 0x7e412b410b8396 0x6fc2ca828f0ac2 0x1d542c841a380ba 0x6d422481770796) (w 0xf020bbc05f09f6 0x161c1498547027e 0x5dc2ca805d0d8a 0x10440b681a3076e)) (q (w 0x944085833705da 0x5de050805f09f6 0x13740bb86470199 0x28402f84fb0396) (w 0x28402f810b05c2 0xfb432384448217 0x77408584fb09ba 0x17fc2ba82168217)))) (q (q (q (w 0x17c02e80a10892 0x1a520bbc1dd0216 0x165423781cb0d12 0x137426c810b02ee) (w 0x28402f805709f6 0x5ec27d82008217 0x42c20580cd0172 0x28402f81cb02f6)) (q (w 0x9f41b8405f8172 0x151c02d85168143 0x336286805c8173 0x151c0ae80b90255) (w 0x42e09d805d0526 0x2cc085863d0a71 0xa3c2b082930a8e 0x2e40a3410b80ba))) (q (q (w 0x14a40ad815f0a72 0xa4c2a3813b0216 0x42e02e828f0ac2 0x72406680b90375) (w 0xa4c05084fb09ba 0x14a2050c05f00ba 0xaac1188245108e 0x15842ca810b0142)) (w 0x1741498547051e 0x143 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34456525915544701768908806),(5,72846340893923491622494343),(6,8892371093803142553798),(9,73450766932760106836213934),(13,1085481322133446801),(22,292759816382890001),(25,544755279439118145865691332752),(26,6494024117452704669832),(29,105561304514607),(32,76473708761179823500034248),(40,62871706577759590912499848),(43,12013543471),(46,1572993),(47,16174293039),(55,9335174030110903435433),(56,9187564043224837718169),(61,67078129041473),(62,1121528813870399654),(63,927837191354318991),(64,117658348617879),(67,9187577551823958343852),(70,47832514314271),(71,534854176828936409132123234440),(72,544757697290793403921059741836),(73,1089938184059969578),(74,66526292262937),(75,711653963477475462),(79,133605830647955),(80,9335174030657772855343),(81,64987511238522682488291475),(86,1139544310079357082),(87,534854175943384603354314457224),(90,1139547611097399374),(91,517961789863297049),(94,932356733967474839),(96,133605092442262),(104,508942495175147545),(106,118208171524243),(112,4462667441651053929332178511077516),(117,66800678634040638034854036),(128,16174211131),(130,105561304514670),(131,113262248255635),(136,121508115734677),(144,1040450824827379878),(147,17594266632214),(148,1458299),(149,17594266599438),(150,139102516641946),(151,1049465171377447046),(152,1035947225669755014),(158,85772107784223),(159,86871888756769),(160,4722659249284775665693),(161,86871620321313),(162,35736208482318),(164,85766269313049),(165,105563586428961),(166,105563317993505),(167,1139547611097399503),(168,1085481323139809415),(169,65287861012938631364616327),(170,927828394320977935),(171,1089988771125084306),(178,355810211233259542),(185,1121523315976298665),(188,126456253759655),(191,9187564045975429071022),(197,136905573990569),(200,105563720712225),(201,11946385495),(206,842216563175317526),(207,8486466158038588162219),(210,508963385896067089),(213,1121528813870252205),(214,5111711971772808855189187672096916),(216,1080969473349263407),(220,576525631207882811),(223,1139544311153041589),(224,626471111014315102174688477372),(225,11879637135),(226,1035930172098207758),(231,7564079388915934544008),(232,616567893005278442977163165847),(240,65289410557456870878118033),(248,9298194954326090186870),(249,8855301948225745174700),(253,56220363828364071051460639),(255,12550840443),(270,9187573055923462791344),(271,121508719665298),(273,1040450824424702118),(275,35968458011859231269191711),(276,63225878478886),(284,1117005970171084857),(293,136352328261805),(294,136351858401432),(297,562982942729977882),(298,8855473078962055667743),(301,1139545409993547963),(302,1139544311555858619),(306,9335169527061702738093),(309,1135009371148263485),(322,8389574769),(334,8117513250619136376978),(335,69823804979456633365446790),(337,65289410570967669760229511),(348,75264635367604908268863694),(349,508942495779250208),(355,8523364152535823220878),(359,1085497266461343889),(360,8486475169637500305608),(370,1117010363922989166),(372,128102769434758),(379,72845344589573134576918664),(380,118208171532426),(385,111611974123661),(391,995414279334748358),(393,35969712453515984150724639),(395,1040455773166624934),(403,115462546604170),(404,114912522731674),(406,16644300919),(410,1121529913448865973),(412,9335174031208602861721),(413,131955422773392),(414,1040448076047851662),(415,124259243802738),(425,1116998273186873401),(433,75264524642103368145567896),(439,531473140380483606),(440,1139547611030061237),(444,972895731307823254),(449,136349643120727),(457,1035945575932190859),(458,136354006220952),(459,139102986313901),(460,9150553451042148909206),(463,995414829023428760),(476,9335174031207529119901),(477,66524816048160),(480,47830903545870),(491,130305752514731),(494,70376932425775),(499,1121528812326559913),(500,133605831139509),(506,69823436013043914066174088),(511,1139543211708489904),(512,1094498968694898834),(513,1139547611231650008),(518,16107151469),(523,1067469673812541582),(524,1139547611231781052),(526,10671579270),(532,15436726383),(535,113813010727054),(536,70376932360279),(538,68727060693040),(547,8523413693780991525032),(549,70377133752367),(553,869298644012302493),(560,133605428011155),(561,75264598429080764441837767),(563,8966158070098450612428),(564,31905204307911225325734336770589458568),(565,9187573042178493685946),(566,1067477914444742698),(573,8855301933378646753310),(578,7969961829221736317074),(579,1044962122311016622),(583,67078330392679),(584,544983388030124063),(586,70376462409775),(591,126458267328631),(592,9335174031209676570792),(596,70376932401262),(599,75264598429080214484648136),(601,563015381947269162),(602,563016481593065532),(604,963835194799079455),(606,113809789403275),(610,1302586),(613,1080899648455303200),(614,118210990121095),(619,1139547611231649965),(623,120959836332171),(626,16643973150),(627,132503232192657),(628,531460493513318425),(629,56826413324833400894414988),(630,118211594018951),(631,83567246041102),(632,563016478237351968),(633,864759851891548185),(634,549505682912428097),(636,15906513073),(637,8657428523),(638,65289410719586457463455889),(639,623997044324469258319556116687),(641,7969961830324536705174),(642,8855473078960982540406),(643,47830903545882),(644,562985691509030944),(645,8855148803289835233310),(646,106114953126033),(648,14832836817),(652,8855148803294063091727),(655,117658348617751),(656,64986551913254707258335368),(659,117657944973335),(665,113812876533899),(666,7084252354570109820987),(667,76473745663670222505738424),(669,1121523864255864985),(670,12952387614),(674,66498004470788910746787873),(678,1089973375009251358),(681,113813011112078),(683,131956831797359),(684,133049497886830),(685,1121528812863619241),(687,113262180917326),(689,113813212414094),(690,136351925067834),(691,16241868923),(693,1085495068377948360),(695,117660630048832),(698,1139543762806513837),(708,15436791927),(709,1139543210836074669),(710,16644751479),(711,1139543760994689229),(717,1080990361922691111),(718,139102651064474),(719,1117019159478525991),(722,138554572234864),(723,138555109105784),(724,133605160050886),(725,1121528812326477993),(726,1121529912307687559),(728,1982587),(729,119311441690777),(730,64987289796530653948436616),(731,1139547610560651485),(732,119311240405195),(733,1139531665762771132),(734,116562259992721),(735,139104530112690),(736,134156727894231),(737,105563720744993),(738,16108011631),(739,16644882551),(740,132505379938449),(741,7674777888649368551563),(742,56221470790647125033336846),(743,105563720646689),(744,1094477525801844870),(745,133605831188693),(746,1135043461982691513),(747,118211527385238),(748,9334998362782501650465),(749,8892366588004559020166),(751,102266997989522),(752,62265288029301453409869856),(753,9334921783996583198860),(754,1121523864993988761),(755,1139547611231568050),(756,76171514204273961841959112),(757,10537361542),(758,869298093518168209),(759,1139543211641364653),(760,116010960453811),(761,139102114128026),(763,7969808679346279465096),(764,136353267245134),(765,963857192078991494),(766,117658348347422),(767,16980353224),(768,1121530462063755417),(769,16644571193),(770,136350046019614),(771,139104395829436),(773,136352327721024),(774,2031735),(775,1139547611231699122),(776,1139547611231748312),(777,132504104632497),(778,16644964481),(779,1139543210634641553),(780,2064507),(781,1085494517078286505),(782,1139547611231699154),(783,120960373588107),(784,14765670539),(785,113260301770782),(786,1094498968695120058),(787,7563885732483294199948),(788,118211795427475),(789,133605092352135),(790,9150670557827942441133),(791,7859263322892843270280),(792,16107552879),(793,1425519),(794,131955691233424),(795,1135044011469701289),(796,562982392168685594),(797,63225945612314),(800,932325396946477190),(801,9335137995814782705837),(802,65289669010057027776749704),(805,1139544311152943261),(806,455612715245090992391564951686),(807,65288783476248604570755208),(808,139102785249468),(809,8486466158039661658246),(810,114363102060679),(812,119311374590104),(813,139104530301141),(814,531460492707962902),(815,98414209990678),(816,544992185599516697),(817,136352327991353),(819,1139547611231617193),(820,132505379938511),(821,133605160050823),(823,995413729243398294),(826,9335174031209408135340),(827,139102315430088),(828,106104952594447),(830,63225878478870),(831,1139547608681250930),(832,139104060407989),(833,139104597278893),(834,1103514963975757970),(835,1035941169227751463),(837,127006882013353),(839,70376932425838),(840,623997044324473749823011897524),(841,9298239979319126777888),(843,133605092835482),(844,1040449725315760270),(845,584359990856921381846378807328),(846,76171477315281166639186055),(847,68727597850737),(848,9187564043226314031272),(850,118211594494102),(851,9335133486168177008844),(852,968389382498336903),(853,1139547611231748280),(854,14094540954),(855,1035945570630320238),(856,517961789863297055),(857,9187573050425233563805),(859,58337054090517623562469515),(860,101710664450079),(863,133605160050838),(864,1135039612819472588),(865,133606300901530),(866,133605092892873),(867,127007620407462),(868,47832514215967),(870,544971293066723360),(873,1121528813870252208),(874,1040449725517127830),(877,1139544862251253964),(879,55616491349509745386070151),(881,118761685926023),(882,1085494517749383337),(883,355810761995796494),(884,74959230563730791508213790),(885,1139547611231625431),(887,1121530463808970968),(890,1139547611231781064),(892,62870046285209169762017416),(893,115462278439051),(895,1040450275608510671),(896,1121528814205984976),(897,132505043869835),(898,9187573055923462799573),(900,70376932450414),(901,1121530463808970936),(902,139102986346675),(904,136904835883177),(908,1139547611231649980),(911,9335174029560409325768),(913,85217989885983),(915,9335169527061367455956),(918,972895731106177177),(919,517946946456117277),(920,132506990485680),(922,1139544311555875029),(924,869298643475431581),(925,968389381894381703),(927,133605831155925),(930,127008761258150),(931,1139540462862295195),(934,1040450275608092807),(935,1089992070465749194),(937,14832697501),(940,76171514204273961841918163),(943,136903762043084),(944,1121523315976560841),(945,136903761952921),(946,1085494517279621265),(948,1121523865061171353),(949,1044962121035858055),(953,53199119357155448965939336),(954,98412129615903),(956,76473745663681218024734920),(957,9335174031211086110920),(958,711652314142883979),(959,1044962122311327951),(962,1139547611365736648),(963,111064097464474),(964,95668787273871),(966,64383048328715367900954771),(967,1121529913046376658),(968,1135039612819472587),(969,9187564043225576104141),(970,1121528813870096557),(973,1040449725382910157),(974,103916332540050),(980,12685041819),(986,1139544312226742453),(988,83021047201842),(991,7121271971551621914777),(992,116009685147786),(993,968387729405624455),(995,932356186829086859),(996,1085484072322023622),(998,1121529913046163637),(999,13825335343),(1000,544755278406032920444406988938),(1002,9335092949373081411738),(1003,78620920119327),(1004,136903762042904),(1005,126457662529583),(1006,1581102),(1007,16913399937),(1008,968388282986668167),(1009,139102315413658),(1010,9187577548526832779416),(1012,131955220668463),(1014,391845605321990173),(1017,76472675437228434505547921),(1020,7859033637662647066764),(1021,1121529912375025817),(1023,1121530463137374361),(1024,1135039612819316912),(1026,98967926169768),(1028,138553901154415),(1029,869296444989079705),(1030,106115288629401),(1031,102265185591326),(1032,16912957563),(1033,138549069307934),(1034,126456320352314),(1035,869295894763380881),(1036,626472924476808980763803721880),(1037,106115557032093),(1038,7121285486749087408273),(1039,1040450275608486038),(1041,133605428486346),(1042,1523835),(1046,1139544310817661106),(1047,139102315061402),(1048,62871558931738411075223692),(1049,126456723005504),(1050,36557907971070132391120708948521549968),(1053,76473561092630749182853276),(1054,76473745650158873398018202),(1055,968384983914987671),(1057,65289853522512868277403784),(1060,9298280541963484414126),(1062,118761685377159),(1063,9187573055923462799541),(1064,1884279),(1066,1687663),(1068,136348032778350),(1069,534846318626551399663375892616),(1070,16913399917),(1071,1044962120432033961),(1072,85214298890254),(1073,355810211233259545),(1077,1302574),(1078,66496823744058005491163275),(1079,1531950),(1081,85214298890262),(1085,576527830432489519),(1086,576527830432210991),(1087,4482848325663525781442146834940040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284307846d0831 0x15c27d84dd09b2 0x183c23880868143 0x13ec26c85610126) (w 0x9f4140826300ae 0x185402e80a104de 0x15e02f87df00be 0x1f7202fc5e70b29)) (q (w 0xb9402bc05d00ae 0x21e02b868e80bb 0x17442d840938b8e 0x28600380050252) (w 0x2e60d5884f02d9 0x14c2066c05710f9 0x12dc2c2410b896e 0x5762d58554828f))) (q (q (w 0x10c20afc0570d5d 0x107c21b417780ae 0xc24019417b80ae 0x68e10d82190246) (w 0x6e20ddc0570951 0x10d428d41b980ae 0x77602b87088397 0x1652100c34d0b29)) (q (w 0x11e42ca420b88ea 0x86e22d8594842f 0x120a128c45f0b29 0x112424442578892) (w 0xaa62e8859484df 0x1652156c4490795 0x11642ca42b788aa 0xa9602b82a485ab)))) (q (q (q (w 0x1652104c4490411 0x11dc2ca42db88e2 0xbb602b84a285cb 0x165217dc3450b29) (w 0x11241aa43318692 0xd161a88594866f 0x10ca1a4c4570b29 0x15c261434d80ae)) (q (w 0x836224820c86a3 0x1652103c449040d 0x80c2ca435588e6 0xa8602b82a08407) (w 0x1a121abc6970b29 0x1124393436b8892 0xefe3828594875f 0x16521e1c7350b29))) (q (q (w 0x196c2ca43c78ba6 0xf362d485948797 0x1d3a1e7c6eb0b29 0x1dec2ca43d18892) (w 0xf7e39f859487a7 0x165212ec25d0b29 0x10042ca440588c2 0xfa61f485948803)) (q (w 0x1652203c7cd0b29 0x183c2ca40ad815a 0x102e33585948813 0x992209c5c10b29) (w 0x10642ca42658892 0x10c631285948833 0x1652219c6ab0b29 0x1b0c2ca44378dea))))) (q (q (q (q (w 0x10ee36285948873 0x1652060c0c10b29 0xee42ca443d8e32 0x113602b84948773) (w 0x15d2227c0570dd1 0x20642ca44518892 0x115e224856688ab 0x153222cc82d0b29)) (q (w 0x27c2ca445b8892 0x11764118594813f 0x1d6222fc4670b29 0x18742ca44618892) (w 0x11b6308859488cf 0x502237c7790b29 0xce42ca414180ae 0xcd619a85948673))) (q (q (w 0x112a009c0130b29 0x11242c7444b80ae 0x11ce22485b088e3 0x7c223ac5ad0b29) (w 0x16fc2ca41f180ae 0x118e231859488ef 0x55a23cc78f0b29 0x135c2ca41578892)) (q (w 0x120633a859488ff 0x16520dfc1bf0b29 0x12842ca44838c96 0xf7602b83dc8913) (w 0x165224ac05710b1 0x7042ca449d8cce 0x128629b85948383 0x21ea251c4490bd1)))) (q (q (q (w 0x15c28244a780ae 0x12be25785948953 0x16520e8c1d10b29 0x11ac2ca44038806) (w 0x130e35f859488d7 0x1652263c0570d35 0x1a742ca421d843a 0x134631585948993)) (q (w 0x15e22480570ab1 0x1652224c6b30b29 0x2e42ca44d78f6a 0x13663fd85948173) (w 0x21a26dc6930ae1 0x11cc04344dd8852 0x126624c808689c7 0x5b2193c201064d))) (q (q (w 0x21a0eac1db03aa 0x171404341db8202 0x13ee318808689ef 0xf461d1835907a1) (w 0x3ae159836901d5 0x7ca280c03d0751 0x7ce04180850b92 0x812145c1a70515)) (q (w 0x141638684d304b2 0xffa287c1010ac9 0xffe23f8419034e 0x10ec32144198822) (w 0x171c28785ef0bfe 0x125c24d85870832 0x15c430184c68833 0x79440281a90296)))))) (q (q (q (q (q (w 0x10440b3816b03ce 0x17fc2088731076e 0x79e20c80868353 0x162c334882510aa) (w 0xf2c0d484d50bde 0x6a620883ff0822 0x79e0d4847303cd 0x2d21e5c825010d)) (q (w 0x75c2888555085a 0xfdc0f38731087e 0x2d20ebc4110bfe 0x10a42208311094a) (w 0xfde078863a83cf 0x69c41281e7010d 0x13542f786830f2a 0x75e20c841103ae))) (q (q (w 0x1f8a0f3c2990b85 0x1a0c1d7835d07ee 0x104439882630bfe 0x6a40eb8265034e) (w 0x18cc0f386cc875f 0x15a42ae8353010e 0x114420c8473075e 0x994143827704c6)) (q (w 0xbb20ebc1a903ae 0x18cc04341e787c6 0xa1e0e482a484cb 0x5bc0b887450a91) (w 0xa7e001829e85db 0x14b2111c2d90445 0x5242b842d9894e 0x11cc0dd41498a52)))) (q (q (q (w 0xa44253855486a7 0xa3c24b859308ae 0x71c1eb8322875f 0x264060407980f2) (w 0x100404cc33f013e 0x8601080e6813f 0x15e21ebc41b010d 0x21a1fbc26b0a6a)) (q (w 0x12dc04343ff8846 0x106622685548823 0x173a21fc48d010d 0x16f418e444d8c82) (w 0x108c2c8445180ce 0x1b1c19882b48847 0xf8432a8563055a 0xfc08d43e18022))) (q (q (w 0x564436447f806e 0x1296271833082b3 0x19f2263c47302bd 0xa5425688150462) (w 0x2c426384270aaa 0x442b180810ec6 0x26c1b580d30032 0x143e4088086898f)) (q (w 0x4ac02d81cb0a31 0x16c409808680b7 0x173c2e285550362 0x21c14a881080b7) (w 0xb842e2853b00b6 0x100c15a85bd0cd2 0x2c43b184c70662 0x195419285630102))))) (q (q (q (q (w 0x4400c83230736 0x6c62c4809b01a6 0xa542e285890a1d 0x16e2c480b100b6) (w 0x21c09483490db5 0xcc433485c500b6 0xe6c32a83250ac6 0x34c00880190646)) (q (w 0x1e202dc5890136 0x133c27c8419052a 0x20cc28488148397 0x71c0e480871012) (w 0x1e20cfc62d033e 0x9ac2ae407989f2 0x1e40cf41c787ee 0x4400c8017052a))) (q (q (w 0x18d40e584190caa 0x16c19b836b08e6 0xe6c32a80170b0e 0x34c00880190646) (w 0x173c0d885890136 0x2c433c812a80b7 0x1e602d85470a2e 0xa0c02a83970555)) (q (w 0xa3c28740558bc6 0x36433485c500aa 0x4ec09f87d10156 0xc040805b00f2) (w 0xe6c1d086550ac6 0x34c00880190646 0x1292008c5890136 0x4419985bd0b8a)))) (q (q (q (w 0x26c06986550b12 0x34c00c801707c2 0x56c08d40118136 0xc5c24b84f6802f) (w 0xab400cc4730f82 0xdd41a187c90402 0x18c40dd40558022 0xdd43e480550f8e)) (q (w 0x4410084730686 0x15417a801880ab 0x660088201055a 0x6433486550011) (w 0x15417a83430136 0x11fc2e140118022 0x20c415a40198276 0x19c22882f1006e))) (q (q (w 0x19a432a40558b7a 0x2c41c1836e80b7 0x1b6a03cc49b0682 0x11c41cd8359016a) (w 0x2d20cfc311066e 0x2d6188805b06b2 0x1b6a0cfc36b033d 0x67c16d84cf0602)) (q (w 0x26c1cd8599016a 0xcc433e84c4816b 0x18641eb859300b6 0x2d426080110162) (w 0xdb424d80cf00f2 0x14a42b882330136 0x1e61ff859080b7 0x16c2c382f505f1))))))) (q (q (q (q (q (q (w 0x197c094405b8022 0x44149805a8137 0x2d6094826480b7 0x16e00880bd00b5) (w 0x440998137085d 0x2f624f85888023 0x812008c05b0021 0x16e09488110e1a)) (q (w 0xeaa067c44f0a81 0xdda099c2f501fa 0x216c12841378022 0xda406b80a90916) (w 0x4ca0cfc11f0232 0x56c31341338022 0x3f42d981b18096 0xc06580d301b6))) (q (q (w 0xd0c3a9861e81b7 0x34c0d88029056a 0x8920d8c0030196 0xf3410683b704ae) (w 0x11414881f48397 0x1efc40d81190092 0x32c0ad80dd0362 0x1adc40641b18006)) (q (w 0x32c0ad81b101de 0x7120d8c0db0006 0x7162aa82ad053e 0x714200845f0791) (w 0x55402182ff051e 0x205c2aa807f023e 0x7240e980490342 0x67a0d0c15b0556)))) (q (q (q (w 0xa3c41780370ed2 0xde0ad820106ae 0xea20cfc2f30389 0x20fc1754115822a) (w 0x45408f87530676 0x35c01b828f033e 0x61c2f681c90156 0xaac054816d03b2)) (q (w 0x15540aa815b01b2 0x6840b685ed03b2 0x4cc0ad80d30556 0x2ac05480d901b6) (w 0xde00180cb0362 0x61c1758375074d 0x63c1fe8092822b 0x206c001817d022a))) (q (q (w 0x45619d85550fd2 0x206c08a82c307e9 0x66c02141158676 0x2144043404385e6) (w 0x45402182b482ab 0x9b413f807f0252 0x35c05581130522 0x364069813301b6)) (q (w 0x6c408b80030196 0x36e01b826d0f3a 0x36c0f485010105 0xdc40d81170226) (w 0x32c0ad81b101ae 0x142c2e640378006 0xde07e803681af 0x200206dc3f90bc9))))) (q (q (q (q (w 0x9040f582ab0506 0xd7c077411582b6 0x45e2d982b505a2 0xbdc03f80fd0085) (w 0xfec0c681170096 0x7ac147811507de 0xa440ad81670482 0x1fe07e81188087)) (q (w 0xba432785b30096 0x48a08ac0a90006 0x193c2d9856b0096 0x12e05480030056) (w 0xcc07782dd0395 0x12c15782b10716 0x5b405481150bca 0x1efc14781ef03ca))) (q (q (w 0x1fa019c81b02b6 0xcc06c880d0092 0x4cc01b80431036 0xc06980cb02b6) (w 0xcc06280088067 0x10e23983dc806f 0x164c024c41b0795 0x36639785608097)) (q (w 0x4637f8011103d 0x45e3c981158ebe 0x472099c1b70549 0x10ca0adc75301f2) (w 0x17c1f9837310be 0x9cc12c816d0902 0x25c356417d84ee 0x61e1a3878c812f)))) (q (q (q (w 0xe620c6c3330fc1 0x10ca0c7c37b06c2 0x20420cdc4550e22 0x24084803f0cee) (w 0x1a941bf809d059a 0xfe09482010182 0x13ea04ec1b50951 0xe040f3419f836a)) (q (w 0x6c61c684c28343 0x19ba0dbc42d10dd 0x2fc1bd41c5817e 0x6e14a801a8397) (w 0x151a019c0070065 0x5ac0d1413d827a 0x74e24b83dc8347 0x1e20ecc60508f5))) (q (q (w 0xbd434c84970976 0xf2404f407980ea 0xbd434c829500f2 0x149c093407980ea) (w 0x144423141e788d2 0x11ea0f5c3310c42 0x1e42c385070bfa 0x209408185c301e2)) (q (w 0x816148810901fa 0x128c1d183d108c1 0x1f1c102866903d6 0x1e4329831f0aa6) (w 0x7ae17a800300ea 0x8161e983d1029d 0x1c7c1838471086d 0x7ac33b85ff040a)))))) (q (q (q (q (q (w 0xbd403a831f0aa6 0xac0f341eb80f2 0x76414481670496 0x105c2de868109aa) (w 0x16c069831f0aa6 0xac15986a68057 0x147c09385468057 0x20ec10c81690c9a)) (q (w 0x5841ae835f09a6 0x17fc01587030cd2 0x1d418f85530cee 0x34c08480f105ea) (w 0xa442e18003000e 0x1e40f580fd0206 0x161c28380ce8057 0x1e40f5802b038e))) (q (q (w 0xa442e1810901e2 0x1d421780fd0206 0x9542a3402b85ea 0x6942c840758aaa) (w 0x33e1db813e80f3 0x164c28b80790a8d 0x1d40f2844480f3 0x11340a180ed101a)) (q (w 0x4bc069813b0056 0x1c16e83190262 0x19c039800305a6 0x2044254412f897a) (w 0x178c2c3849b051e 0x1f240038003089a 0x19c0a1813f0ff2 0x4ec25e803100e6)))) (q (q (q (w 0xc6015812f05ea 0x1b1a097c2e30b95 0xb7c07682410f12 0x14cc15f831b025e) (w 0xc42268143027e 0xbd4003800301a6 0x12f403980670056 0x10c2aa40318276)) (q (w 0xc41ab84970056 0x125c021403185ea 0xac2aa82f506ae 0x1c041e080d68087) (w 0xad4185863300ba 0x15540098319057e 0x1cc03380590056 0x55c2c38031097a))) (q (q (w 0xea41ad8043000e 0xf7202ec2f50756 0xeac0158555017a 0x203a02ec05d05ea) (w 0xac2aa805d03f6 0xc425e807300ce 0x151a02ec0430b0e 0xb74057851f0256)) (q (w 0xc402c87d50262 0x12f4039800301a6 0xeac1ad8043000e 0xbd41d483b70bfe) (w 0x1f240098074817b 0xedc1478161017a 0x12f403980670056 0xd6c021800702ae))))) (q (q (q (q (w 0x17417a83ab0752 0xc43eb84bc8027 0x112a018c0430b0e 0x4c01885510bfa) (w 0x12f4039802b0aaa 0x27c1c940138086 0xf24009810909c6 0xc60158555084e)) (q (w 0x10e24b809f0b11 0x4c08483c90062 0x17640780868063 0x40c07e8703027d) (w 0x115c0dd40678026 0x19c2c984210212 0x19e009802b0aaa 0xd9c07585df04a1))) (q (q (w 0x4f419e83310c42 0x42407e8007027e 0x40c01c86990bf6 0x4c17a813b0006) (w 0x172001c0670062 0x42401585fd0c66 0xe401886990206 0x161a015c2f50026)) (q (w 0x1c8c2c340678936 0xe417a80310d32 0xe01580030026 0x73a009c201074d) (w 0x1d8c077402b803e 0x17e40434031848e 0x31400f85f68073 0x1d625a859680e7)))) (q (q (q (w 0xd4205ec38508d5 0xfcc25580d388ca 0x27c22483c881af 0x6e2048c0bd0122) (w 0x93440b40bd892e 0x40e272808681d7 0x2d2097c3e502f5 0x5b413d82ab0422)) (q (w 0x1ce205ac60d01d6 0x242075c2ab102e 0x5b4319804d06a6 0x2d4075823d054e) (w 0x246148813b051e 0xa3c05ac8250929 0x2142075c2430c66 0x18dc42e83dd01ae))) (q (q (w 0x166409d82ab04c6 0xaac4128283092a 0x4ec31980eb103a 0x24604882910aaa) (w 0x35e306882507b9 0xf8c2cc840d0699 0x108411e83350772 0x35c13d85550b26)) (q (w 0x5b4210828f06a6 0x7bc0f481e30b26 0xa442aa80910392 0xa4c0a18293027a) (w 0x3ae01980088123 0xe2c2d982fd0651 0x3b410f811301c2 0x148401b80e7021e)))))))) (q (q (q (q (q (q (q (w 0x7a42f680250482 0x2132070c13b0122 0x134004812301c6 0x43e070881a81c7) (w 0xaac11d80e102d9 0x386048813b021e 0x13343b9875301c5 0x22a071c009003e)) (q (w 0x4643a980df0bae 0x38c01980fd023e 0xaac04880e1009a 0x13f2019c13b021e) (w 0x2fc052815b0716 0x4ec048810f0066 0x37e06286de8067 0x2a4290802702b5))) (q (q (w 0x24022807e81c3 0x8ec05480df01c2 0xcc09d80910a1a 0x1fc13d850c80ff) (w 0x210c1bd40338066 0xd14128407f815e 0x122c12981f703f2 0x2be07984c104d2)) (q (w 0x16cc072865100a1 0xebc1a2837b00a3 0x2fc057859903ae 0x78c15582450c52) (w 0xa3c2b080910276 0xb5c20a82b4815f 0x11c01a808b0366 0xdec1bb800901ba)))) (q (q (q (w 0x116402882010dc6 0x177c04881d7075e 0x4ec0f182ab051e 0xa742ea8250806b) (w 0x9a412981f90402 0x2bc2ef80350b32 0x914147856101e6 0x17b40b681e30556)) (q (w 0x14e4048813b0066 0xa4431940358066 0xd601a8546808f 0x1e72028c38d0939) (w 0x23c0778459014e 0x176272805c8117 0x1554103812903a5 0x14e2047c291051e))) (q (q (w 0x14405a40a781b2 0x1554210816d051a 0x244019808f0522 0x14e2028c0350b26) (w 0xa04057c5990c72 0x3cc148855500a2 0xd401985390ac2 0xb42028c28f0a8e)) (q (w 0xbec218837707aa 0x1cc422185c9070e 0xd40d782cf0882 0x14414781ef011e) (w 0x16cc04540d98122 0xa3401282410c2e 0x7bc14780d902da 0x4ec01a808f00a2))))) (q (q (q (q (w 0x94201ac0330122 0x29c2a340518402 0x98c110821300a2 0x8ec0f782ab0066) (w 0x22e01a813b0122 0x1584079863b00a1 0x18cc13181030a72 0x88410982910c02)) (q (w 0x8ec019813b0556 0x1252028c091006a 0x8ec1d782170c02 0x2bc2aa84210122) (w 0xd429c856101e6 0x1554019808b0b26 0x40a019c05103be 0x2f426c408f8842))) (q (q (w 0x1084048808f071a 0x77c2aa80330a7e 0x22c2c9803500a2 0x94410a80ee8067) (w 0x85c2ff8201004e 0x6fc26b830b0b66 0x8ec13e808b075e 0xcc4088091006a)) (q (w 0x6fa019c28f0276 0x9942398811019e 0x7d414785610202 0x9ec155816b02d2) (w 0xcc09f813b0476 0x5b201ac2910122 0x86062880d0042 0x4fc04880bf01d5)))) (q (q (q (w 0x17ac09f40518066 0x5c18187868117 0x193407380290116 0x9fc0108051054e) (w 0xcc09f80910276 0xde415a4017806a 0x16cc0748023001e 0x22c062802100a6)) (q (w 0x4ec00b811d0246 0xd4019813f0122 0xe2c06282a2802f 0x3a416e837c8043) (w 0x1d4c1c5802100a2 0xcc09f80910276 0x18cc0ee4017802e 0xa3c26088110522))) (q (q (w 0x75c40582aa8043 0x184c09f813b0506 0x36c22982aa8047 0x16640108597048a) (w 0xd409d86130046 0x86019813f0122 0x3b41be800f05d1 0xe341228769006e)) (q (w 0x24400b80a50276 0x1f72007c033027e 0x124c14783cb0842 0x3c01085930b2e) (w 0xe34426400f8526 0x3042398104802f 0x4d42bd84e5085a 0x4940078077002e)))))) (q (q (q (q (q (w 0x5e14c85550192 0x4e400780f50295 0x8609d80c9002e 0x7cc041839703e1) (w 0x1fc3178111021a 0x1cb4039815301da 0x7c09c8005001e 0x21443e182990042)) (q (w 0x4ec0648017052e 0x15543ed81548047 0x22418480828053 0x14182805a8067) (w 0x214186845c800b 0x73c0148473000a 0xa5c14c80230b66 0x5c3e18021003e))) (q (q (w 0xfa002c13b0192 0x3c01d401788e6 0xe3419682990aaa 0x324002874d002e) (w 0x4e407a8148800b 0x532010c00f0276 0x14007802100d2 0xac2d940058192)) (q (w 0x4ec22e81910b9e 0x13442058005001e 0x1d4c1c581908043 0x3c2e1840b0042) (w 0x15c2cb4021800a 0x10b4010838d0047 0x1b42bd806b0aaa 0x170c2d9804f010a)))) (q (q (q (w 0x173c0c8801f0276 0x1912010c005001e 0x13415a816d058a 0x21340424029809e) (w 0x3a407680ab0052 0x31400f802100e6 0x4ec0c885c30b9e 0x173a010c005001e)) (q (w 0x642014c005001e 0x140078029003e 0x135421a8598803f 0x69c0e48307064a) (w 0x1cc076818502da 0x213426682b50066 0x3a405585c90b26 0x170c0c8801f018a))) (q (q (w 0x4ec00785cf0042 0x133415a83b5000a 0x4ec06280e90156 0x142e18191003e) (w 0x7240974029801e 0x5416680330b22 0x165c00f83250276 0x16f42bd85b3071a)) (q (w 0xa41c385c90b26 0x1401085cf0322 0x1cec0c84015801e 0x80200fc00f000a) (w 0xe342cb848f08e6 0xa41c385c90b26 0x1401085cf0322 0x10fc22e402b801e))))) (q (q (q (q (w 0x7c0158591002e 0x165c28880c5002a 0x164c20f85b9071a 0xe1c2de857b0b92) (w 0x842e781910052 0xe92002c005001e 0x2200ac34f01f2 0x170c002801509be)) (q (w 0x17241754015801e 0x10a42c983ed0586 0x9c2b081b9083e 0x3c2bd85cf0322) (w 0x1d4c1da85b30762 0x5400183570322 0x170c002800901fa 0x3f41ab8497001e))) (q (q (w 0x3c2e180050012 0x1d4c2d981e0802f 0xed400b80bf014a 0x173c2e18191002a) (w 0x17642cc4015801e 0x3c2e1834f01f2 0x7e4176822e802f 0x2c43738063092e)) (q (w 0x6142aa80ed032a 0x9c04181c903aa 0xab42d982b502da 0x2a4055857b0fe6) (w 0x3f401e82f30026 0xedc02280190006 0x4ec00b85990012 0x173c2e18191000a)))) (q (q (q (w 0x5e00a800f0ac2 0x56408f80a90515 0x20c16b830f008a 0x16cc15a8027010a) (w 0x11401e82f30ff2 0x173c2e181910276 0x16d200cc4c1001e 0x7e1da8753004e)) (q (w 0x7c08e82130359 0x24052834f0146 0x644002813b0032 0x130400785cf0b86) (w 0x170c00a80170bd6 0x35200ac005001e 0x140044017818e 0x33200cc015002e))) (q (q (w 0x30c060857b092e 0x7e14c85550006 0xa642aa87cf06a5 0xb9c04240218006) (w 0x1d4c1e4843b08be 0x4c04f83b1076a 0x53403280450042 0x4ec0078019003e)) (q (w 0x1940044019802a 0x5240a580c30272 0x5c002800f0032 0x5420e80150276) (w 0x1a9415a4015800a 0x6600d8554802f 0x1be200ac8250029 0x24013843b007a))))))) (q (q (q (q (q (q (w 0xd5c35681c50ea6 0x4ec07f82010026 0x173c2e18191000a 0x462009c015001e) (w 0x98200fc0a904e2 0x3ec0cb80218412 0x13413a84eb0012 0x54002813b02d6)) (q (w 0x3c2e785c30322 0x7c01040278026 0xbda010c13b002a 0x1a7c2c9402983da) (w 0xe342d985970052 0x5b401280130276 0x16642e78191004e 0x3c2e1801504f2))) (q (q (w 0x1a7c0c585968057 0x9401485930026 0x173c013816d0322 0x9bc007813b0b86) (w 0xa600985990566 0x151401883ad00e9 0x173c0c880250276 0xce15e80548063)) (q (w 0xcc2bd81b7010d 0xa401880ab056a 0x1664239802b092e 0x173c010826304f2) (w 0x7c0b680070026 0x3c0c885c301f6 0x1e013813b002a 0x11cc21381bb0025)))) (q (q (q (w 0x5400381990aaa 0x61443f40078026 0x46c0b680250a42 0x3dc05f80a5003e) (w 0x1409d80070012 0x173c2e18191002a 0x61a003c027001e 0x9415a816d03fa)) (q (w 0x3dc05f80a503c2 0x13c00485b30b6a 0x173c0138007008a 0x3c09d81910b86) (w 0x5414b8015000a 0x1e06286a8800b 0x11b2007c2370135 0x4a2009c4030b6e))) (q (q (w 0xcc423c40158eea 0x8cc099812a803f 0x166424d82848043 0x5dc2c340258b26) (w 0xa60e382a0804f 0xae00881a10efd 0xaa011c8550045 0x161a015c48d046a)) (q (w 0x180c156802b0d62 0x8e01185970ac2 0x15c2015c41b0b25 0xb2c30d40238046) (w 0x10ec0e0800c8063 0x183403d40338586 0x164a01ac82510aa 0xcbc006403787ae))))) (q (q (q (q (w 0xc40b6400d857e 0xedc20284830012 0x6a414d81410a72 0xd40018023024a) (w 0x1662011c6030ac2 0x165c2b0802309e2 0x8e2cb84930096 0x173c00d86330795)) (q (w 0x158425f8037024a 0x165c01a84930046 0x19a4190401b8ae2 0xc600d80928047) (w 0x2417281510081 0x188400440358436 0xf62d98502806f 0x6c21188250061))) (q (q (w 0xc62ad80b88037 0x116105823f0955 0x4a025c2870439 0xe2422f404d879e) (w 0xae2027c2af0562 0x14610082db079e 0x742021c043010d 0x130c1e683d501a6)) (q (w 0x14e1338201104a 0x33202ac1650fb9 0xfc14885550c1a 0x2c405d858706a6) (w 0x2ec2c3803f0072 0xe602a83530162 0xe42fc855f010d 0x161c3ec84c28073)))) (q (q (q (w 0xe405880bb0166 0x1554031812b06a6 0x6c429240558522 0x2c405d80b30b0e) (w 0x12bc43986ac80af 0x15c0138201009e 0xe4412835300aa 0x441c282c68073)) (q (w 0x15e412817680ab 0x15436a84ed012d 0x13c08a8201071a 0x49402b85870022) (w 0x11c05a83530072 0x9e00280268073 0xa4431984bf0072 0x18cc02140398ac2))) (q (q (w 0x12fc01c83c90522 0x8b410780008073 0xbc0b88061045e 0x16cc09b803c8003) (w 0x1582017c2b5057a 0xa4c40780398072 0xbbc182845c807b 0x15608a80438f36)) (q (w 0x139424d84970b0e 0x21a02bc03910a2 0xf601e8057008e 0x14f2023c34f0395) (w 0x125c01e8543019a 0x15e01c829308b6 0x21c428804d0bf9 0x16e01c880f00ba)))))) (q (q (q (q (q (w 0x17f404f83c50965 0x203c02d8551010e 0xe42a5853f032a 0x203c0ed80390c46) (w 0xa4c29e86230a7e 0xe601e803900ae 0xf620485f108cd 0x155a02bc1750aa9)) (q (w 0x6d4318405b836a 0x1860da817880bb 0x2122032c1b50d41 0x5cc2aa4069836a) (w 0x1ce0da817e80d7 0x121a03ac1b5088d 0x6d43194077836a 0x16002858680ff))) (q (q (w 0x20e1f887850959 0x173a042c233016d 0x12c2044c01910d6 0x11a041c7630106) (w 0x106c1a94047871a 0x17fc41e408b8b26 0xf41098370811f 0xf5a01ec08b0812)) (q (w 0x24601c801b09ca 0xe400d886b0a95 0x6c2728091033e 0x2462b084bf0072) (w 0x161a049c38d0021 0x22c024849b009a 0x164c048803d0792 0x9e0158026807b)))) (q (q (q (w 0x14a2015c0390ae1 0x27c029838d09e6 0x161c43588510a8e 0x21742cc8025050a) (w 0x158404580390b26 0x136c0158091007a 0x9a012c03d0072 0x96012803d1022)) (q (w 0x21ac01c801b0a8d 0x1d7c1b1401b81ae 0x103c03781810106 0xf6c039806500ee) (w 0x45c028402787d6 0x8a4118870a807b 0xf6c0b6816f08fa 0xfac0eb82ad00d6))) (q (q (w 0x940ed85608093 0x14e211804d904a 0xab401380490ac1 0x11ba024c0250036) (w 0x17c11183590ad6 0x23436481f702de 0xfac219823108da 0x151c01ec03d0b0e)) (q (w 0x94029804910d6 0x12602684270036 0xe9202fc66909fd 0x15c3b54065862a) (w 0x19a41a5806480af 0x1e440e1831e80cb 0x192035c3eb0da6 0x15c001800901f2))))) (q (q (q (q (w 0x1d8425183eb07b2 0x6c156807d00d6 0x15e012804900a6 0xa8428e823100e1) (w 0x158404285470fda 0x1ac1958057038e 0x12401c82ad00fa 0x9400d81170b0e)) (q (w 0x196202bc02b00a6 0x574360816d008a 0xc61f581ab0062 0x1a4412481671069) (w 0x14c02480250346 0xa401c81630036 0xe3c1b2870b0462 0x19a41df835506c2))) (q (q (w 0xac02b80310656 0x12401c81170032 0x215402980250036 0x22200cc86b009a) (w 0x15ec00c80250072 0x134213804d084a 0x6200dc24f0033 0x9cc00c4025851e)) (q (w 0xae15480188053 0x62018c1090031 0x21bc00c403981fe 0x12614b8018808b) (w 0x62026c25f0031 0x80c00c405384b2 0x1963a3801880af 0x62035c25d0031)))) (q (q (q (w 0x101c00c406f8df6 0x1ce083801880e3 0x6203bc25b0031 0x28400c407d83fe) (w 0x2160be80188107 0x200cc19d0031 0x8d42bc40018036 0x1324004401b896e)) (q (w 0x19da044c2010132 0x1a9400b85ff0b76 0x1ea41ce843c802f 0x122c1e386208117) (w 0xfa420982010112 0x160c27a856c8113 0x25e25b85788123 0x22e204808b08cd))) (q (q (w 0x125c04dc3dd0089 0x60c03a409f88e6 0x154203ac3170efe 0xa41b840a18896) (w 0x11401380688053 0x1a1c32e8524804f 0x1504431856c80d3 0x8cc29240a38a46)) (q (w 0x6440518044814b 0x11403184ee8147 0xfc0fb87b8814f 0x3c27a403f8252) (w 0x3442bf80510b06 0x27c05385250166 0x1222007c045084e 0x2a616d819b0fca))))))))) (q (q (q (q (q (q (w 0x185c3b2804d0159 0x1f4289857f09ce 0x1ec01680d10326 0x161c28f80190a4a) (w 0x114213809f001e 0x112007c0a30322 0x1784055c5930626 0x14ba057c0450b26)) (q (w 0x17e40318493028a 0x2bc022809f00a2 0x28c0c8800f00ce 0x42c119803e801f) (w 0x114213809f010e 0x8740e48226807f 0x2ac3068045013e 0x1cc3be4051807e))) (q (q (w 0x164a039c0c1064e 0x28c0c8804501a2 0x17e4052804b0a4a 0x28c0c8803f00a2) (w 0x13a201fc00f013e 0x12e0c9810b03ee 0x109c0b2814700f5 0x161c28f849b008a)) (q (w 0x28c0c8800f007e 0xfe05380a2801f 0x2cc09380f100e5 0x64404f803f0a4a) (w 0x1460858086807f 0x1624034851f0031 0x114007803f0a3e 0x3e2a380a30322)))) (q (q (q (w 0x3a01fc4110af1 0x18640bb400f8092 0x32c288865480d3 0xb54269818f090a) (w 0x15e04f8057056e 0x14b42d1859b0129 0x15cc330857680e7 0x161c33182bb0a46)) (q (w 0x454042867e812b 0xaec2b84085813e 0x198c02285930147 0x2160078085014b) (w 0x19fa053c4990ae5 0xb6c20940ab80a6 0x21604f80850792 0x21433180a30089))) (q (q (w 0xac09440858b26 0xb428b818d010e 0x1b540588003008a 0x4a2016c09f0402) (w 0xeec27a826300ae 0x11403a802d0a9e 0x1834022807f022e 0x3c04281170ae2)) (q (w 0x27c1e7814e80af 0xd4276802a80eb 0x1d40018201067e 0xf241e180990cd2) (w 0x3c04f808500ae 0x19641cf871e806b 0x9240c0849d0242 0x27c014800f0152))))) (q (q (q (q (w 0x197c0c94057806a 0x15c4022805d00f6 0x1634331851f0b0e 0x1e202bc03500ae) (w 0x9240c4801d00da 0xb0436d84a100c2 0x22c01585f3011e 0xa416d84090006)) (q (w 0x15c1e48081008a 0x7601a809f001e 0x15c00e809500e5 0x7601a8587008a) (w 0x742a3809f0079 0x2b40268476807b 0x17ca02bc09f056a 0x17fc02b840f00ca))) (q (q (w 0x741ca800d00af 0x360078035007a 0x2a4124866907cd 0x3c0a7807107be) (w 0xf2400e8035013e 0xfec005403d801a 0x64c03e816d0056 0xc04f81d700f6)) (q (w 0x1ac33480410ae2 0x114213801d0b0e 0x3c00685890792 0xf401a8395013e) (w 0x27c02a400b8322 0x15bc01f400d801e 0x3442d2807a803b 0xd624d804500ba)))) (q (q (q (w 0x1742c3849b00a2 0x174006801d008a 0xb62006c0450016 0x11424d80350216) (w 0x114213801c806b 0x186403d401d8016 0x11408b8067084e 0x340058117003a)) (q (w 0x144422e400d801e 0xb2426882ef063a 0xcfc242802b0ebe 0xc04f82010132) (w 0x2c04b80a6803b 0xf2400e8587006a 0x2c007804500b6 0x7402f4035801a))) (q (q (w 0x27c01a83c9003e 0x36006800b001e 0x182c00ec44b0089 0xd60058579001a) (w 0x3c006802d0149 0x12c03d400f806a 0xd4005800f0b0e 0xb6006860c801f)) (q (w 0x1140168427001d 0x3c30280a0801f 0x3e006800b008a 0x3c00583c90111) (w 0x1ea016c09f001a 0xb42c385c7002a 0x3400780350cc6 0x14ac0598020802b)))))) (q (q (q (q (q (w 0xd402280150856 0x204c04d4015801e 0x3400785c7002a 0x2e02481910016) (w 0x2a006c01d0af1 0x12dc2d0400b804a 0x1142cf822e801f 0x1ab425740158b8e)) (q (w 0x7604f804f0402 0x62010c1f7045d 0x180c26540198176 0x1140008506805b) (w 0x7340de80bb013e 0x1ffc1d984888003 0xa400982db0ec6 0x22009c00b013e))) (q (q (w 0x11d4023801d0062 0xf4a00ec09f0016 0x75c23384810722 0xa604f80710016) (w 0x2c405d80c10b0d 0x161c049857a8063 0x129c0e68069044e 0x17400986190b26)) (q (w 0x1d8a009c00b008a 0xb5402686ef0d5a 0xd604f800b056e 0x126c01a812907b9) (w 0x4c013801d0b0e 0x1ae419c4013808a 0x10240fb800b0156 0x104c2c383c9013e)))) (q (q (q (w 0x761e4809f05b6 0xdc03782ff0779 0x11d41008009004f 0x20c04f801f0016) (w 0x3c0fb81710972 0x1141e484e10252 0xaa004c013003a 0x804023833f004e)) (q (w 0x27c00f800b08ea 0xf24004815f004f 0x4c00e8045084e 0xbc0b2857a8013) (w 0x11400582010d5a 0xbe04f83c9003e 0x3c2d281710001 0x162404e8045084e))) (q (q (w 0xe4018802f0b0e 0x27c022801d0012 0x10e436040018026 0x9c2f586ad0bb6) (w 0x11d41c68201079a 0x27c1e4801f0016 0x137400c81468013 0x242c3858900be)) (q (w 0xf2400f80010052 0x151c04f85710026 0x15c401680448003 0xcc3f140098002) (w 0x80402680530b3a 0x8e4046400f813e 0x19a434586e48027 0x161c0b280130faa))))) (q (q (q (q (w 0x5b40078031025a 0x1f40fb804d00a6 0x75c04f80450252 0x704303845e8027) (w 0x3c23b825100ee 0x242007c09f0402 0x8a00cc045084e 0x6402b82b1057e)) (q (w 0x2ec0b2812b00b2 0x4c00785870b1a 0x260048001008a 0xc2007c01b0b4d) (w 0xec022401390c2 0x18c00981648033 0x186402280190bf2 0x4e04f80010012))) (q (q (w 0x4c00880430b65 0x62008c00b013e 0x430c80110b1a 0x1ea400b40098012) (w 0x8aa008c0b10062 0x171c02281650472 0xf2404f833f03ee 0xcfc1e182010022)) (q (w 0x2400083c9013e 0xc003802a8023 0x27c100833f0022 0xe00483c90016) (w 0x26c0b880210251 0x1e05d80450ae6 0x4a40fb80bb0029 0x21c09481f70922)))) (q (q (w 0x1c2e38045084e 0x242e380030b0e 0xd2428240038002 0x4a4007865e800f) (w 0x109c006807b0176 0xc0448587008a 0x242e383c9013e 0x1762000c5470002)) (q (w 0x20c01c83b7000e 0x27c2e186190252 0x11403f80870002 0x12400080050936) (w 0x4a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h95 h97 h109 h112 h114 h117 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1271,(R Z2699 u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z351,Z1541,Z3010,Z351⟩,⟨(R u109 Z657 109),(R u98 Z1937 98),Z3633,(R u109 Z657 109)⟩,⟨(R u82 Z998 82),Z2223,Z4111,(R u82 Z998 82)⟩⟩,⟨⟨Z175,(R u82 Z1332 82),(R u63 Z2815 63),Z175⟩,⟨(R u65 Z452 65),(R (R Z1629 u31 31) u160 160),(R Z3094 u188 188),(R u65 Z452 65)⟩,⟨Z722,(R (R Z2009 u111 111) u119 119),Z3924,Z722⟩,⟨(R u82 Z1103 82),(R u109 Z2320 109),Z4157,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1437,(R (R Z2907 u119 119) u128 128),(R u65 Z239 65)⟩,⟨Z543,Z1779,Z3177,Z543⟩,⟨Z780,Z2064,Z3966,Z780⟩,⟨(R u95 Z1160 95),(R u63 Z2401 63),(R u95 Z1160 95),(R u95 Z1160 95)⟩⟩,⟨⟨Z317,(R Z1498 u125 125),(R Z2963 u125 125),Z317⟩,⟨Z606,(R u98 Z1837 98),(R u63 Z3237 63),Z606⟩,⟨(R Z827 u112 112),(R u98 Z2154 98),(R (R Z4056 u48 48) u112 112),(R Z827 u112 112)⟩,⟨Z1218,(R (R Z2646 u119 119) u123 123),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1285 u81 81) u91 91),(R (R u53 Z2726 53) u181 181),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z404,Z1547,(R Z3016 u114 114),Z404⟩,⟨(R u109 Z664 109),(R u98 Z1944 98),Z3868,(R u109 Z664 109)⟩,⟨(R u82 Z1010 82),Z2257,Z4118,(R u82 Z1010 82)⟩⟩,⟨⟨Z187,(R (R (R u27 Z1363 27) u31 31) u155 155),(R u63 Z2823 63),Z187⟩,⟨Z497,(R u95 Z1640 95),(R (R Z3118 u123 123) u128 128),Z497⟩,⟨(R (R Z748 u31 31) u143 143),Z2030,(R (R Z3931 u48 48) u112 112),(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1114 82),(R (R (R u109 Z2326 109) u111 111) u125 125),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z281,(R Z1441 u91 91),Z2912,Z281⟩,⟨Z556,Z1790,Z3221,Z556⟩,⟨Z789,(R u109 Z2096 109),Z3975,Z789⟩,⟨Z1182,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z1182,Z1182⟩⟩,⟨⟨Z331,Z1510,Z2968,Z331⟩,⟨Z613,(R u98 Z1841 98),(R u63 Z3244 63),Z613⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z4063,(R u82 Z907 82)⟩,⟨Z1225,Z2654,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),Z2794,(R u65 Z125 65)⟩,⟨(R u65 Z437 65),(R u127 (R u95 Z1588 95) 127),(R u63 Z3024 63),(R u65 Z437 65)⟩,⟨Z704,Z1958,Z3903,Z704⟩,⟨(R u53 Z1027 53),Z2269,(R (R Z4135 u48 48) u112 112),(R u53 Z1027 53)⟩⟩,⟨⟨(R u65 Z221 65),Z1394,(R Z2880 u184 184),(R u65 Z221 65)⟩,⟨Z512,(R u98 Z1736 98),(R (R Z3122 u123 123) u128 128),Z512⟩,⟨(R u95 Z758 95),Z2044,Z3939,(R u95 Z758 95)⟩,⟨(R u82 Z1121 82),(R u109 Z2362 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z289,(R (R Z1469 u31 31) u157 157),(R Z2938 u185 185),Z289⟩,⟨(R Z563 u91 91),(R Z1795 u97 97),(R (R Z3225 u125 125) u128 128),(R Z563 u91 91)⟩,⟨Z805,Z2106,Z3980,Z805⟩,⟨Z1202,(R Z2616 u179 179),Z1202,Z1202⟩⟩,⟨⟨Z336,Z1532,Z2992,Z336⟩,⟨Z618,Z1882,(R u63 Z3268 63),Z618⟩,⟨(R u27 Z935 27),(R Z2195 u171 171),(R (R Z4070 u48 48) u112 112),(R u27 Z935 27)⟩,⟨Z1229,Z2681,Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1325 82),(R (R Z2804 u114 114) u117 117),(R u65 Z129 65)⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1599 95) 127),(R u63 (R u27 Z3036 27) 63),(R u65 Z446 65)⟩,⟨Z718,Z1991,Z3914,Z718⟩,⟨Z1063,(R Z2275 u112 112),(R (R Z4140 u48 48) u112 112),Z1063⟩⟩,⟨⟨(R u65 Z231 65),Z1414,Z2897,(R u65 Z231 65)⟩,⟨(R u27 Z529 27),Z1763,(R u63 Z3128 63),(R u27 Z529 27)⟩,⟨(R Z772 u111 111),(R Z2059 u112 112),(R (R Z3952 u48 48) u112 112),(R Z772 u111 111)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2374,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z300,(R u95 Z1474 95),Z2958,Z300⟩,⟨Z594,(R u98 Z1827 98),(R u63 Z3232 63),Z594⟩,⟨Z814,(R u98 Z2145 98),Z4030,Z814⟩,⟨Z1213,(R (R Z2641 u119 119) u123 123),Z1213,Z1213⟩⟩,⟨⟨Z345,Z1536,Z2998,Z345⟩,⟨(R u109 Z651 109),Z1905,Z3325,(R u109 Z651 109)⟩,⟨(R (R Z965 u81 81) u91 91),(R Z2218 u111 111),Z4078,(R (R Z965 u81 81) u91 91)⟩,⟨(R u27 Z1248 27),Z2691,(R u27 Z1248 27),(R u27 Z1248 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R (R u53 Z2721 53) u181 181),(R u65 Z24 65)⟩,⟨Z400,Z1542,(R Z3012 u114 114),Z400⟩,⟨(R u109 Z659 109),(R u98 Z1938 98),Z3641,(R u109 Z659 109)⟩,⟨(R u82 Z1000 82),Z2233,Z4112,(R u82 Z1000 82)⟩⟩,⟨⟨Z176,(R u82 Z1334 82),(R u63 (R u53 Z2817 53) 63),Z176⟩,⟨Z455,(R (R Z1630 u31 31) u160 160),(R Z3096 u188 188),Z455⟩,⟨Z723,(R (R Z2010 u111 111) u119 119),Z3925,Z723⟩,⟨(R u82 Z1107 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4163,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,Z1438,(R (R Z2909 u119 119) u128 128),Z244⟩,⟨Z545,Z1780,(R Z3199 u190 190),Z545⟩,⟨Z782,(R u109 Z2091 109),Z3969,Z782⟩,⟨Z1161,(R u63 Z2402 63),Z1161,Z1161⟩⟩,⟨⟨Z320,Z1500,(R (R Z2964 u123 123) u125 125),Z320⟩,⟨Z607,(R u98 Z1838 98),(R u63 Z3239 63),Z607⟩,⟨(R Z828 u112 112),(R u98 Z2157 98),Z4059,(R Z828 u112 112)⟩,⟨Z1222,Z2647,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1286 u81 81),Z2753,(R u65 Z115 65)⟩,⟨Z405,Z1548,(R Z3017 u114 114),Z405⟩,⟨Z665,(R u98 Z1948 98),Z3897,Z665⟩,⟨(R u82 Z1011 82),Z2258,Z4121,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R u27 Z1364 27) u31 31) u155 155),(R u63 Z2824 63),(R Z190 u66 66)⟩,⟨Z498,(R Z1658 u128 128),(R (R Z3119 u123 123) u128 128),Z498⟩,⟨(R (R Z749 u31 31) u143 143),Z2040,Z3934,(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z1115 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z282,(R Z1442 u91 91),(R Z2933 u185 185),Z282⟩,⟨(R Z559 u91 91),Z1791,Z3222,(R Z559 u91 91)⟩,⟨Z791,(R u109 Z2097 109),Z3977,Z791⟩,⟨Z1190,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z1190,Z1190⟩⟩,⟨⟨Z332,Z1516,Z2969,Z332⟩,⟨Z614,Z1850,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z614⟩,⟨(R u82 Z910 82),Z2166,Z4064,(R u82 Z910 82)⟩,⟨Z1226,Z2678,Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),Z2795,(R u65 Z126 65)⟩,⟨(R u65 Z440 65),(R u127 (R u95 Z1589 95) 127),(R u63 (R u27 Z3025 27) 63),(R u65 Z440 65)⟩,⟨Z714,(R Z1983 u167 167),Z3906,Z714⟩,⟨(R u53 Z1032 53),(R Z2271 u112 112),(R (R Z4137 u48 48) u112 112),(R u53 Z1032 53)⟩⟩,⟨⟨(R u65 Z225 65),(R u27 Z1400 27),(R Z2881 u184 184),(R u65 Z225 65)⟩,⟨(R u27 Z518 27),(R u98 Z1739 98),(R Z3123 u128 128),(R u27 Z518 27)⟩,⟨(R u95 Z762 95),Z2047,Z3945,(R u95 Z762 95)⟩,⟨Z1126,(R u109 Z2363 109),Z1126,Z1126⟩⟩,⟨⟨Z293,(R (R Z1470 u31 31) u157 157),Z2946,Z293⟩,⟨(R Z564 u91 91),(R Z1796 u97 97),(R (R Z3226 u125 125) u128 128),(R Z564 u91 91)⟩,⟨Z808,(R u109 Z2109 109),Z4019,Z808⟩,⟨Z1210,(R Z2620 u179 179),Z1210,Z1210⟩⟩,⟨⟨Z341,Z1533,Z2994,Z341⟩,⟨Z621,(R u109 Z1887 109),(R u63 Z3269 63),Z621⟩,⟨Z950,Z2198,Z4073,Z950⟩,⟨Z1230,Z2682,Z1230,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1328 82),(R u63 (R u53 Z2808 53) 63),(R u65 Z130 65)⟩,⟨(R u65 Z447 65),(R u95 (R Z1600 u91 91) 95),(R u63 (R u27 Z3037 27) 63),(R u65 Z447 65)⟩,⟨Z719,(R (R Z2005 u111 111) u119 119),Z3917,Z719⟩,⟨(R (R Z1071 u81 81) u117 117),(R u109 Z2307 109),Z4154,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1432,Z2898,(R u65 Z232 65)⟩,⟨(R u27 Z531 27),(R Z1768 u33 33),(R u63 (R u53 Z3135 53) 63),(R u27 Z531 27)⟩,⟨Z777,(R Z2061 u112 112),Z3960,Z777⟩,⟨(R (R Z1153 u31 31) u151 151),Z2375,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z308,(R u95 Z1476 95),(R (R Z2959 u123 123) u125 125),Z308⟩,⟨Z595,(R u98 Z1828 98),(R u63 Z3233 63),Z595⟩,⟨Z815,(R u98 Z2148 98),Z4032,Z815⟩,⟨Z1214,(R (R Z2642 u119 119) u123 123),Z1214,Z1214⟩⟩,⟨⟨Z347,Z1538,Z3003,Z347⟩,⟨Z652,(R u34 Z1911 34),Z3328,Z652⟩,⟨(R (R Z967 u81 81) u91 91),(R (R Z2219 u111 111) u123 123),(R (R Z4105 u48 48) u112 112),(R (R Z967 u81 81) u91 91)⟩,⟨(R Z1260 u17 17),Z2692,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1282 u81 81) u91 91),(R (R u53 Z2722 53) u181 181),(R u65 Z25 65)⟩,⟨Z401,Z1545,(R Z3013 u114 114),Z401⟩,⟨(R u109 Z660 109),(R u98 Z1942 98),Z3644,(R u109 Z660 109)⟩,⟨(R u82 Z1007 82),Z2252,Z4113,(R u82 Z1007 82)⟩⟩,⟨⟨Z184,Z1337,(R u63 (R u53 Z2820 53) 63),Z184⟩,⟨Z486,(R (R Z1631 u31 31) u160 160),Z3111,Z486⟩,⟨Z724,Z2011,Z3928,Z724⟩,⟨(R u82 Z1109 82),(R (R u109 Z2324 109) u111 111),Z4164,(R u82 Z1109 82)⟩⟩,⟨⟨Z275,Z1439,(R (R Z2910 u119 119) u128 128),Z275⟩,⟨Z547,Z1781,(R Z3200 u190 190),Z547⟩,⟨Z783,Z2093,Z3970,Z783⟩,⟨(R u95 Z1163 95),Z2488,(R u95 Z1163 95),(R u95 Z1163 95)⟩⟩,⟨⟨Z328,Z1503,Z2965,Z328⟩,⟨Z611,(R u98 Z1839 98),(R u63 Z3241 63),Z611⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2158 98),Z4061,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1223,Z2652,Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1287 u81 81) u91 91),(R u53 Z2755 53),(R u65 Z117 65)⟩,⟨(R u1 Z423 1),Z1551,(R u63 Z3019 63),(R u1 Z423 1)⟩,⟨Z702,(R u98 Z1949 98),Z3900,Z702⟩,⟨(R u82 Z1012 82),Z2259,Z4122,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u27 Z1366 27) u31 31) u155 155),(R u63 Z2826 63),(R Z191 u66 66)⟩,⟨(R Z509 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3120 u123 123) u128 128),(R Z509 u66 66)⟩,⟨(R u95 Z753 95),Z2041,Z3936,(R u95 Z753 95)⟩,⟨(R u82 Z1119 82),Z2329,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z287,(R Z1444 u91 91),(R Z2934 u185 185),Z287⟩,⟨(R Z561 u91 91),Z1792,Z3223,(R Z561 u91 91)⟩,⟨Z794,(R u109 Z2102 109),Z3978,Z794⟩,⟨Z1191,Z2594,Z1191,Z1191⟩⟩,⟨⟨Z333,Z1529,Z2971,Z333⟩,⟨Z616,Z1852,(R u63 Z3265 63),Z616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2170,Z4067,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1227,Z2679,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1322 82),Z2799,(R u65 Z127 65)⟩,⟨(R u65 Z441 65),(R u127 (R u95 Z1594 95) 127),(R u63 Z3030 63),(R u65 Z441 65)⟩,⟨Z715,Z1985,Z3907,Z715⟩,⟨(R u53 Z1038 53),(R Z2272 u112 112),(R (R Z4138 u48 48) u112 112),(R u53 Z1038 53)⟩⟩,⟨⟨(R u65 Z226 65),(R u27 Z1401 27),(R Z2883 u184 184),(R u65 Z226 65)⟩,⟨Z519,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3125 63),Z519⟩,⟨(R u95 Z764 95),Z2053,Z3946,(R u95 Z764 95)⟩,⟨Z1129,(R u109 Z2364 109),Z1129,Z1129⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1471 u31 31) u157 157),Z2947,(R Z296 u66 66)⟩,⟨Z565,(R u34 Z1802 34),(R (R Z3227 u125 125) u128 128),Z565⟩,⟨Z809,(R Z2114 u97 97),(R (R Z4025 u48 48) u112 112),Z809⟩,⟨Z1211,Z2623,Z1211,Z1211⟩⟩,⟨⟨Z342,Z1534,Z2995,Z342⟩,⟨(R u109 Z648 109),(R u109 Z1893 109),(R u63 Z3271 63),(R u109 Z648 109)⟩,⟨Z962,Z2211,Z4075,Z962⟩,⟨Z1231,Z2683,Z1231,Z1231⟩⟩⟩,⟨⟨⟨Z139,(R u82 Z1329 82),(R u63 Z2811 63),Z139⟩,⟨(R u65 Z449 65),Z1606,Z3071,(R u65 Z449 65)⟩,⟨Z720,(R Z2006 u111 111),Z3918,Z720⟩,⟨(R (R Z1072 u81 81) u117 117),(R u109 Z2309 109),Z4155,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1433,Z2901,(R u65 Z233 65)⟩,⟨Z539,Z1777,(R u63 Z3137 63),Z539⟩,⟨Z778,(R Z2062 u112 112),Z3963,Z778⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2381 u112 112),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z309,Z1479,(R (R Z2960 u123 123) u125 125),Z309⟩,⟨Z599,(R u98 Z1829 98),(R u63 Z3234 63),Z599⟩,⟨Z817,(R u98 Z2151 98),Z4050,Z817⟩,⟨Z1215,(R Z2643 u119 119),Z1215,Z1215⟩⟩,⟨⟨Z349,Z1539,Z3004,Z349⟩,⟨(R u109 Z653 109),(R u98 Z1932 98),Z3496,(R u109 Z653 109)⟩,⟨(R (R Z969 u81 81) u91 91),(R (R Z2221 u111 111) u123 123),Z4108,(R (R Z969 u81 81) u91 91)⟩,⟨Z1267,Z2693,Z1267,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1283 u81 81) u91 91),(R (R u53 Z2724 53) u181 181),(R u65 Z28 65)⟩,⟨Z402,Z1546,(R Z3015 u114 114),Z402⟩,⟨(R u109 Z663 109),(R u98 Z1943 98),Z3756,(R u109 Z663 109)⟩,⟨(R u82 Z1009 82),Z2253,(R (R Z4115 u48 48) u112 112),(R u82 Z1009 82)⟩⟩,⟨⟨Z185,(R u27 Z1350 27),(R u63 (R u53 Z2821 53) 63),Z185⟩,⟨Z489,(R u95 Z1633 95),Z3112,Z489⟩,⟨(R (R Z747 u31 31) u143 143),Z2027,Z3929,(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1113 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z4167,(R u82 Z1113 82)⟩⟩,⟨⟨Z276,Z1440,(R Z2911 u128 128),Z276⟩,⟨Z551,Z1789,Z3220,Z551⟩,⟨Z785,Z2094,(R (R Z3972 u48 48) u112 112),Z785⟩,⟨(R Z1178 u119 119),(R u53 Z2499 53),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨Z330,Z1504,Z2966,Z330⟩,⟨Z612,(R u98 Z1840 98),(R u63 Z3242 63),Z612⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z4062,(R u82 Z906 82)⟩,⟨Z1224,Z2653,Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1290 18),Z2793,(R u65 Z118 65)⟩,⟨(R u65 Z434 65),(R u127 (R u95 Z1583 95) 127),(R u63 Z3023 63),(R u65 Z434 65)⟩,⟨Z703,(R u98 Z1950 98),Z3902,Z703⟩,⟨Z1021,Z2265,Z4123,Z1021⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R u27 Z1367 27) u31 31) u155 155),Z2859,(R u1 Z205 1)⟩,⟨(R Z510 u66 66),(R u98 Z1735 98),(R Z3121 u123 123),(R Z510 u66 66)⟩,⟨(R u95 Z756 95),Z2043,Z3938,(R u95 Z756 95)⟩,⟨(R u82 Z1120 82),(R u109 Z2361 109),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z288,Z1447,(R Z2935 u185 185),Z288⟩,⟨(R Z562 u91 91),(R Z1794 u97 97),(R (R Z3224 u125 125) u128 128),(R Z562 u91 91)⟩,⟨Z804,(R u109 Z2103 109),Z3979,Z804⟩,⟨Z1192,(R Z2615 u179 179),Z1192,Z1192⟩⟩,⟨⟨Z335,Z1530,Z2972,Z335⟩,⟨Z617,(R u109 Z1880 109),(R u63 Z3266 63),Z617⟩,⟨Z917,(R Z2193 u171 171),Z4068,Z917⟩,⟨Z1228,Z2680,Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R (R Z2802 u114 114) u117 117),(R u65 Z128 65)⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1595 95) 127),(R u63 (R u27 Z3031 27) 63),(R u65 Z443 65)⟩,⟨Z716,Z1988,(R (R Z3909 u48 48) u112 112),Z716⟩,⟨Z1057,(R Z2274 u112 112),(R (R Z4139 u48 48) u112 112),Z1057⟩⟩,⟨⟨(R u65 Z227 65),(R u27 Z1404 27),(R Z2884 u184 184),(R u65 Z227 65)⟩,⟨(R u27 Z522 27),Z1746,(R u63 (R u53 Z3126 53) 63),(R u27 Z522 27)⟩,⟨(R u95 Z767 95),Z2056,Z3950,(R u95 Z767 95)⟩,⟨Z1139,(R u109 Z2365 109),Z1139,Z1139⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1473 u31 31) u157 157),Z2948,(R Z298 u66 66)⟩,⟨Z593,(R u98 Z1826 98),(R Z3229 u128 128),Z593⟩,⟨Z811,(R u34 Z2125 34),Z4028,Z811⟩,⟨Z1212,Z2630,Z1212,Z1212⟩⟩,⟨⟨Z344,Z1535,Z2997,Z344⟩,⟨Z650,(R (R Z1901 u97 97) u117 117),(R u63 Z3273 63),Z650⟩,⟨(R (R Z964 u81 81) u91 91),(R (R Z2217 u111 111) u123 123),Z4077,(R (R Z964 u81 81) u91 91)⟩,⟨Z1235,Z2690,Z1235,Z1235⟩⟩⟩,⟨⟨⟨Z172,(R u82 Z1331 82),(R u63 Z2814 63),Z172⟩,⟨(R u65 Z450 65),(R (R Z1628 u31 31) u160 160),(R Z3092 u188 188),(R u65 Z450 65)⟩,⟨Z721,(R (R Z2008 u111 111) u119 119),Z3919,Z721⟩,⟨(R (R Z1074 u81 81) u117 117),(R u109 Z2311 109),Z4156,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1436,(R (R Z2906 u119 119) u128 128),(R u65 Z238 65)⟩,⟨Z542,Z1778,(R u63 (R u53 Z3139 53) 63),Z542⟩,⟨Z779,(R Z2063 u112 112),Z3965,Z779⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z2399 63),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z310,(R u95 Z1485 95),(R (R Z2961 u123 123) u125 125),Z310⟩,⟨Z605,(R u98 Z1836 98),(R u63 Z3235 63),Z605⟩,⟨Z820,(R u98 Z2152 98),Z4053,Z820⟩,⟨Z1216,(R (R Z2645 u119 119) u123 123),Z1216,Z1216⟩⟩,⟨⟨Z350,Z1540,Z3007,Z350⟩,⟨(R u109 Z654 109),(R u98 Z1936 98),Z3560,(R u109 Z654 109)⟩,⟨(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),Z4110,(R u82 Z997 82)⟩,⟨Z1268,(R Z2697 u114 114),Z1268,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
