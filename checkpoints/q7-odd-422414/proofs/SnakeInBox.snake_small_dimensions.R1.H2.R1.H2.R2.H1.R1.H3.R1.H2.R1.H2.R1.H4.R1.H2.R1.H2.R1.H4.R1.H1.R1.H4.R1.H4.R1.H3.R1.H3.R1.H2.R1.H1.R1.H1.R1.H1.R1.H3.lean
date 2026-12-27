import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879702695) (lf 14832853197) (lf 128653330300956)) (node (lf 7674638256168252833928) (lf 35737953558553) (lf 129207851638955) (lf 105565599039546)) (node (lf 120409073885339) (lf 106115288670369) (lf 8121147495) (lf 120409073885339)) (node (lf 368681) (lf 62127843434513) (lf 3162419) (lf 368681))) (node (node (lf 10134610055) (lf 132503030849705) (lf 1802400) (lf 128653464518686)) (node (lf 99516339658901) (lf 33539064487963) (lf 131957301805228) (lf 128655746220096)) (node (lf 8117288054694580748428) (lf 47834057990151) (lf 1007731) (lf 8117288054694580748428)) (node (lf 127005338427527) (lf 133605361377491) (lf 3219847) (lf 127005338427527))) (node (node (lf 13624254603) (lf 63225878470707) (lf 4353927054535982596134) (lf 15435874339)) (node (lf 118207768879251) (lf 35738222026781) (lf 132506990739632) (lf 16107044942)) (node (lf 1318945) (lf 1044949476249747592) (lf 1056887) (lf 1318945)) (node (lf 90068884478223274941366282) (lf 1761367) (lf 133050571571216) (lf 90068884478223274941366282))) (node (node (lf 43433863553039) (lf 16443220149) (lf 136904835915945) (lf 128654538260526)) (node (lf 828750302635262088) (lf 1532079) (lf 134156727894194) (lf 15435874405)) (node (lf 10805813401) (lf 15906480331) (lf 3162371) (lf 10805813401)) (node (lf 12685025453) (lf 66526426882073) (lf 128653061865496) (lf 12685025453)))) (node (node (node (lf 1204363) (lf 1450033) (lf 14832803997) (lf 10603487262)) (node (lf 3422773267) (lf 66524816023605) (lf 1062978719843958954) (lf 119859250413626)) (node (lf 120409073868947) (lf 680003) (lf 7986896983) (lf 120409073868947)) (node (lf 1482915) (lf 16174948553) (lf 3227973) (lf 1482915))) (node (node (lf 13355901063) (lf 132504104607917) (lf 1859683) (lf 11677319203)) (node (lf 1237015) (lf 67623924883483) (lf 7584210991) (lf 639043)) (node (lf 1302559) (lf 127008023044231) (lf 8255332459) (lf 1302559)) (node (lf 12416524455) (lf 981902380739747986) (lf 10939924496) (lf 12416524455))) (node (node (lf 11476885643) (lf 133603213598867) (lf 127558852821190) (lf 16241279011)) (node (lf 118208171532435) (lf 4362575901) (lf 1990771) (lf 14362124374)) (node (lf 18144022437905) (lf 50033081278475) (lf 1007727) (lf 18144022437905)) (node (lf 129204227498123) (lf 4353854988144777674774) (lf 10200834072) (lf 129204227498123))) (node (node (lf 43433863667727) (lf 65424767508519) (lf 136904835670185) (lf 12482723894)) (node (lf 50029859676187) (lf 1581121) (lf 2007157) (lf 133056342933606)) (node (lf 10805780625) (lf 14027432077) (lf 3326211) (lf 10805780625)) (node (lf 15906349229) (lf 4501428942933745877018) (lf 86871887822876) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 6376087631) (lf 102265185058846)) (node (lf 14161191059) (lf 136902151184565) (lf 7584194637) (lf 131953878499386)) (node (lf 33537051025421) (lf 1679561) (lf 7986667575) (lf 33537051025421)) (node (lf 98967590600866) (lf 1080978823225868432) (lf 3293523) (lf 98967590600866))) (node (node (lf 900812294115631238) (lf 132503030800529) (lf 133606435250403) (lf 12482723875)) (node (lf 47830836387863) (lf 549471593488007194) (lf 7449927759) (lf 15704342595)) (node (lf 423355959239458838) (lf 5973286983) (lf 8255266875) (lf 423355959239458838)) (node (lf 12416524425) (lf 5973385299) (lf 105562780467216) (lf 12416524425))) (node (node (lf 112711552966797) (lf 4094107701) (lf 127008761233574) (lf 102266258800686)) (node (lf 88520954929301) (lf 103916399599773) (lf 4501537042520553046098) (lf 133055269191766)) (node (lf 35736342732825) (lf 129206375243915) (lf 909407) (lf 35736342732825)) (node (lf 6862972516324592599178) (lf 118211594469526) (lf 102264782405656) (lf 6862972516324592599178))) (node (node (lf 783713206245908618) (lf 65424633258007) (lf 1925227) (lf 14362001462)) (node (lf 32437673615371) (lf 576496490458251296) (lf 8121131061) (lf 136355146301546)) (node (lf 319523) (lf 43435743043599) (lf 3309861) (lf 319523)) (node (lf 26941189349415) (lf 120960977617098) (lf 10469425180) (lf 26941189349415)))) (node (node (node (lf 9597689991) (lf 35737416572945) (lf 6375989279) (lf 117658348077086)) (node (lf 12013756563) (lf 136902151184537) (lf 130307900154029) (lf 12885540928)) (node (lf 121508719763613) (lf 1630279) (lf 16712106216) (lf 121508719763613)) (node (lf 56628540203047) (lf 102158438020455122562727954) (lf 3342691) (lf 56628540203047))) (node (node (lf 5033287691) (lf 8855234388183685070992) (lf 827491) (lf 1335374)) (node (lf 30238650327047) (lf 12550758555) (lf 132507057856721) (lf 14362001486)) (node (lf 88521357615255) (lf 13490512009) (lf 576527830298099772) (lf 88521357615255)) (node (lf 32438747504683) (lf 16443482325) (lf 119856431841296) (lf 32438747504683))) (node (node (lf 918828892453732493) (lf 16443154611) (lf 136905372803303) (lf 117659421818926)) (node (lf 720660063086346376) (lf 851282596235411612) (lf 134706483716307) (lf 128657491050586)) (node (lf 10805829785) (lf 128656552321162) (lf 1056833) (lf 10805829785)) (node (lf 11879686315) (lf 118211594469526) (lf 117657945423896) (lf 11879686315))) (node (node (lf 114908697043081) (lf 531455546046595094) (lf 4501501008774590709802) (lf 15704342582)) (node (lf 120407194837147) (lf 12953559201) (lf 136905641074869) (lf 120407194837147)) (node (lf 1368227) (lf 4058707078016750108686) (lf 3162411) (lf 1368227)) (node (lf 495422350444249102) (lf 120410617757850) (lf 10469621788) (lf 495422350444249102))))) (node (node (node (node (lf 1138823) (lf 11745452199) (lf 14832853149) (lf 131951865233436)) (node (lf 1204243) (lf 66524816023607) (lf 129758144512202) (lf 12482797626)) (node (lf 120407194820755) (lf 869298094524989600) (lf 8121147479) (lf 120407194820755)) (node (lf 10773348927599370633250) (lf 16174948557) (lf 3309875) (lf 10773348927599370633250))) (node (node (lf 11208351879) (lf 132504104607919) (lf 14765654176) (lf 131951999451166)) (node (lf 117108525703317) (lf 33539064422427) (lf 7584211051) (lf 131954281152576)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 1007723) (lf 8117414157133615939732)) (node (lf 783718705347707014) (lf 120410953375891) (lf 83572547584016) (lf 783718705347707014))) (node (node (lf 10403045515) (lf 92487031319405306755432466) (lf 4353927054535982366758) (lf 15436374118)) (node (lf 87421443301511) (lf 4362575931) (lf 132506990543024) (lf 16241279054)) (node (lf 18144022470681) (lf 1663051) (lf 1056879) (lf 18144022470681)) (node (lf 90068884532266470469812234) (lf 48934106488855) (lf 136349106503696) (lf 90068884532266470469812234))) (node (node (lf 43432789794827) (lf 16443154581) (lf 136905372803273) (lf 131953073193006)) (node (lf 1269787) (lf 1532063) (lf 134156727763122) (lf 16241279077)) (node (lf 10805813393) (lf 13758980237) (lf 3187075) (lf 10805813393)) (node (lf 11879686285) (lf 1794139) (lf 131951596797976) (lf 11879686285)))) (node (node (node (lf 1335435) (lf 35737416622125) (lf 14832738461) (lf 10940039198)) (node (lf 5570256915) (lf 66524816023593) (lf 129207784521898) (lf 12483076154)) (node (lf 120409073868939) (lf 811075) (lf 7986896951) (lf 120409073868939)) (node (lf 1417385) (lf 14027399313) (lf 3342661) (lf 1417385))) (node (node (lf 13356032135) (lf 132503030833297) (lf 63229100089443) (lf 11678277678)) (node (lf 17044108140563) (lf 549472143847866410) (lf 7449960551) (lf 14362001475)) (node (lf 18144022454287) (lf 117661167575174) (lf 8255332443) (lf 18144022454287)) (node (lf 15637749927) (lf 1089988771796639890) (lf 95667175669776) (lf 15637749927))) (node (node (lf 13624369291) (lf 837768498751226002) (lf 127558852821158) (lf 16241680498)) (node (lf 118208171532423) (lf 106115557187765) (lf 65428794531891) (lf 126458199326806)) (node (lf 35736342749209) (lf 99740291233316286277107722) (lf 1007711) (lf 35736342749209)) (node (lf 129205167055019) (lf 4353854987594686316566) (lf 10939990040) (lf 129205167055019))) (node (node (lf 87420906365067) (lf 65424767508503) (lf 1080992019110232232) (lf 12885426230)) (node (lf 50031738724379) (lf 292766964886405152) (lf 8121131123) (lf 136354877866086)) (node (lf 12953329817) (lf 15906611405) (lf 3350935) (lf 12953329817)) (node (lf 15906218125) (lf 4501428942933745811482) (lf 10469269532) (lf 15906218125)))) (node (node (node (lf 2617368583) (lf 62126769446959) (lf 6376087583) (lf 105563719991326)) (node (lf 10403111059) (lf 136901614280857) (lf 7584194605) (lf 133053390143546)) (node (lf 88521223397517) (lf 1745097) (lf 2039929) (lf 88521223397517)) (node (lf 1368103) (lf 1728595) (lf 3342675) (lf 1368103))) (node (node (lf 900812294652502150) (lf 132504104607889) (lf 128658297348258) (lf 12483584058)) (node (lf 47832447000599) (lf 12685107379) (lf 7449927727) (lf 16107044931)) (node (lf 423355959239458830) (lf 7047028807) (lf 8255135803) (lf 423355959239458830)) (node (lf 15637881001) (lf 14832804051) (lf 9664225296) (lf 15637881001))) (node (node (lf 774704907479523466) (lf 12416622771) (lf 1908841) (lf 105564793733166)) (node (lf 101715094462613) (lf 106115557138589) (lf 4501537042520553046066) (lf 136353804124246)) (node (lf 35736342732817) (lf 129207314768011) (lf 576527830432464990) (lf 35736342732817)) (node (lf 1417261) (lf 14430126230) (lf 105563317338136) (lf 1417261))) (node (node (lf 783713206245908614) (lf 65424633159703) (lf 59930564976683) (lf 14630469686)) (node (lf 50029859659787) (lf 576496490189815840) (lf 136905641320661) (lf 133057014022256)) (node (lf 352291) (lf 4058707078566841499718) (lf 3326245) (lf 352291)) (node (lf 61026184060943) (lf 990912328639266970) (lf 102265050841116) (lf 61026184060943)))) (node (node (node (lf 10134560903) (lf 62126769446953) (lf 14832771233) (lf 119857371365406)) (node (lf 14161240211) (lf 136901614182553) (lf 132507057627309) (lf 117660629778496)) (node (lf 121506572181645) (lf 47834058006599) (lf 136905574121656) (lf 121506572181645)) (node (lf 88859811084653856798556166) (lf 120410953392339) (lf 3342697) (lf 88859811084653856798556166))) (node (node (lf 2885902347) (lf 1466419) (lf 860261) (lf 14362001443)) (node (lf 47830836371463) (lf 102816351084699) (lf 132507057660081) (lf 14630469710)) (node (lf 10805829787) (lf 15638077641) (lf 576527829761228860) (lf 10805829787)) (node (lf 58827831877675) (lf 14832803989) (lf 126453501706256) (lf 58827831877675))) (node (node (lf 1171471) (lf 12416622741) (lf 132506789404873) (lf 119858445107246)) (node (lf 828750302635278484) (lf 1581243) (lf 134706483585203) (lf 131956025983066)) (node (lf 10805829777) (lf 1679437) (lf 8658034801) (lf 10805829777)) (node (lf 12684992683) (lf 66526426882133) (lf 119856968712216) (lf 12684992683))) (node (node (lf 97317584773261) (lf 531454995955236886) (lf 130307900334283) (lf 16107044918)) (node (lf 120407060603027) (lf 12953526449) (lf 134706416484532) (lf 120407060603027)) (node (lf 1400995) (lf 1712209) (lf 3244331) (lf 1400995)) (node (lf 495421800352890894) (lf 1810525) (lf 117658213859356) (lf 495421800352890894))))) (node (node (node (node (lf 1204359) (lf 11745452175) (lf 121510733455517) (lf 133051376877596)) (node (lf 1812127763) (lf 66524279136297) (lf 129758144512170) (lf 12482887738)) (node (lf 120407194820747) (lf 581699) (lf 8121147447) (lf 120407194820747)) (node (lf 1384611) (lf 14027432081) (lf 3350935) (lf 1384611))) (node (node (lf 13355835527) (lf 132503030849681) (lf 1704096) (lf 133051511095326)) (node (lf 954862087250813074) (lf 32439015923739) (lf 7584211047) (lf 133053792796736)) (node (lf 8117414157133615939724) (lf 118210990497927) (lf 1007707) (lf 8117414157133615939724)) (node (lf 3825541159) (lf 133605092909203) (lf 85771570872336) (lf 3825541159))) (node (node (lf 11476787339) (lf 133603213615283) (lf 4353927053985891008550) (lf 15704809578)) (node (lf 118208171548823) (lf 4094124061) (lf 132506722107568) (lf 16643981390)) (node (lf 18144022470673) (lf 50033081294923) (lf 1056863) (lf 18144022470673)) (node (lf 129204361732267) (lf 4353854988144777773126) (lf 85772107743256) (lf 129204361732267))) (node (node (lf 25840603750407) (lf 9002857885867424759956) (lf 136905372803241) (lf 133052584837166)) (node (lf 17044376608787) (lf 1433759) (lf 1099011914909499570) (lf 128658296356966)) (node (lf 12953329821) (lf 14832771277) (lf 3195139) (lf 12953329821)) (node (lf 15906250925) (lf 50033349713947) (lf 133051108442136) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 995415378645057692) (lf 95668115193886)) (node (lf 10134659219) (lf 66524816023577) (lf 1941613) (lf 126456320278586)) (node (lf 6862900449933387776138) (lf 630857) (lf 7986798679) (lf 6862900449933387776138)) (node (lf 1482921) (lf 132505178546321) (lf 3244363) (lf 1482921))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 106993846205060452603936802) (lf 442403)) (node (lf 17044108140551) (lf 549472143847866394) (lf 7449960527) (lf 14630469699)) (node (lf 18144022421519) (lf 126457260597382) (lf 8255332411) (lf 18144022421519)) (node (lf 12416589993) (lf 1089990970819895442) (lf 9664118800) (lf 12416589993))) (node (node (lf 13624500363) (lf 1482805) (lf 1044962122311188646) (lf 16644333688)) (node (lf 711652314142883974) (lf 106115557187757) (lf 64329148424243) (lf 128657222615126)) (node (lf 35736342749201) (lf 129207314784459) (lf 974959) (lf 35736342749201)) (node (lf 129204361715851) (lf 118211661586583) (lf 95667712540696) (lf 129204361715851))) (node (node (lf 96217938911371) (lf 30239992635415) (lf 1117020816129196200) (lf 548918)) (node (lf 32437673615379) (lf 576496490458316848) (lf 7852679253) (lf 131957099724906)) (node (lf 12953329809) (lf 15906480269) (lf 3178789) (lf 12953329809)) (node (lf 8707709976289488486540) (lf 4501428942383386017818) (lf 10940022812) (lf 8707709976289488486540)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 6376054863) (lf 10603749406)) (node (lf 12013723795) (lf 106115288604825) (lf 132507057873101) (lf 136351925076026)) (node (lf 121506840682651) (lf 1745101) (lf 4722911483303528562744) (lf 121506840682651)) (node (lf 30239724216359) (lf 63228026216531) (lf 3318163) (lf 30239724216359))) (node (node (lf 1812062219) (lf 7084346957107568115856) (lf 133056343859362) (lf 12885426211)) (node (lf 30238650327059) (lf 12550824107) (lf 7449731119) (lf 16241279043)) (node (lf 423355959239426062) (lf 14027399367) (lf 576527830298230876) (lf 423355959239426062)) (node (lf 15637749897) (lf 16443416787) (lf 9664315408) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 66528037642343) (lf 11677491246)) (node (lf 101715631349911) (lf 106115557073053) (lf 4501537042520552914994) (lf 14630559834)) (node (lf 35736342700049) (lf 128657491853515) (lf 1056889) (lf 35736342700049)) (node (lf 3288703019) (lf 118211594469526) (lf 10201096216) (lf 3288703019))) (node (node (lf 44532435656719) (lf 531455546046693414) (lf 4501501009324950700106) (lf 827446)) (node (lf 50031738740763) (lf 12953559225) (lf 136905641320629) (lf 136355548954736)) (node (lf 417827) (lf 4058707078566841499662) (lf 3211559) (lf 417827)) (node (lf 495422350444281894) (lf 120960977617050) (lf 105563585773596) (lf 495422350444281894)))) (node (node (node (lf 11208302727) (lf 62126769446929) (lf 1802448) (lf 10604027934)) (node (lf 14161436819) (lf 864792845361676440) (lf 131957302051020) (lf 119859653066816)) (node (lf 121508719730837) (lf 56630151028807) (lf 16712106168) (lf 121508719730837)) (node (lf 127005338443943) (lf 133605092925651) (lf 3252619) (lf 127005338443943))) (node (node (lf 9597722763) (lf 32439284441139) (lf 1892455) (lf 14362632278)) (node (lf 47832447049751) (lf 846779546229620890) (lf 132506789224625) (lf 15435874382)) (node (lf 10805829783) (lf 14027399305) (lf 549502933462122556) (lf 10805829783)) (node (lf 32438747488267) (lf 16443416725) (lf 128652524994576) (lf 32438747488267))) (node (node (lf 25840603766799) (lf 16443187381) (lf 132506789404841) (lf 11677769774)) (node (lf 828746454143238280) (lf 1581231) (lf 133605898215603) (lf 133055537627226)) (node (lf 12953329823) (lf 14027432139) (lf 8658034753) (lf 12953329823)) (node (lf 11611234445) (lf 48934106603545) (lf 10201374744) (lf 11611234445))) (node (node (lf 7674638247921714299016) (lf 1515577) (lf 130307900334251) (lf 16241279030)) (node (lf 102814874558603) (lf 12953526433) (lf 136355885252788) (lf 102814874558603)) (node (lf 1466531) (lf 62127843434573) (lf 3309867) (lf 1466531)) (node (lf 97318524510375) (lf 6241869853) (lf 119857237147676) (lf 97318524510375))))) (node (node (node (node (lf 1335431) (lf 792729753094504590) (lf 121510733389981) (lf 136349911810076)) (node (lf 3422740499) (lf 66524279136281) (lf 129758144315562) (lf 117660227125306)) (node (lf 120409073901723) (lf 614467) (lf 7986896999) (lf 120409073901723)) (node (lf 1417379) (lf 132505178579089) (lf 3178821) (lf 1417379))) (node (node (lf 11208417415) (lf 106114751766673) (lf 14765654176) (lf 136350046027806)) (node (lf 954862087519248530) (lf 67623924949019) (lf 7584211023) (lf 136352327729216)) (node (lf 8117414155484147122316) (lf 127007083520135) (lf 1007675) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 133605361344659) (lf 86871082516496) (lf 11879653543))) (node (node (lf 13624270987) (lf 133602810945683) (lf 128108608643271) (lf 16107462768)) (node (lf 118207768879239) (lf 4362575925) (lf 1085497268139327664) (lf 119861129461846)) (node (lf 35736342749213) (lf 58829979639883) (lf 1007735) (lf 35736342749213)) (node (lf 129205167038635) (lf 4353854988144777773078) (lf 86871619387416) (lf 129205167038635))) (node (node (lf 43432789794823) (lf 31339772796951) (lf 132506789159081) (lf 136351119769646)) (node (lf 32437673631771) (lf 105565599940766) (lf 133605831098546) (lf 131956831289446)) (node (lf 106113677861009) (lf 15906513101) (lf 3293443) (lf 106113677861009)) (node (lf 12684992653) (lf 4501428942933745877066) (lf 136349643374616) (lf 12684992653)))) (node (node (node (lf 89070240874630) (lf 26941189333009) (lf 6376087639) (lf 10603642910)) (node (lf 12013707411) (lf 106115288703129) (lf 7584194667) (lf 128655343566906)) (node (lf 8043618172539877081226) (lf 11953940565911115726914) (lf 7986798647) (lf 8043618172539877081226)) (node (lf 1482925) (lf 16174948497) (lf 3293515) (lf 1482925))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 106994141370980030466244642) (lf 1335350)) (node (lf 30238650343447) (lf 549472143847800858) (lf 7449960495) (lf 15435874371)) (node (lf 17044242358287) (lf 1646665) (lf 8255266907) (lf 17044242358287)) (node (lf 15637815465) (lf 1744981) (lf 102264245534736) (lf 15637815465))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 127558852591782) (lf 11677384750)) (node (lf 1253401) (lf 103916399665309) (lf 63228563054643) (lf 131955757547606)) (node (lf 18143888220177) (lf 120410282221707) (lf 974943) (lf 18143888220177)) (node (lf 129205167022219) (lf 14430126278) (lf 10200989720) (lf 129205167022219))) (node (node (lf 711647915559436422) (lf 65424633258023) (lf 1117024664621220008) (lf 639030)) (node (lf 50029859659795) (lf 576496490458316832) (lf 8121131093) (lf 133056611369066)) (node (lf 7084274890716363292816) (lf 8707854109071898132620) (lf 3227941) (lf 7084274890716363292816)) (node (lf 1433647) (lf 121510733439179) (lf 95667980976156) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 62126769446957) (lf 6376054815) (lf 10603839518)) (node (lf 14161207443) (lf 136902151184553) (lf 132507057873069) (lf 12885450816)) (node (lf 121506572230805) (lf 14228750536) (lf 4722911483303528431672) (lf 121506572230805)) (node (lf 30239724199943) (lf 50033618214931) (lf 3309923) (lf 30239724199943))) (node (node (lf 2885804043) (lf 8855301943827497320616) (lf 133056612294818) (lf 12886237248)) (node (lf 47830836371475) (lf 12550824091) (lf 1974385) (lf 16643981379)) (node (lf 423355409148067854) (lf 15638012103) (lf 576527830298230844) (lf 423355409148067854)) (node (lf 1400875) (lf 14295916693) (lf 117657408552976) (lf 1400875))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 108807751488355205353373736) (lf 11677581358)) (node (lf 101715631349909) (lf 864795044787683500) (lf 4501537041969656250418) (lf 126458467762266)) (node (lf 10805829789) (lf 119860459298954) (lf 1056881) (lf 10805829789)) (node (lf 4094009387) (lf 14430027926) (lf 10201186328) (lf 4094009387))) (node (node (lf 2951695242168969052172) (lf 531455546046693398) (lf 4501501009324950700074) (lf 15435874358)) (node (lf 87421711769739) (lf 12953559217) (lf 134706483601589) (lf 136355683172466)) (node (lf 811043) (lf 4058707078566841466894) (lf 3309863) (lf 811043)) (node (lf 495422350444281870) (lf 120960977551514) (lf 10469531676) (lf 495422350444281870)))) (node (node (node (lf 13355786375) (lf 132503030849709) (lf 14765654176) (lf 126454441230366)) (node (lf 86321931657363) (lf 1531963) (lf 130307833036972) (lf 126456722931776)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 16712007864) (lf 6936696433977169445004)) (node (lf 127004935774343) (lf 133605361361107) (lf 3187075) (lf 127004935774343))) (node (node (lf 11476770955) (lf 32439284424723) (lf 4353927054535982596166) (lf 14630469667)) (node (lf 87421443301523) (lf 1548349) (lf 132506990739664) (lf 15704342606)) (node (lf 720663361889681550) (lf 15638012041) (lf 1056891) (lf 720663361889681550)) (node (lf 58827831894059) (lf 1098999269653364884) (lf 131951059927056) (lf 58827831894059))) (node (node (lf 43432789811215) (lf 12685058197) (lf 136904835915977) (lf 126455514972206)) (node (lf 828750302635278472) (lf 1581215) (lf 134156727894226) (lf 136354072559706)) (node (lf 88521223381137) (lf 14832738507) (lf 8657969217) (lf 88521223381137)) (node (lf 15906218155) (lf 66526426882121) (lf 126454038577176) (lf 15906218155))) (node (node (lf 7674638256168252850316) (lf 66524279136309) (lf 130307900137643) (lf 16643981366)) (node (lf 120407060603019) (lf 12953460897) (lf 8121147507) (lf 120407060603019)) (node (lf 1859747) (lf 62127843434569) (lf 3326251) (lf 1859747)) (node (lf 11879702699) (lf 14832853205) (lf 126454307012636) (lf 11879702699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a37cc3a1079d 0x16c237dc215043a 0x1bee37d85ab0426 0x1bf625284a70d79) (w 0x197a37fc501087d 0x198a380c6e70952 0x1c0638084a50966 0xbca381c05d03ed)) (q (w 0x66422247058422 0x1c2607a81308e0f 0x1452385c21d05e5 0x10c4224470d8506) (w 0x1c4614682f28e1f 0x1c4e36b80f50d19 0x11ba38ac28304e9 0x6640fa47178356))) (q (q (w 0x1c6e26c84828e33 0x180a38ec21305e5 0x72c308471f8582 0x31c1eb47218c1a) (w 0x14bc29886888e47 0x140428186ca8e4b 0x1bac28686d28e4f 0x3d409947278e4e)) (q (w 0x199c28186588e53 0x140c288867e8e57 0x1b4c28286708e5b 0x141433b472d8e5a) (w 0x143c375472f8a02 0x7da397c72f0cfe 0x9240074731837e 0x167c2c0473382fa)))) (q (q (q (w 0x1cd616182ec8b03 0xf5a39bc25d09f9 0x11542214739866a 0x1cf605781348e77) (w 0xbba39fc2530495 0xb7430647418586 0x31406c474385be 0x1d1e1c484248e8b)) (q (w 0x3a3a4c40f0c35 0x1a223a5c0fb01fe 0x18dc007474d8a4a 0x18ce319800e8e9f) (w 0x15cc187856b0b15 0x104420a86c68ea3 0x185c20b86b88ea7 0x106420a86188eab))) (q (q (w 0x41400747558eaa 0x141433747578206 0x144433547598d8a 0x18623aec69b0eb7) (w 0x3a3afc60f0a22 0xa0c369462f8c5e 0x3823b0c69b0ce2 0x148429c47638532)) (q (w 0x18f631e81908ecb 0x1d9e30c85030c4d 0x1da630785050c4d 0x1dae31184a70c2d) (w 0x1a8c3b6c4a70d31 0x60c2b585728edf 0x15ce04b83f48ad7 0x19a23b8c2e30d01))))) (q (q (q (q (w 0xe8c1e9477385c6 0x72e0e584868eeb 0x1dde35384ff0d49 0x1de633585050d4d) (w 0x12123bdc099001d 0x1554353477d8862 0xe541f4477f8ab2 0x1b3c22c86ca8f03)) (q (w 0x1e162ab85e28f07 0x97c1dd811d014d 0x1e1e09a860c84bf 0x1e2630684170cb1) (w 0x1c9434785330db1 0x195c20c860c8e4b 0x1d263a486188f17 0x1d2420b84130d8d))) (q (q (w 0x188c25186208e93 0x187c25886168f1b 0x185c25686208f1f 0x181416086928f23) (w 0x1e5616485ee8f27 0x1a623cbc2c90c01 0x10643624799896a 0x18ac007479b8c4e)) (q (w 0x1ae425886ca8f3b 0x18e631c800e8f3f 0x1e86312842b0c41 0x1e8e0d381ab0989) (w 0x130c260833b08d9 0x187c07385fe8f4b 0x12bc33147a78d1a 0x128c33047a98dda)))) (q (q (q (w 0x10da3d4c7a90952 0x121a3d5c04b090e 0xbba3d6c1db03d2 0x6fc15747af8592) (w 0x7ea3d9c2c50f63 0xab23dac19900ba 0x123c23b47b78482 0x13041b3849e88ef)) (q (w 0x6b411a47b9898a 0x19cc0cc86d68f77 0x1efe24785348f7b 0x134a3e0c39b062d) (w 0x167c2b047c38482 0x60c000856d0f8b 0x1bc414186a08f8f 0x1f2e16482f08f93))) (q (q (w 0x1f362a8821103ed 0x23e7c2c50ec9 0x14ea2b0c5630ac2 0x13a429b4563891e) (w 0x1f4e12082aa8fa3 0xbba3eac28704f1 0x15143a047d78ec2 0x1f6e0c982788fb3)) (q (w 0x179a3eec20905e5 0x199a3efc2810506 0x194a3f0c695037e 0x145a3f1c64f0506) (w 0x6640fd47e5850e 0x1fa616285388fcf 0x122a21ac17f0869 0x14da3f5c0490096)))))) (q (q (q (q (q (w 0x11c24547ed891a 0x6640fc47ef808a 0x1fce14182f28fe3 0x1fd62a282c105dd) (w 0x184a3fbc24104e9 0x90426b47f98506 0x1ff610a81f68ff7 0xa1c3ffc0af04ed)) (q (w 0x200e12082769003 0xbc2402c10907e9 0x15143854807857e 0x198c10885be8e17) (w 0x202e0f782131013 0x1a9a404c6fb1011 0xe841fc480d850e 0x204620083f6901f))) (q (q (w 0xfc2409c401062d 0xb142fa48158802 0x206622a8514902f 0x1a9a40dc09307a5) (w 0x207627484eb0a32 0x12fc26181af08d9 0x207e09d842088db 0x108a410c3d30d35)) (q (w 0xcd418b482382ae 0xfbc20e83d706ba 0x1a7434d83d30736 0x1f52412c411082a) (w 0xd7c1fa47d58a9e 0x20964128698904f 0x1a62414c48d0a69 0xf5c415c69b082a)))) (q (q (q (w 0x20be2088698905b 0xecc18b48318d3a 0x13ea41ac7391067 0x20de28c851f04ba) (w 0x20e630984190d31 0x1074409c3ff1025 0x1a6c3ab83251077 0x1a6420c84150c26)) (q (w 0x18de34e882d0c6e 0x1dc42a585450fd1 0x209440786a5103a 0xcdc20185f507f6) (w 0x100418b8839105a 0x18dc34e882b07fe 0x209434e863707ee 0x207c1fb4637905e))) (q (q (w 0x1840fb47578d3a 0x1a6420887568ee3 0x20823abc839104a 0xecc1ff869d081e) (w 0xcd43ab8365062e 0x135231bc82d0c6e 0x1d5e2a7854b0482 0x10943ab833b1039)) (q (w 0x1a94171813d0d02 0xffc18b83930742 0x1064309866b0802 0x109240ec6370d32) (w 0xf3c19a8637027a 0x1a6420c8613103a 0x20761ff8401062e 0x184c40fc13d0841))))) (q (q (q (q (w 0x18dc40e86990832 0x207627485188c6f 0x11aa3eac1990fa9 0x208628c851d0366) (w 0x18de41586371061 0x3a412c1a30895 0x1f142c345cb8b96 0x1f1a2c3c30f0002)) (q (w 0x13f211fc23d047e 0x104436f47c584c2 0xecc210482b8d8a 0x614007482d87a6) (w 0x20be1c48316830b 0x19ba418c33b062d 0x176a41cc6730822 0x108241ec5d70822))) (q (q (w 0x1ae241fc42506ca 0x1d4e3a986bb081e 0x60a420c21503f1 0x13a429c47518ea2) (w 0x1b32422c5191087 0x16d2423c6bf082a 0x1962424c5b7082a 0x1b02425c657082a)) (q (w 0x9ea426c6cf082a 0x1514179484f8332 0x1964207865a90a3 0x193c14085cc90a7) (w 0x215e1fe853a90ab 0x137a42cc3a107a5 0xe7c1fa885b8772 0x217e20183f490bb)))) (q (q (q (w 0x6ce28c81b30a39 0x193c430c05d0b59 0x209e41383f890c7 0x219620b80b10261) (w 0x108a433c2c30559 0x154a434c16d070a 0x14cc3c0486b89fe 0xd141a4858690db)) (q (w 0xcec19a844e868b 0x21c621884de90df 0xd62439c0e710c9 0x21d61fa83f10096) (w 0xbba3d7c5590f5d 0x58c1c848778aba 0xc54189841d0842 0x21ee1b5849e90f3))) (q (q (w 0x11d243ec22f0981 0x21fe29184a3091e 0x20ba440c4590989 0x3a41f5482f8706) (w 0x21ea441c52f068e 0x221626284bf03ca 0x4c2443c05f0265 0xe6c1ab488981ce)) (q (w 0x5142e2488b862e 0x64019488d8b46 0x154a00cc08100fe 0x6c40184033896a) (w 0x223e37d82f280ff 0x196a448c5010aa5 0x148429286650742 0x64424b846e9127))))))) (q (q (q (q (q (q (w 0xdca44ac4f709e6 0x17c09a489786f6 0x94c24b81909133 0x226e28e81b31042) (w 0x112a44ec0bd0261 0x114c21f489f88ba 0xafc09385ee9143 0x228e29a853707fa)) (q (w 0x197c452c4b10aa5 0x162e2c5830e914f 0x227a454c5270aa5 0x227e0c884a1033e) (w 0x1124455c02b0895 0x13dc44f818b112a 0x22b618a843109be 0x1c0437fc4550dfd))) (q (q (w 0x1462457c65f0cc6 0xb0c32848b18972 0x14942a948b38ca6 0x22de16d8650916b) (w 0x17ba45cc1cf0e65 0x12c445a48bb87fa 0x197c32b850d0822 0x196c19683cf0cb2)) (q (w 0x22fe214843e917b 0x1e1a460c50d0aa5 0x16ac306805f017a 0x10840a0816902b2) (w 0xb1415648c38cae 0x3c08586510a4e 0x17bc071823b0132 0xee4271862b0e96)))) (q (q (q (w 0x1d2e45e83f907e2 0x183245ec32d079d 0x229432b48c585c6 0x13cc3338501114b) (w 0x137c32d85250cbe 0x149445148c788f6 0x2326020804b1147 0xfd2463c853118d)) (q (w 0x22f446383530ef6 0x18ac26f84e70772 0xdca3a5c74b08f6 0x1ebc2f748c7863e) (w 0xb1407582ac9197 0xf3c01483d2919b 0x16ac02f83768053 0x197c4608658919f))) (q (q (w 0xa432d852510a6 0x3d443348c18e96 0x1d0c17188b291a3 0x12c432b48b38c1a) (w 0x230632f88c111a7 0xadc46ac8a90ca1 0x23041ff83f091af 0x1c9c42588d691b3)) (q (w 0x195c27984b10052 0x11ec26f84e710ba 0x1d2c32f88c111b2 0x23061f087e48e97) (w 0x74246bc79510ed 0x22e412548d98576 0x236c464848a91b7 0x12341e98095001e))))) (q (q (q (q (w 0x13dc274862b115a 0x137c27383b9077a 0x2092464c74b0862 0x2096218818b112a) (w 0x64422e832b0891 0x196c46488250942 0x13dc31588ad062a 0x20963a5843109be)) (q (w 0x21741f8804b0ef5 0x137c27383b9104a 0x18ac3a58431115a 0x138c218889a8e97) (w 0x155433384f309be 0x22f23a5c62b0e96 0x155c2a9477b8052 0x22562878552904b))) (q (q (w 0x2244333489b8c9e 0x107245ec821115b 0xc5c464c36b06ce 0x23623a5c74b11b7) (w 0x3d41f448d98092 0xc5c1da882091bb 0x23861ce88da91bf 0x237e3a588c911bd)) (q (w 0xed41d988b10839 0x1d2c46f8495062e 0x238e0b485cc91bf 0xff4472c34307cd) (w 0x22d2473c5ef0916 0xe7432d88530a02 0x1c044648317073e 0x237c33385550e96)))) (q (q (q (w 0x149445248e98cbe 0xe7432d8853114b 0x23a424a8317073e 0x237c33385550a02) (w 0x147a46fc65f0e96 0x23a6230844b0352 0x13d418b84990321 0x23a428e88eb876a)) (q (w 0x74424548ed8862 0x23c6288864e91df 0x126424588d907ed 0xe7c18b836106d6) (w 0x162418748d98862 0x7ac09388e6861f 0xecc15b82b50566 0xea41258191076e))) (q (q (w 0x23ac270809d04a6 0x238447488ed10a6 0x10c41c983e30a4a 0xace315874b11be) (w 0x124225819f001d 0x23ac24583f708c2 0xc5c270836106d6 0x196c1cf83a711b2)) (q (w 0x10c43a5862b0566 0xac19542b391be 0x239e22485898896 0x1142475c18b08de) (w 0x228a38bc4490e2e 0x27404884e109d2 0xea41b5836d0136 0x10c43a5848d062e)))))) (q (q (q (q (q (w 0x1d2a451c3e311be 0x228e45188e191c2 0x228c18a88eb0941 0xacc46f843111c2) (w 0x3c23788aa9147 0xfdc27e8049031a 0xd841b584e10916 0xe7c1d3831711b2)) (q (w 0xacc38b88a30cb6 0x237c218874b0c56 0x228e22c85188567 0x1142455c35711dd) (w 0x22ac001832b0346 0x239c22e8191048a 0xe741da84e10862 0x125c24a8317073e))) (q (q (w 0x10c43a5862b0566 0xed428c42b391be 0x125422c83171157 0x155433385570cc6) (w 0xace3a588df0566 0x1f8c143816b0b99 0x4c4306474b8c9e 0x237e38088b491b3)) (q (w 0x4c2470c7af0ca5 0x143446f48eb815e 0x1e5432948df8cbe 0x109420588ed82ba) (w 0x55c47648ef883a 0x23b647783650842 0x1dec42588df0cb1 0x205246fc6630aae)))) (q (q (q (w 0x237c32d8815869a 0x149445648df862e 0x23be1a683f0915b 0x137c273825909f9) (w 0x23d60ae883e91e7 0x23de146815105dd 0xad41a881d903a1 0x22fc2738483090a)) (q (w 0x1dec32c850d063e 0xe0c25f84c308a6 0xacc31586570962 0x237e46f83170cbe) (w 0x208247cc05f06e9 0xbc432948fb89e6 0x196428688a491fb 0x9da452c8530cbe))) (q (q (w 0x42c1fc48ff817a 0x240e46286509203 0x228628688a10a31 0x241628e82fd0841) (w 0x195c258831f1141 0x228632f877b0cb2 0x121c1fc82bb11a9 0x137c21488a0920f)) (q (w 0x10fa450c8df09e6 0x3ac1f54909863e 0x225c236490b8a66 0x194c14688d6912f) (w 0xe440b4816d0b9a 0x50420e831510f2 0x230c32748d78842 0xb6c171810102de))))) (q (q (q (q (w 0x149c32d865107ea 0x235c1c785530a4a 0x1dec32c86570962 0x199c280841d0842) (w 0x237c1dc865f1142 0x235e3bd884a9187 0x12c445648c39186 0x3ac48148ad8cbe)) (q (w 0x22b432b48df81d2 0x225c45748ad9142 0x12c418f89070686 0x196432f86670a02) (w 0x22b432d86570ef6 0x10a427188a10566 0x225e46b88c309be 0x1214241804d06ad))) (q (q (w 0x22be05e864e915b 0x230e1c7837b119d 0x22843338555112d 0x26415d824a912f) (w 0x134315835707ea 0x139c12c83150772 0xd7420e462b89be 0xc5c467c35f1143)) (q (w 0x10c4241862b11af 0x18ae15988970efa 0x21da44bc459097d 0x3a44434903851a) (w 0x243614082f2920f 0x17ba487c05f0b55 0x196a488c3e911be 0x5fc21948a5914a)))) (q (q (q (w 0x68e0bc81a28867 0x74221bc17f086d 0x5f412541d182f6 0x1cfe0be873e8497) (w 0x702404c2e91011 0xc1c1a541c182e6 0x70e0b981c28697 0x90a21dc43b08ad)) (q (w 0xc241cc424382ea 0x66e0b8819a8733 0x10ba216c1770859 0x5ac3b1417782ee) (w 0x115e2098708885f 0x21e23b1c5270f65 0x5fc3d548798812 0xd1618383448f57))) (q (q (w 0x219a489c52507cd 0x106444348678a4e 0x245e2888552922b 0x1e1a48cc78b0f0d) (w 0x1c44f47878f12 0x227e0a484568f13 0x22b3c5670001 0x159400045698ad2)) (q (w 0x15962b681828003 0x60a2b6c56f0305 0x167c2bc41838ae2 0x62d080008adf) (w 0xc3a2b6c59d0ad9 0x16542c7430f8b3a 0x15e62ca85908ae3 0x15fa2b3c5950acd)))))))) (q (q (q (q (q (q (q (w 0x16142b4457f8b0a 0x5e60bc800e8ad3 0x3a0c4c189001d 0x5ec007417f82fe) (w 0x5f60be800e82f7 0x3a0c3c187001d 0x190c00745858c16 0x1646325800e8b1f)) (q (w 0x3a2cac647001d 0x1934007459d8bda 0x1686322800e8b3f 0x642007c5a9001d) (w 0x2c0c84007800e 0x3600681908017 0x5da0c8c30b0859 0x10e40c841778616))) (q (q (w 0x5de21c81768323 0x1c52216c5590e69 0x105c44e44398a0a 0x17b602487aa8b53) (w 0x21b2305c14310e5 0x2cc1e54643881e 0x195c2e6864f063e 0x199c329851d0532)) (q (w 0xe4c45285550ab2 0x1964286839f10a6 0xc5c1da865f073a 0x233c24146458c56) (w 0x102c488464789b2 0x22f2325c52507f6 0x197c325841d0706 0x18ac32283930a4a)))) (q (q (q (w 0x191415986468c9b 0x234c32f46478c56 0x1c54323864c8e2b 0x193620886568c8f) (w 0x156432946478c8e 0xe0c261842505fe 0xacc32385570cc6 0x2352323c65b0c8a)) (q (w 0xfdc32f850d0572 0x1cd61a684870802 0xe0c261822903a1 0x156433186530572) (w 0x212c02487350aae 0x196438a83f7090e 0x191c1d08401069a 0x1916322862b0566))) (q (q (w 0x13418b839f06ad 0x7440c7824a8c8f 0x191a38ac09d056a 0x120c315877d119e) (w 0xace32282b30862 0x2740be83290751 0x191e1a388c68c8b 0x14bc25588530aa5)) (q (w 0x12ac32347358cb6 0x14bc25585528c8f 0x195a3d5c2b30cc2 0x137a323c37b0c8e) (w 0x1cd2436c2b30866 0x1dec2aa865f0a02 0xc5c43684f30cce 0x107239ac2b30cc2))))) (q (q (q (q (w 0x198432d865f0c8e 0x214c32c83b30566 0x1cd618b8735073a 0x1cd41cf83ff10e9) (w 0x5f239ac2b3062e 0x1eaa429c00b000e 0xa343fa47ab8a02 0x1eae32687aa8feb)) (q (w 0x196a44ec52f0aa5 0x1eae333865f0f56 0x1072452c34707cd 0xe4c32683830c96) (w 0x1382325c7351042 0x21b245ec3a9013a 0x192e32d87ab0c96 0x193a3d5c36b0985))) (q (q (w 0x5ac30685cd0ffe 0x8ec2ac865311ea 0x147413e883f0a82 0x10cc27085550cce) (w 0x192e39a864b0566 0xbc2436c7e30f5d 0x143c32748c78586 0x195c208889d11a7)) (q (w 0x198432d865f0956 0x2cc32748d58566 0x15543334911878e 0x1e1e02f87869237) (w 0xabc1f584730a79 0x17bc07582c50a5e 0x13a433083fb0816 0xb6c20e86510a8a)))) (q (q (q (w 0x156433186530706 0x14f639a82b30aae 0x23522c1c5670b05 0x14f632d864b0a7a) (w 0x192e20088a107e1 0x38c09d89150c19 0xd742d583f70cae 0x20fc20e8141070a)) (q (w 0x14f639a853d0802 0xe0c39ac5570cc5 0x194a46ac41d1143 0x2f43c3488f911e) (w 0x216a3c3c60d0b56 0xed4273485b8766 0xd1c43f491d89c2 0x2276256889c923f))) (q (q (w 0x195a490c7a90aa5 0x12b42a94923913a 0x248e4788922924b 0x193a493c6610cb6) (w 0x199c44e89298a0a 0xf3c22385190cae 0x196c33089270cb2 0xee442d865b0c9a)) (q (w 0x154a493c3ff0766 0x207c066492b91e2 0x10841e9802901a2 0x24ac32c40d1811e) (w 0x14bc25683bf01a2 0x1cac2a940d189c6 0x12b42818552925b 0xdca497c2b30cc2)))))) (q (q (q (q (q (w 0x24bc32c83cf0632 0x13cc20e866706f6 0x196c297834701a2 0x249c33084ad10ea) (w 0x346159853d062e 0x12fc26281e5093d 0x24be12a824a893f 0x1962068c0d10cad)) (q (w 0xe7c32d839d1246 0xacc18b80d10cc2 0xe7443a865a81a3 0x34432b884b0822) (w 0xc5c29e82b3124e 0x248e3ca82f081a3 0xb1442b49278df6 0x24c627988a290af))) (q (q (w 0x17bc499c3fd1105 0xe3c4878374926b 0x23b429d490f86f6 0x22ee41f81571176) (w 0x22ee45d88f90c19 0x102c2f788df07d5 0x23b61a3852f07f6 0x16ac331848f1175)) (q (w 0x10741bd83850706 0xd1c256852f11da 0x173437d87109177 0x198445d80d091db) (w 0x23e245dc6570566 0x15a42cc48f98702 0x24e60b18422926f 0x56c32986fb0f95)))) (q (q (q (w 0x183249dc14102ba 0x5140984935926a 0x164e2b48592927b 0x2c00680070f39) (w 0x25062828552927f 0x4d24a1c4591109 0x22bc3a14945817a 0xb0c0808650928f)) (q (w 0x25263d782ef0bde 0x24aa4a5c0f90c19 0x198429183830f52 0x253602f86569257) (w 0x4d24a7c2ff0989 0x18342e680b1129a 0x108c0a0815d02d6 0x100443485ab1256))) (q (q (w 0x21944a5879490d3 0x24ae071815505e2 0x20fc0a081611245 0xfdc404892b0b9a) (w 0xe141ae83830b56 0xe4c1fa49238802 0x2c443283c701c6 0x55c49d85ee9257)) (q (w 0x194c491841c9277 0xfc2434c40110d2 0x10741d0892386ba 0x21a432c494b8802) (w 0xacc45d865b1296 0x193432d486981a2 0x32c19483d88c9b 0xd3c3c581030f3a))))) (q (q (q (q (w 0x212c1d0882707e2 0x344434864d0802 0x1cd639a80d18a7a 0xc5c39a89311235) (w 0x199a39ac53d01a2 0x155c33185551286 0x1cd4450853d0566 0x235439a42b381a2)) (q (w 0x1342068c2b301a2 0x14ac2a942b38856 0x21a60a289148a7b 0x191e32b84110c8d) (w 0x19823c0c52b0f01 0x129c2a948a18f7e 0x14ac46ac6571177 0x253621484d09237))) (q (q (w 0x199c27f891b0cc5 0x199418b83ff0cb6 0x14ac1f4491b81a2 0x24f649e874292a3) (w 0x194c3f181530f5d 0x19641e980a9127a 0x17bc46f8951072a 0xfec1c785ab0cb6)) (q (w 0x237c3c047e38c9a 0x2a409e88d88f03 0x237c3c0865907a6 0x193432d84250282) (w 0x199c326891b0fc6 0x10242f783b307f6 0x344332831707fe 0x1f8e1dc88208f03)))) (q (q (q (w 0x129c327850b0aa5 0xffc32d852b0cae 0x198c0688665062e 0x236618b83ff0c9a) (w 0x22b432c86470cc1 0xecc45886478ef6 0x10d432f83ff0cb6 0xc5c1dc80d11146)) (q (w 0x2426215890891bf 0x10940a082fd11c1 0x17bc28e827d11be 0xc5c1dc88d90812) (w 0x3ac1f447818f02 0x237e0ad893491b3 0x18341f080b1078d 0x246e0b081570b9a))) (q (q (w 0xb2429c49358842 0x254629583fd127b 0x2544329495389d6 0x13fc46a495189d6) (w 0x198c06886650a56 0x584476865291ab 0x235433348ed82ca 0x25560ef84a091ab)) (q (w 0x1e0421049578916 0x256e05483d692b3 0x239a4aec31b0689 0x13424afc8ad0972) (w 0x193a4b0c42909d2 0x258e27f84eb0fca 0x259630689070bdd 0x5640b089678b56))))))) (q (q (q (q (q (q (w 0xf842e6896982d2 0x5044b4496b8282 0x25a448885cc92d3 0x195c27f839512d6) (w 0x5640b089649223 0x5744b249698282 0x18324b2c14102ca 0xf4c054881f1132)) (q (w 0x10741c785ab0cae 0x19641c981410f02 0x244606886651222 0xe3c2d589690cad) (w 0x24dc0c84969883a 0x134405680ab01e6 0x12c425681350266 0x14ac27f805f0aa6))) (q (q (w 0x55c46540ab89d6 0x18a432a80ab0c1a 0x25a42e6828d0282 0x16ac4b286531222) (w 0x1e0432b841d071e 0x23544ac80d10cca 0x5043e540ab8cce 0x58432986fb0bde)) (q (w 0xf842e6816b02d2 0x24c3ce40ad8cc6 0xfd402583d30052 0x1e761cd80f387e2) (w 0x173246ac781062e 0x56c0b4860d1256 0x34433284ff0722 0x235432c80ad0282)))) (q (q (q (w 0x2b63c08421083a 0x199a46ac52110d5 0x2b6055865b015a 0x24462e683e112c5) (w 0x195c02f88af0269 0x16ac0ac860d0282 0x3443328911071e 0x22be3c0841d0842)) (q (w 0x2b4457879d0cb1 0x196c3338781062e 0x14b42a940ab8156 0x194c3fa8650815b) (w 0x57408385ef0b9a 0x5043c5815702b2 0x1fd6146870a820f 0x1084326810707e9))) (q (q (w 0x41c1cd884a820f 0x123c29b41078c9a 0xc5c08380aa8a6f 0xdca055c6670f02) (w 0x221a083c4ad068e 0x16ac2f7860d01ce 0x5040b6816502ba 0x24461fe87ce915f)) (q (w 0x1d4624984910ea1 0x4da481c2c91205 0xc6c1e1834501de 0x197448788c30642) (w 0xe3c2d5805f0c52 0x228c4b0895e8637 0x230e45d86628787 0xf1400b80b712b9))))) (q (q (q (q (w 0x1974487831b026a 0xe3c2d5805f0c52 0x12c41e1865e8637 0x142c327431b8636) (w 0x198c253853d0787 0x14f632b80d10cca 0xebc32c83950635 0x199429589590282)) (q (w 0x196c29e865701a2 0x2ac18b8781083a 0xf4c05481348637 0x197c45183b5075f) (w 0x17c18d85530962 0x14ac4ac81410c1a 0x16ac32b80d10cca 0x107432d853d071e))) (q (q (w 0xc6e05583170f02 0x22cc329885505dd 0x504094815902ba 0x14f41e1831a8a7b) (w 0xc6e4ac80d10cca 0x237a42ac0b10269 0x107432b839110f2 0x1832459c3170f02)) (q (w 0x2564459853d121e 0x107432b8347095a 0x196c18d86610f02 0x14f628385528637) (w 0x148432b85091185 0x22da459c0d10cca 0x252432948b7915e 0x147c1fa827d05fa)))) (q (q (q (w 0x197c4518459076a 0x148445985530962 0x196428489590282 0x1e0418d80ab0f3a) (w 0x195c0688665062e 0x22ce49286608637 0x212c208879d0cb5 0x1e0418d83170cae)) (q (w 0x3a41fe83e88637 0x237e41f831a8f03 0x5b430689070b55 0x17bc0a0895111ea) (w 0x195c18d840b121f 0x24ae06886650cb6 0x243c476c14111d9 0xc6c1c283830cc6))) (q (q (w 0x107406886650cce 0x237c33386571256 0x58c47648df8cb6 0x2396472848291db) (w 0xf4a487c52b1249 0xe4c1f3492b818a 0x24a429288c2926f 0xf3c04b83ac9293)) (q (w 0x2566191895187ae 0xc8c4aec45b0891 0x25861c983e892bf 0xf5a4b1c3230891) (w 0x10c44af49698646 0xcdc19a84be92d7 0x130c19d84c092db 0x25c606283d692df)))))) (q (q (q (q (q (w 0x1c8a4b9c39d07a5 0x8cc26249758652 0x25e621888f292ef 0x120a4bdc4310905) (w 0xd2a4bec495069a 0xe61bb83730072 0x68a079c3a101e5 0xc8c1e7434b804e)) (q (w 0x25e4189862a92ff 0x260e0d381a29303 0x203a4c2c4eb0f7d 0xd4c1fb498781fe) (w 0x92a4c5c10b1313 0xcdc225498d84b2 0xd7c456498f88a2 0xf5a4c8c43112f6))) (q (q (w 0xc9418b49938652 0x265e16d8652932b 0x20541fb809b0755 0xeae18a8401069a) (w 0xc4c4ccc82f0839 0x2ac39588c31337 0x100c3e785ee933b 0x267433384eb07f6)) (q (w 0x24d23e7c6650756 0x1964395865b072a 0x13ac48885ef0cce 0x14e249ac6670cb6) (w 0xfec26a83e90542 0x1f3c32d8395126a 0x1994275872b0cb2 0x194439588b30cce)))) (q (q (q (w 0x13564cd80d08543 0x1f3e10d828b0859 0x24d639584d51185 0x10940a088af11f9) (w 0x14ec246896f0412 0x344189882f058a 0x24d420185ef07f6 0x702457c6510542)) (q (w 0x39c09b82af00c6 0x1f3c3298743128e 0x13bc2c587510afe 0x14e4249849109e2) (w 0x198c49084710a76 0x100c2f782c5115e 0x195432e893507f6 0x1cac32c86670c52))) (q (q (w 0xa84068832f0ca2 0x15fe48d84248923 0x196433389810726 0x344189882f0e56) (w 0x1cac26a840d114e 0x34418984910622 0x230c39588b30542 0x241d442a18e56)) (q (w 0xeac46f449186ae 0x1234263458b8636 0x1984256892c898f 0x1d2c470458b8b16) (w 0x265a453c14105b6 0xfec20187650f2a 0x199c33284eb1336 0x1032457c2a10b16))))) (q (q (q (q (w 0x196c1ca899b0afe 0x19943958659115e 0xc4c1c483110cce 0x229c212457f8b16) (w 0x199c26a84030bde 0x15fc06883890542 0x13563a380d08543 0x2cc09a458b8afe)) (q (w 0x16ac2e6860d00be 0x10340b1816102ae 0x193c2c58141083a 0xe2418983110cb2) (w 0xa86150857f01a2 0x23da2bfc9270ca5 0x15fa2c5c5ef0f2a 0x16ac2f7865302a6))) (q (q (w 0x15fc2c588e28aff 0x1c3c32f458b8ca6 0xa2c10d82ec914f 0x14e427884ef0ea2) (w 0x23b42c544ef8a76 0x1cac15088c28b17 0x266c20188ca8543 0x199c3a5814101a2)) (q (w 0x1e1a395c6650cb6 0x1cac329815d02da 0x196432784d50282 0xa8429086650a4a) (w 0x10941c5857e89ab 0x198c06884210806 0x148433285250cb6 0x194416d84d50542)))) (q (q (q (w 0x199a150c2a10a4e 0xa8426a86630b16 0x2c402f891889ab 0x5b430685cd0b56) (w 0x50426a815d02d6 0x14a150c6590542 0x17b4089807b03b2 0xdbc24384c30906)) (q (w 0xe0c1a6849507ee 0x14c4cd80aa80a7 0x148427f88c30842 0xc6a029c6670cca) (w 0x1ee20e83890706 0x148427f80531165 0x1d92029c6670cca 0x14c1fd84030f2a))) (q (q (w 0x199c33284eb0ca6 0xc4c19a895080a7 0x13fc03d88c28157 0x44e33386650a42) (w 0x25621b7c74711bd 0x114c26344d58626 0xbcc28a85350412 0x10340b085cd051a)) (q (w 0x106c46f83110626 0x148427f836f0282 0xfec333866509d6 0x198c25388d486df) (w 0x1994029811306de 0x154a029c6530cce 0x252432d41139252 0x14c33380f300f6))))))))) (q (q (q (q (q (q (q (q (w 0x224c1e7436f8542 0x109406883350226 0x199c3a38663094e 0xa84029811381a2) (w 0x100c43685ee898f 0x131c0a086530cce 0x2bc327458b86de 0x116c24f45ed826a)) (q (w 0x17c2f6472b8622 0x17b62d585cd0c1a 0x10340b1816102ae 0x34418983110b16) (w 0xdbc263814100a6 0x237c200807a80a7 0x22dc3a3436f8636 0x13421b7c05306de))) (q (q (w 0xdbc46144c78322 0x199c33284ff0a42 0x44e150811306df 0x162e07989070cb5) (w 0x162c20683a1075d 0x17bc30685ab00be 0x5040b2815d02da 0x34418883130226)) (q (w 0x14e150805306de 0x37c070808d014d 0x44e1a38374811b 0xa861898463106d) (w 0xc5a1b7c27d05dd 0x101620383af880a 0x2552203c45f106d 0x162e241848b06d6)))) (q (q (q (w 0x15b62b6857b0381 0xf5a2bdc0cb1325 0xac0d1474b8196 0x20da3a8c44b0892) (w 0x1e1e22c88a3076a 0xc5a3cac8e90ea1 0x118c18b486d869a 0x126402481d09127)) (q (w 0x258a24cc4830916 0xee441b48af88be 0x22de22c88a31167 0x12fa465c8330ef5) (w 0x39c15748d5892a 0x238e27d851c91bf 0x147a476c1ad127d 0x3ec1fa48f78532))) (q (q (w 0x9c0d481a291fb 0x1e52226c3d7089a 0x113428f490788b2 0x20da490c3231237) (w 0x1832493c3130676 0xfdc07188871276 0xc6c1c2835d0b56 0x10742108141124e)) (q (w 0x196c03d866300a6 0x12c429e8664910f 0x100418d84070cbe 0x14c32d888707fe) (w 0x14f60d4829c880f 0x101e3328521080d 0x8d2443c26109f5 0xfec03d492983b2))))) (q (q (q (q (w 0x20dc22c843511ca 0xa8418d8315092a 0x19941ca80530a56 0xc5418d48e5880e) (w 0x2394461492d8626 0x101c33285090a56 0xd7c21a84829187 0xc6c03d8459092a)) (q (w 0x3d448a48e5866e 0x233c2238482926b 0x254419b831b1192 0x24b441b840707c6) (w 0xc6e02988c30cb2 0x2084235818d09f5 0xcdc472831b08d7 0x230c32c883712a2))) (q (q (w 0x24b4029840707c6 0x199448784068637 0x19941e1831b0cc2 0xf0e41788d48637) (w 0xf3a203c37b0985 0x197a315c62b066e 0x10c43ca48c391a6 0x18aa46ac65f11a7)) (q (w 0xe9c273462b8742 0x196428688d491cb 0x243e1b2831691ab 0x229e18c831f114d) (w 0x12fc262849711d9 0x22f645e84de91db 0x117c32f84a71135 0x226e029831b01a2)))) (q (q (q (w 0x24ee0b688e10bdd 0x9f44a3c2db11c1 0x25260a080530a3a 0x10fc1a184290911) (w 0x1f42bf495586e6 0x7940f5805b05b6 0x24fc0e3895506ee 0x114c253894909ea)) (q (w 0xc7c2128469067e 0x117c32f862b0cb2 0xcec20e84030bde 0x24fe029831b01a2) (w 0x39400983dd0b0d 0x4d41e48443006a 0x18342e680b110ca 0xe042d5815b02d2))) (q (q (w 0xc7c2f7893f06fa 0x107432c81410806 0x1984328862b084a 0x149429185270cb6) (w 0xcec32f889b0a8e 0x195432e845308be 0xc6c068832f0c52 0x22ba072c4a700a6)) (q (w 0x344461837d8862 0xc6c46a80530636 0x146427488a100a6 0x129c2a9805301ca) (w 0xb6c0a088e087bb 0x100c19a85ef084a 0x9f406880f30df2 0x100c4a385ee8b0f)))))) (q (q (q (q (q (w 0x9f4212841d0282 0x149432d85270ca2 0x3941ee80530a3e 0x16ac02f88c48c53) (w 0x229c1bb86290716 0x149c32885870cb2 0x34428f85250cb6 0x148c3308053094e)) (q (w 0x161e18d80e507ba 0x223a2bfc2db0afd 0x24ea314c14102ca 0x10742d581410806) (w 0x161c1bd8381084a 0x9f41ee85250cb6 0x39602980e50a3e 0x147c27a88ed093d))) (q (q (w 0x198c41784630a32 0x344188892d01ca 0x1072072c0530636 0xc6c06883dd8676) (w 0x10841c586288b0f 0x147c13e8629883a 0x17bc1fd80530b0e 0x196c18d80d107fa)) (q (w 0x143445d458781ca 0x107419d88d30cbe 0x198c2c380f30cb2 0x34407283fb00f6) (w 0x15fa315c0530636 0x18ac29386510c52 0xcec28f827d0716 0xfec03d8663083a)))) (q (q (q (w 0x14c18d80d101ca 0x148c47888ba80a7 0x3cc32c80530cc2 0xfec03d86630b0e) (w 0xc5a029c31b01ca 0x77c0e8407b892a 0x3ce27c851c81cb 0x146218dc3b5062d)) (q (w 0x10141fb457f8676 0x18a641484828b0f 0x137a315c4eb0ec9 0x19761ce865189e6) (w 0x19861d3810907f1 0xf4a3b2c463093d 0x11644694865874a 0x226e04a873e911f))) (q (q (w 0x115a450c3431225 0x117443e48a7817a 0x22be1af883290fb 0xd2a45dc3a711f9) (w 0x230e22483d70356 0xa6e230829b0a3d 0xf1a029c0530cad 0x132415048c5872a)) (q (w 0x20a6414896c91ab 0x259a470c3b9062d 0x5040ae816502da 0x15643298657084a) (w 0x194a476c65b00a6 0x23c6029855912ca 0x23c421083b30c8d 0x12e422c865f086a))))) (q (q (q (q (w 0x199c41786570cb6 0x1cd41c785ab0aaa 0x198c47683890706 0x1082323c0530aae) (w 0x199c28c83b911e2 0x16ac32380530aaa 0x198c476882f071e 0x14c32b865b0aae)) (q (w 0x197e17e851e8c8f 0x9da333c0e91229 0x23b61e987358152 0x5740b6816b0bd9) (w 0x10940a085590ca6 0x24622f6c65700a6 0x1e7432c860d0162 0x5ac30685cd00be))) (q (q (w 0x16ac210814102ba 0x194c417838f07fe 0x14c2ab85590cc6 0x14e2f686570c8e) (w 0x11022d5c2970a3d 0xd8c02a45ed8852 0xd8e218871680ab 0x191e013809702f1)) (q (w 0x194e33c84ad0cdd 0x19fa32bc1b703ed 0x10c4245428d851a 0x1e7629386688cc7) (w 0x7da2b1c5230ac5 0x84c17848f180d2 0x3b4078856891fb 0xa2416382ee8ad3)))) (q (q (q (w 0x82c1068564858f 0x102c20483168417 0x2b2489c41d041b 0x2c31740ad8a0e) (w 0xb242f84919801a 0x53409a492d8816 0x246600389189277 0x183a49fc4b10cdd)) (q (w 0x844463494785ca 0xfdc04d83f09293 0x25660ce844a92ab 0x62203c48d080d) (w 0x6604081b5067e 0x2064bd843112ad 0x6d6317873311c9 0x239612284f509c1))) (q (q (w 0x1d8a462c5091189 0xd1c1f5495781d6 0x3a4209813292c7 0x259e0c9845092cb) (w 0xfd2459c8b30a31 0x11ac41b481b9036 0xf3c32383d688d7 0x1f6e3ed8450932f)) (q (w 0xbba4cdc1bf08f1 0x1d5a4cec5450502 0xb044ce475789d6 0x267e1408276933b) (w 0x243a4d0c09502f9 0x243e1fc83f70766 0x268e273898d09bd 0x139a4d2c3a109cd))))))) (q (q (q (q (q (q (w 0x269e1d084df04b2 0x139a0ebc1d70f8d 0x26a61d089a70496 0x231a4cfc54f133d) (w 0x64c13d49ab843a 0x26be2a2890c935b 0x112422881ab0345 0x26760a8899c9363)) (q (w 0x9e24d9c1550e15 0xcec28f49b58a9e 0x122c0728482936f 0x26e64b4831681cb) (w 0x26ee2ec80c90b95 0x243a4dec2df0c6d 0xc8c18b490f866a 0x21be0c9886e937f))) (q (q (w 0x14724e0c2150b5d 0x15bc2b249c38fa2 0x2436109890c8adf 0xf5a4e2c1990885) (w 0x9f428e49c7866e 0x8c01284509393 0x273622c844a9397 0xbc24d7c155135d)) (q (w 0x13ac36e49cf8422 0x152c2a782b293a3 0x1c462a287108567 0x122a4e9c463097d) (w 0x22a24eac48506c2 0x1a42d349d78aae 0x1742da49d980c2 0x14a4edc9d90c2e)))) (q (q (q (w 0x1a409a49dd8f16 0x23f24f0c0af13bf 0x27962ab89e38592 0x17e2408c34d1021) (w 0x279e342861701ce 0x1a4431180e70c05 0x27ae24b848493d3 0x27b633985110d8d)) (q (w 0xd5c001832b1361 0xc5c32e839f05c2 0x122c4ea89eb1042 0x94c429873f038e) (w 0x137c04e81b30a3a 0xfbc20e465d89c2 0x10924f7c4df117a 0xb6c4e3829d01aa))) (q (q (w 0xc4c19d89ef0676 0x1cfc0e3848b0cba 0x6cc28e825310a6 0x138426f809d0a32) (w 0x1a6403486128cbb 0x2c003859093df 0x2c003863293e3 0x2c2c249f3801a)) (q (w 0xe0408949f5800e 0x27d600689f493ef 0x1c005800d0e9d 0x138448e873693f3) (w 0x27f6218845093f7 0x27fe34f831f0d35 0xea2500c4310895 0x20bc2624a038766))))) (q (q (q (q (w 0xfe44138358940b 0xa4414b8006940f 0x282e27586c29413 0x1032506c4eb0b81) (w 0x1032507c421107e 0x1084508c3110626 0x285624786209427 0x285e1e980290199)) (q (w 0x28661c2838b062d 0x27aa50dc1df13e9 0x3fc1fb4a1d838a 0x204c30d40ff86a6) (w 0x216c20e4a1f8a4a 0x112419a87a29443 0x1092233c4670896 0x117c3ca4a2382da))) (q (q (w 0xc4c417872a944b 0x91448e83168e57 0x1894308861b12fa 0x148429385250c42) (w 0x11642604a278a46 0x28ae22383ce9453 0x2362089c4110225 0xb6c30948d98a66)) (q (w 0x28be285860e945b 0xc5a26bc39509ad 0x116430f4a31871a 0x28d608083f49467) (w 0xeb44a880050659 0x28e6218865c946f 0x674125800901c9 0x13d445c89f51477)))) (q (q (q (w 0x28f621884df09ce 0x112a51fc8e913e9 0x28ec2254a4188c2 0x77c45c89f508ba) (w 0x10c44bd848b0102 0x7a409385e89477 0x1234250885703d6 0x11bc3a84a438a4a)) (q (w 0x291e1e9832a948b 0x27d40e8819d131e 0x291a524c04d0862 0x62c0e28751066e) (w 0x27412380951492 0x23ca524c431000a 0x19161ab83150c8a 0x1832525c431009a))) (q (q (w 0x13dc12540338066 0xd3418b839f09be 0x29242c283271496 0xc5a524c04d0862) (w 0x1914218834d10ba 0x292439982bb064e 0xea215dc04d0862 0x1612322c32b000a)) (q (w 0x1912524c329074a 0x1612525c317069a 0xc4419388ad074e 0x139c48e8a491496) (w 0x10c423f804d0576 0xe9c1a985848577 0x23cc248c491149b 0x27541898323064e)))))) (q (q (q (q (q (w 0x291a527c4310576 0x11ba523c005012a 0x1e24473818b13d6 0x13dc52385850652) (w 0x12141a9839f09be 0x27545278317123a 0x1d42523c4310576 0x290c3088a5185c2)) (q (w 0x12144fa89eb08de 0x10c44ea831710b6 0xca521c6270aaa 0x1174225819d0ed2) (w 0x1494521818b0942 0x137c27b83bd0aaa 0xc025832b073a 0x291c30d83570822))) (q (q (w 0x12144ea8a4f062e 0x189c30b84310576 0x137c27b8a3a8067 0x10c418a891d073a) (w 0x28ee0c68a448577 0x28ec27e824b09c1 0xcac15d8317092a 0xc00481cd039e)) (q (w 0x10c4019848b12f6 0x292415d88f29477 0xaee01984310652 0x1916218864511e5) (w 0x25ec04084b91441 0x239c3228431062a 0xcc2188a3b0576 0x137c27b87888c8b)))) (q (q (q (w 0xc3a51dc315073e 0xf142c683db07be 0x1f42d383810072 0x11bc47981af0726) (w 0xdb41b386230ed6 0x28ec18b835b12fa 0x239c19589cb003e 0x185430c87550ece)) (q (w 0x185c18c84710c3a 0x122c4bd81df0c4e 0x19141f184310066 0x203c02482ba861f) (w 0xcc2458645061e 0x82403e42bb8862 0x12d40fd81f513b6 0x1fbc0e6803f0c1a))) (q (q (w 0xcc24581b70c2e 0x263c0c98339066a 0x23ca019c4310576 0x1f94307403f874e) (w 0x24406e85c707c2 0x23cc39b85550c8e 0x161401f88bd09d2 0x263c30c87670066)) (q (w 0xc4c19183270672 0xce21886270576 0x25ec24581df147d 0x10c418883270922) (w 0xfe01984f509e6 0x27544bd84611435 0xfc18b8a4b11ce 0x13d427984311492))))) (q (q (q (q (w 0xac51e403f8066 0x77c4fa84610896 0x233c019843112f6 0x13d4279831713aa) (w 0x2092015c4310066 0x1d4450e86230ed6 0x28fc29384310316 0x1ccc308860f0a22)) (q (w 0xc8c19386190eaa 0xfc273802b08be 0xae019843109ea 0x197201fc09d0495) (w 0xae01984310056 0x117c048c2e10f29 0x92c45c89d5062e 0xc21884f309ea))) (q (q (w 0x1974019802b0012 0x124215dc0330862 0x122c4ea83170646 0x2474273802b0006) (w 0x28fa187c4310576 0x138427a830f0392 0x10c4019802b0576 0x125422d83168057)) (q (w 0x11bc18880808067 0x7344d841c98066 0xaee01584310006 0x74404e81a10b09) (w 0x13d447284df09c2 0x16140d081d0861f 0x137c270809d048a 0xce427b81c88673)))) (q (q (q (w 0x77c23f89f5061e 0x1c3c21884510356 0x184a0e4c2bb0056 0x114c0e882db0e1a) (w 0x189c2aa84e90e1e 0xc3c19c87690c1e 0xac22882bb031e 0x584091435b8862)) (q (w 0xf9c07583fb0bd2 0x23042e3852707da 0x26c30d86190e92 0x1c842c28a4d074a) (w 0x1da41ad81ef0342 0x23cc1c985550c1e 0x13a427b826104c6 0x63c18783390c4e))) (q (q (w 0xaec015843108a2 0xc3e0e4897b0686 0xea419cc0051361 0xc3c4fa81c5076a) (w 0xac228870f0356 0xc5c1a689970862 0x138448e84fd08be 0x7244bd82bb007e)) (q (w 0x6ac18789f5038e 0xac387843108a2 0x72619c824a807f 0x71c0e4803f09cd) (w 0x6ac18789f5038a 0xac387843108a2 0x63c170824a807f 0x10c401581c88577)))))))) (q (q (q (q (q (q (q (w 0x9fc142856e8393 0x7e413a80370386 0x1f42d3821503ea 0x183c3b489b11396) (w 0x183425481c9053e 0x13f4270823b0576 0x11bc189833b067e 0x11c430e86090c4e)) (q (w 0x1c3c22881ab0326 0x74c0c786230056 0x275425081eb03ca 0x726218803f090a) (w 0x117c18b84f30cb9 0xfc4ea802b0e1e 0x1f6a0e4c1c90862 0x3742e382870166))) (q (q (w 0x11444d88027003a 0x49a06ec6190c1e 0x6842c280410096 0x186c42b85e901ba) (w 0x1da4308839d073e 0x954129825709be 0x13dc2aa8a27048a 0x189c4fa885b123a)) (q (w 0x116422d89eb0066 0x1c3c22881ab0392 0x1214246848b0056 0x247206ec431007e) (w 0x27ac01989f5048e 0xac38784510356 0x374218803f090a 0xc4c27983628393)))) (q (q (q (w 0x94e22f831683a7 0x27426f81d311e6 0xfc4ea802b0e1e 0x2760e480dd0862) (w 0x117c27e818f0941 0x274270891d062e 0xfc24289d50392 0xae218802b0e1e)) (q (w 0x184201fc7550aa5 0x123c4e1409d8a4e 0x7260ae842481bb 0x74e34a83e10ba1) (w 0xc5a12ac33b08dd 0xcec4704257907e 0x9fe212883f0842 0xaee18983150721))) (q (q (w 0xc3e4598837083a 0xce61e783370ef5 0x28ca1adc33d0061 0xdb630787690a1e) (w 0x26321e2c38f13b5 0xe741e984df012a 0xac31243db923a 0x1ee21f0c61f07bf)) (q (w 0x50c475449188ca 0xf3c19b851e8adf 0x1826034866e8b1b 0xee4210460d8c9e) (w 0x89c11689188c3b 0x19162018420845b 0x1ca407386730be2 0xb6c33482ff0266))))) (q (q (q (q (w 0xb7416f860f10c6 0x2a406f470d845a 0x3d42128137067a 0x102c2048673062e) (w 0x173c2f884210806 0xbfc3868149028a 0x218c16d866905f6 0x16b416e82df0c1e)) (q (w 0x1064337422d845a 0x1c8607387628e1b 0x8e23b3c2ff0849 0xab211cc82f1432) (w 0x149c162879581ce 0x9942f8823b0fb7 0x8e41dc83bb0812 0xbdc17d82dd0ece))) (q (q (w 0x63c0c682db0cd2 0xb7c307870d045a 0x8b417f8420845b 0x9962578730845b) (w 0x18ba17bc61d0a39 0x221a05fc0bf0186 0x10402a40c38772 0x1562ac88c68083)) (q (w 0x18aa30ec00d10a5 0x155c2b1462b8aaa 0x1cc620788c48ac7 0x1e023b3c4111105) (w 0x149446647818826 0x1fbe20889328fcb 0xb1a394c4130e51 0x105c4a242c78aaa)))) (q (q (q (w 0x215e293885690a7 0x26aa441c5291309 0x62c24848b98abe 0x21ae2aa886a8923) (w 0x254a45ec5570a69 0x106447c48c18aaa 0x23362ac8538918b 0xfb2463c557118d)) (q (w 0x105c42a440f881e 0x44e2568112882f 0x154a42ac4a31049 0xc03948e18aaa) (w 0x14943c0407180e2 0x1e062ad888280e7 0x2432441c5591291 0x148443548eb8abe))) (q (q (w 0x2276208889c90d7 0x2152462c4a71189 0x157c38e48558a46 0x247427e84e091f3) (w 0x24ce50c841e921b 0x23324a2c2251409 0x129437f49498592 0x1c3c21885888dff)) (q (w 0x254e162862a8b13 0x11ba4c2c35d06ad 0x169a4c6c44b131e 0x1340e849ab82da) (w 0x7424e1c4850906 0x1df44bd804d03b2 0x103e1ca840e9397 0x286e24289d50941)))))) (q (q (q (q (q (w 0x1c005800d0b3d 0x28ce27586d0944f 0x18aa51dc0930199 0x340bf4a3d87fa) (w 0x5e251fc0070016 0xed427d4179801a 0x290e27586f289f7 0x1b0430187ef0dd9)) (q (w 0x1b7a522c6230db6 0x158a523c60707fa 0xe8426f4a4987fa 0x29361d080289497) (w 0x2402527c2c90ac5 0x8542d3490186a6 0x2956315862694a7 0x185a52bc4a50c3d))) (q (q (w 0xac3104a59863e 0x148c52ec62514b7 0x118428f4a5f8a42 0x14842694297852e) (w 0x2986275894889a7 0x17441c987570bcd 0xb8c1e7830f0b9e 0xe2450c86f90bca)) (q (w 0x10642e383350676 0x176420083ff062e 0xc3e41e85d7082a 0x6fc21a848b0bc1) (w 0xc8c1d083ef036e 0xf5c1e980610f9a 0x174c0ad813d0b46 0xb7c21285cd0ba2)))) (q (q (q (w 0x10642e382e505c6 0x176420083ff062e 0xc3c41e85d7082a 0x1f364a485d2861f) (w 0x26ee1e080cb1375 0x1c005800d0b95 0x2c00385a094c7 0x1c0bd4a65801a)) (q (w 0x1c31c4a67801a 0x1b92534c00d0016 0x17f2535c4b3095e 0x4cc3948a6d81ce) (w 0x29c622c875094df 0xaba539c05d03f1 0x14b43db4a758a62 0x29b607a8a6c8f6f))) (q (q (w 0x1a3a419c8330051 0x1ba2294c52d0a52 0x2bc2ec4a778a1e 0x143c2214a79817a) (w 0x142c13b44438332 0x6fc33c4a7b8482 0x2a41e94a7d8cd2 0x2a0628587f694ff)) (q (w 0x2a0e07580f50bd1 0x104e20884130c2d 0x19c2542c0e90be5 0x2a1e53c85cf0162) (w 0x163a007c00b001d 0x163e005800d000e 0x9924f8c00d13e1 0xcdc37c4a8980ba))))) (q (q (q (q (w 0x2a3619a86f89517 0x216c37c84470671 0xfd44138a8b062e 0x10641bc4a8f8742) (w 0x2a4e05e82789523 0xf4a2b7c0e70add 0x84c1764a959342 0xa040a582ee952f)) (q (w 0xab401d81c09533 0x1a40fc41c18556 0x17409a4a9b896a 0x2a7e22c851e953b) (w 0x2a8628585110da1 0x2a8e28e827f0a3d 0x1bec3514aa582b2 0x12bc35f46fb9016))) (q (q (w 0x24125480b896a 0x2aa604a83d2954f 0x2aae18f84b106ed 0xfaa556c1590849) (w 0x17430c4aaf8a66 0x2ace1a9848a9563 0x540e081810335 0x60640182410fee)) (q (w 0x149c3688a330f85 0x2a8421886ca8383 0x128c4eb47c38a1e 0x249649286b88fef) (w 0x1582519c79f0aa5 0x82402a456181e2 0x108423f81410f4a 0x1b1c20180e307ee)))) (q (q (q (w 0xb0c29382af01ea 0x12944eb47a5836e 0x2ade20183f6956b 0x1d8255cc7d30da1) (w 0x290255dc27d0a3a 0x2af62188a41833a 0xb0c55fc55905dd 0x15642938a329583)) (q (w 0x19c454c85d89467 0x1b1c55b85fa9587 0xabc07180f501ce 0xb0c29384e10902) (w 0x1b340db86190d36 0x1e9446f85fa956f 0x149c3658ab50d9e 0x1e9636681b70586))) (q (q (w 0x263441780330985 0x10c410181ff0896 0x13dc3aa86cd0f4a 0x186434d818d09ea) (w 0x10c455e890c8f4b 0x2ad4519869a956b 0x1d540e287a50c7a 0x18f23d2c6cd156e)) (q (w 0x143c27a86cb157a 0x19c455b87a50e5a 0x19c455c86cd038a 0x6dc34d82c30a4e) (w 0x28a40ef87b8838b 0x1e9621e86cf0f06 0x2492519c38f0985 0x1a6c3aa85590a4e))))))) (q (q (q (q (q (q (w 0x11dc0ff87a4924b 0x10cc492854d0e5a 0x6dc29384e10852 0x11de34381c508e2) (w 0x1e94110821f0c79 0xfec46647a58d9e 0x1a1c49281c4956b 0x1d542ac88a8924b)) (q (w 0x1b2c29b87a4956f 0x2494396850f09ea 0x149c338847709d2 0x11c434d82c30ab2) (w 0x6dc55c8687038a 0x1a6c16185270ce2 0x1f4427041c58d0e 0x149c3be8431091a))) (q (q (w 0x2ada23bc2c30ab2 0x1b3434d84770f3e 0x121427487ec88ef 0x11dc39687c30cba) (w 0xb0c2ac85270ce2 0x166223bc6cd0d36 0x70400a81910ad2 0x1aac21c8803055a)) (q (w 0x2a8416185270c76 0x1b4c3b086d10482 0x6020e0c6710d36 0xec2b385770afa) (w 0xaac1568015016a 0x1aac12082751006 0x1b4416185270c76 0x6063cf843d1542)))) (q (q (q (w 0x9d624a834d090d 0x147c3c184a70d71 0x10f40e0818104fa 0xfc338869b0f3e) (w 0x186434d85590a4e 0x7bc23b86711542 0x60625686b8807f 0x109421084091431)) (q (w 0x1b2c2878ab68383 0x6060c0869b0ce2 0x17ea21cc1410849 0x5340a385b70382) (w 0x186456084778282 0x2a7c06e86ce890b 0x9f416185590a4e 0x1a6c0c084850ec2))) (q (q (w 0xfe34381c5007e 0x376273891d0751 0x26b20c0c2831581 0x11cc1f541c58152) (w 0xb9401f44738a76 0x1216498882e807f 0x100c29bc1650841 0x1e9607385fb0f3f)) (q (w 0x17ea3e8c5270559 0x1e9436347ed8f2a 0xa4428e47a581ea 0xb14524480389ea) (w 0xfe16e803e924b 0x219c07a86450d8d 0x26b650c842490cf 0x292616185591585))))) (q (q (q (q (w 0x149c52481610fd9 0x1a6c161803f0476 0xbba524c6870c32 0x219c30c4ab784d6) (w 0xfc11d85270fda 0x1a1c30c869b0586 0xfe16e82e51492 0x10823f6c55d0fe5)) (q (w 0xe3c213486782c2 0x1e5616087949493 0x281255cc7d70d35 0x55c2104ac388c6) (w 0x2b1e1098054958b 0x9be0fa826f0555 0xb0c564c55906dd 0x1e0c4988a049597))) (q (q (w 0xb9a566c6cb0d9e 0x12d435c4acf807e 0xccc21d4ad18cb2 0x147a199c441088a) (w 0x10ee1a6831708be 0x9be161852704dd 0x56c220c38f0849 0x84c10886cf0b6e)) (q (w 0x2b3c32c842d15a7 0x1d84343803f0d36 0x2b5e1b5831695ab 0x9f41408aa50bb1) (w 0x2b3c56a8ad3085a 0xfc32c86710d36 0x9b409b4aa58d0e 0x1a435c426d83f6)))) (q (q (q (w 0x15860768560959f 0x13cc4ea8a25062d 0x143c3e186cb0cba 0x28962b085648f87) (w 0x1092569caa11151 0x15544544ad582ca 0x2b44369872d0eaa 0x19c256cc687007e)) (q (w 0x149c1588acf04da 0x9b63aa86190f4a 0x16642cd81770665 0x8241078acd0ad6) (w 0x132431d86c903f2 0x65411f420f8a26 0x6f60dc81bd032e 0x83c2db838f1445))) (q (q (w 0x154c2ab86cf037a 0x18ec36486ab047a 0x6fc0dc85270ce2 0x6f43d287d0837b) (w 0x13cc19f8256837b 0xa6428e88f701be 0x59409b80a9150e 0x1e940de82c50bf6)) (q (w 0x2b4456c826d0c32 0xfc32c8687154a 0x83e3e18670837b 0x83c56787550379) (w 0x9b40db81bf0d9a 0x2b4430c865915b2 0x6f6343803f154a 0x186429387a50561)))))) (q (q (q (q (q (w 0x83e36886710482 0x134a11ec55515a5 0x1d5411e423f8852 0x18643d282ac847b) (w 0x28405188e284db 0x2a4543829901b6 0xa8c2fd813702ca 0x1864293826d058a)) (q (w 0x2b3c33886d10482 0x83c338823d0da6 0x83e32c861915a2 0x17ec11ec2c50f6d) (w 0x83c3a4879f0f4a 0x1a1c30c81bd0da2 0xb7c552803f0ce2 0x56c524403f954a))) (q (q (w 0x83e1c78938837b 0x1472136ca870c31 0x5ac21042a38532 0xcce0ae84208563) (w 0x134e0ec81e5090d 0x130c262849b1125 0x15ae1c38a308937 0x166e118822b0c79)) (q (w 0x1312343c4ff0da1 0x130a1c6c45b071a 0x5a4212407b80f6 0x1e9620189388e93) (w 0x147a3e1c0690e51 0x58c212436f86de 0x224e0b484208fa3 0x1024471c82f0849)))) (q (q (q (w 0x28c614182ee9273 0x2a9637784ad0d85 0x2b3629185250db1 0x1b72567c2830be1) (w 0x142437b4ad18a42 0x160c1214ad38a06 0x1fce10887f28b07 0x1f7256cc05d10a5)) (q (w 0xc241e54adb84fa 0x2242c14add860a 0x214c33c417582ea 0x188c0158a568b07) (w 0x1494568478d8f1a 0x148c29086ee94af 0x2b4616485f88ddf 0x1e3a383c31f0e0d))) (q (q (w 0x233256fc7910056 0x137432e4ae189d2 0x144447f44dd89b6 0x7a40f08a2891ff) (w 0x14c4f7813495c7 0x128c3604ae58c26 0x12cc35e4ae7895a 0x11842274ae9896a)) (q (w 0x1444286867688c3 0x1826304860e95d7 0xa363ef828d0b9d 0x1f7e3ef880d0ba5) (w 0xf0454380b30b8d 0x2bb60e389ea901b 0x16c2533c00b14cd 0x1fc256cc66b15b2))))) (q (q (q (q (w 0x8c430e47f18966 0xa0c38e422b8456 0x1dc6108877095df 0x2bc625a84a90d81) (w 0x2bce2e182830b59 0x16c257ac353090d 0x188257bc69900c2 0xb243014af9913a)) (q (w 0x180c07486da95f7 0xf5619683d495fb 0x1eba57fc5210da1 0x22743004b018506) (w 0x183c51886269607 0x2c164ed88529463 0x16a2583c31f1389 0x297430f4b0981ce))) (q (q (w 0x1aec07585f89617 0x17c42828606961b 0x27bc394869c961f 0x19ca588c6810c26) (w 0x2bea363c6c7017a 0x3a38ec2ef0e3a 0x1872007c007001a 0xb243034b1384b2)) (q (w 0xc002810e962b 0x2c662938690962f 0x1bc258dc0f50cd1 0x9a454d47e18fc2) (w 0x2a6e0cc8a9a84d3 0x169258ec45d0989 0x15745774b1f8582 0x2c860a3896495df)))) (q (q (w 0x1a1e56986870da5 0xf8245ec48f1179 0x14721f0c50f0a16 0x2c8e1498ad389ea) (w 0x362592c5230dd9 0x14443834b278776 0x2ca629286da8e0f 0x2cae35f848f0d81)) (q (w 0x181a167c2cf0c79 0xa0c3624acf959e 0x143c3384b2d8cde 0x1652575caeb0d96) (w 0x2cbe0058007001a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,810742502202146832),(12,70427603630808318149271692),(20,14430126215),(21,1094503917570736158),(25,8892398125847945208020),(28,6693467548053696636604553487810630),(31,14362820694),(32,111611974123661),(41,11677712430),(42,35738087718944),(56,95668115996815),(57,50033282244637),(61,8892389106002628772016),(63,900821639964467334),(64,8966198612941531087050),(70,64079857652130375701569672),(72,1121523866068074683),(78,102265185591326),(85,1089990971021205705),(86,4722884457306845331515),(95,716156463526002742),(97,134706416558269),(104,133604085973038),(110,8966135553199758000274),(114,8670987639222433071242),(121,136903493353653),(127,1058466873409249419),(131,3948026620171965292614),(137,481935193277063182),(186,282270278373146871828672757766),(187,194621209395299),(188,6641602578041531351174),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,544971292999606304),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,194620672491619),(205,10847144907794660253702),(209,95668787273862),(217,16712106153),(218,73450582456301171074187318),(222,132505916399761),(224,10738704529),(225,10994736881380184383498),(226,752184158818066482),(228,13960224927),(229,1062978718233223343),(232,837765199746654346),(233,9150422813659485626426),(235,16616688737389691836617105506075492358),(261,117269494144196338226946082),(262,14832697501),(263,132505916383377),(277,1085466478256726161),(278,12953460790),(284,7822360836893427728552),(286,517946396431851546),(287,1022381994384711730),(289,11289920815357093109778),(293,102266662445202),(297,1121524415823773900),(298,1117024664621293736),(299,14228717728),(303,121508719665298),(306,481917598943272974),(308,35968457975834282608156703),(310,963857191877132311),(311,294662977208302379928343928874),(314,1085496717511073962),(319,16443580576),(326,136349642924089),(331,136904701386921),(333,136904701190297),(336,136905439977673),(337,136905573802137),(344,14765531289),(345,4280162597888548659282),(349,131955691233424),(355,66524815990816),(359,64684505060910222651138134),(379,136903493353632),(391,121506236194840),(397,134704336044232),(409,14765531295),(412,128108541436114),(418,2028466290842674116885172300431366),(421,95668787273879),(429,941344690761965702),(433,74962367014719950362837190),(438,1085495613905100830),(439,9187523454194013405216),(446,9187573052624927908041),(454,1085494517279621265),(460,12470512453668838203410),(469,1090000317138518221),(471,995415927863967901),(481,1085496718383546573),(482,1085482419764977679),(490,8486470663288422318214),(493,1094498968695120058),(494,15638167753),(495,1058472916629209118),(496,1058432781837066270),(514,121510733349021),(515,132502963200081),(519,4501523517975896342554),(521,10603978843),(523,391830761847857166),(534,35738087784496),(535,1121502420356202632),(537,15705358563),(538,16242229475),(539,16242262243),(540,1703969),(541,75264303281177234289287352),(544,16174547089),(545,4058752127206894788655),(550,70126220951342272520593582),(555,409860003831472150),(560,1121523314097201318),(563,1085494518957547689),(565,9187568551774012473544),(566,9150670557827942711496),(569,2596450518979233524010708894048282),(571,963817603619627039),(578,1121529914053157073),(584,1121528814071316649),(588,71032730754029767500349595),(589,9187564032779745624237),(591,1085496168627699916),(611,876498424405501562999670620242),(617,129206173704365),(618,1089998118048161993),(619,36876591447815424607707186),(622,1121529913650340019),(631,174244845044907579977580214873232549314594),(637,134706416476340),(660,128655343706227),(667,14765531293),(670,864792845361668248),(688,117570471193471488694116358),(689,62129588371516),(690,14315123789751604543522),(691,14942159955973048975366),(692,123615100291544634567647238),(693,132505379938449),(694,2150183021712667094620374800023562),(695,3468253628474060939289),(696,3318091),(697,990912324880752787),(700,3318099),(701,127008022716551),(703,136905573933257),(704,3186995),(705,8633553655887474974734),(706,711649014735487006),(707,986399382491603098),(708,8966176093294126874824),(709,1080993118353596618),(710,1121514518809747640),(711,1035926881885814886),(712,1089951383434608754),(713,12507189738243388162054),(714,1080944184179867760),(717,8892294512816187121750),(718,702641815480746012),(719,1116972981198831736),(720,1053922586415644778),(724,391843406298734618),(725,136904768495785),(741,684627416971264024),(758,8375353294700285845542),(772,86865042857999),(773,391845605254864921),(774,95661135749135),(782,98968060395688),(788,71032730740478282392567900),(789,66528171753532),(791,80273610948662),(793,837749804301860922),(795,12885680192),(796,80273610948686),(798,963869287847886934),(801,4243165518152532975642),(802,14698152093),(803,116009685147786),(805,14698561741),(806,119858445148206),(808,1121529913046376658),(809,15704383542),(811,770176012641493006),(814,1121530463943221474),(815,136904768495777),(816,1094495119531794579),(817,1094503917571096746),(819,3357663223379967320081),(835,136355683942519),(867,981902372550991895),(887,16242262139),(892,133605361377478),(893,8855301942176215605295),(894,15435964527),(895,544997684231815238),(896,131956831797359),(897,4058499894839557218321),(898,4722659247634904252433),(899,33249260510082084012220463),(900,3468397745861227175958),(901,4169392038360845123601),(902,6375784479),(903,1094503917638443206),(904,4464539943539661078553),(905,8486484160886587252763),(906,950357939344203914),(907,9150666051479267770566),(908,4058747597217511890986),(909,9039999100585275711690),(910,72541305137525238052282400),(911,8855139778499468304443),(912,481917598876033053),(913,118210788794503),(914,128657491705979),(915,136354878636151),(916,409860003831472142),(917,132506856513737),(918,16644751479),(919,16644882551),(920,517963990832963606),(921,1094477525801844870),(922,680108418677530674),(923,136355885252793),(924,118211527385238),(925,36574359983911165934223398),(926,3468235601431167705102),(927,102266997989522),(928,576496490391207968),(929,12952387614),(930,7932820615056929751176),(931,16174882976),(932,13959897233),(933,118210788843655),(934,119859250683962),(935,864771402066083904),(936,1044962122310992040),(937,14631485535),(938,14362591327),(939,4464630032027164827703),(940,16643973198),(941,105561102934080),(942,117660630048832),(943,117658348347422),(944,1117010368217661497),(945,481917598876016666),(946,9187564044874373759177),(947,3948017612972643049501),(948,136350046019614),(949,131951999442974),(950,105560700477504),(951,131954281144384),(952,4058639516323945988113),(953,10670784566),(954,120410952876179),(955,1117025761380720704),(956,136352327721024),(957,126458267320520),(958,1094504467595583658),(959,16644571265),(960,544998784414605404),(961,9187528005075795230806),(962,131951596937240),(963,1121529364297343187),(964,71637378225854510466957447),(965,95668115595310),(966,1094506661450473502),(967,126454441304094),(968,128653464559646),(969,8929061886975671803965),(970,4501298320399858393117),(971,1053928081825734717),(972,105560565874735),(973,136350046027871),(974,12483256374),(975,14698422429),(976,8929278060856559296542),(977,132505111175335),(978,120410483171473),(979,8486340030308973068315),(980,131957100232815),(981,1085489020191482032),(982,129206173802669),(983,35737886261277),(984,4501487472134567878682),(985,4501487471584006610970),(986,33249260316405307319509009),(987,517946946456313882),(988,1085496168627437740),(989,7084382987553988771984),(990,1035947767102824487),(991,4722915985803443003484),(992,986406530055766216),(993,3357663238224448061471),(994,136355885252797),(995,2028404384168011861222355525255174),(996,9150639008432972570679),(997,576496489652813853),(998,58034047701203540477452312),(999,544997681681358889),(1000,13959930001),(1001,4501523500931586908202),(1002,36573806500493921026777110),(1003,614082944101024231350946201632),(1004,427877702687981600),(1005,32438948716573),(1006,797207507151290400),(1007,1116998270905163831),(1008,9150639005139001606187),(1009,9187559539076595622088),(1010,50031738896413),(1011,4058747597217444741134),(1012,4722915985802033324061),(1013,129207784136843),(1014,544971292731113504),(1015,481935193209561117),(1016,463901001410535438),(1017,38690090632498186805313553),(1018,36574175435380891769315345),(1019,531486885618106427),(1020,7084261359569871495198),(1021,36876591447815424003498039),(1022,4169459582458711384078),(1023,4353683833214512390169),(1024,4464643520833666670617),(1025,136905506693301),(1026,990912328639144083),(1027,851250702679670816),(1028,1080959577744744497),(1029,15704383535),(1030,711652309847171095),(1031,1094495120404332698),(1032,129207314784410),(1033,14832853192),(1034,129207314825421),(1035,864776894657568827),(1036,38690090871222506590363704),(1037,990912328974876819),(1038,16712007797),(1039,14765252759),(1040,1121530463741853896),(1041,120960239001757),(1042,549504033309442142),(1043,120410617782426),(1044,72845197119185741794934876),(1045,136354072559711),(1046,118211795484822),(1047,16174973137),(1048,128107333427404),(1049,995413728840712327),(1050,8154429270512010625174),(1051,136905439903956),(1052,14630510646),(1053,14698545352),(1054,119856968753176),(1055,1679520),(1056,4169459582458442948622),(1057,1103452285637984316),(1058,9187523454197838872636),(1059,128657222615135),(1060,117657408626704),(1061,117659421892654),(1062,131955757547615),(1063,4353895502396998934550),(1064,427877702486589472),(1065,391843406298734606),(1066,64878770217054),(1067,576520132038713373),(1068,133605361377430),(1069,133605831188693),(1070,1094498968963555482),(1071,120410617389210),(1072,648548036309671951),(1073,783705503623798799),(1074,133605092409491),(1075,14765236377),(1076,355801414938869777),(1077,66528171901022),(1078,1058466323184050376),(1079,127007620407335),(1080,1099011915513651410),(1081,3209999198797743497241),(1082,1053963273782313164),(1083,544971293066723360),(1084,16107872413),(1085,130307833176236),(1086,1085497268072095913),(1087,62129588420682),(1088,1121528813870252208),(1089,292766414526480401),(1090,1085496168627806416),(1091,134706416484541),(1092,3468253615829677219862),(1093,7933050323380293140618),(1094,5756068777307792465944),(1095,9187573055923731357870),(1096,4722915988552020713566),(1097,14765203601),(1098,4722915982504236924983),(1099,1121528814205984976),(1100,3468343687822224572433),(1101,102266997989527),(1102,576525630670856271),(1103,3357573150837261385745),(1104,914282407577477202),(1105,136905574195431),(1106,36876185524866912287866959),(1107,3357699267022003896351),(1108,576525630872207419),(1109,136904768659667),(1110,1062978719844090060),(1111,121510196502728),(1112,1121530463809020113),(1113,136905439903965),(1114,576525630872207451),(1115,1121529364297343197),(1116,508942495980453905),(1117,1094495670428213395),(1118,549502933797789788),(1119,8375353294700285845574),(1120,544998782937866269),(1121,8523413693780387545255),(1122,508950193568473105),(1123,508942495980584992),(1124,1941709),(1125,1035949424760160456),(1126,549502932388159548),(1127,1679563),(1128,4501415417289309044767),(1129,9187573052624995147950),(1130,136905372541043),(1131,14228742344),(1132,3468402267056396263453),(1133,15906537672),(1134,36875705900513246224801823),(1135,4501275802401184669725),(1136,549505682912428126),(1137,16174973088),(1138,1121529913046163637),(1139,1044962122311319752),(1140,136904701657257),(1141,4169256924873861890073),(1142,7933045772491799584818),(1143,1058466873409683661),(1144,4058639506978097152031),(1145,1117026313418997970),(1146,13758898335),(1147,136904768495769),(1148,508942495779250208),(1149,9187573055373639852232),(1150,4722875425365692899360),(1151,391843957598208031),(1152,1058466323049701515),(1153,544971291187453977),(1154,136905574023361),(1155,1121528813870399662),(1156,292188609947429304022713688143),(1157,3468402267055859392541),(1158,1117026313418735794),(1159,986403230916862106),(1160,4722888963654446178333),(1161,13960282269),(1162,355801964828901393),(1163,4722915982503632887863),(1164,98967590600758),(1165,75264192600716640523960494),(1166,133605831123122),(1167,508965588342366287),(1168,75264192600716640523985070),(1169,990912328639324365),(1170,508965587872342045),(1171,136905439715529),(1172,7084346957107501006992),(1173,118211594150041),(1174,995408221953302582),(1175,103916332540050),(1176,1121529914053157077),(1177,120960507445393),(1178,3357663238223441420305),(1179,7785075489943191248970),(1180,132505983516829),(1181,3468280636877081550862),(1182,4722915985802033373213),(1183,7449927734),(1184,4722915988552020639799),(1185,9187564044875917402320),(1186,1085495067773624465),(1187,11744493598),(1188,549502932388159517),(1189,133605361377485),(1190,8375371313497647243346),(1191,1085495067505336481),(1192,1089990971021230278),(1193,544998783004925981),(1194,120960977551507),(1195,481935191867514909),(1196,1044962122311000233),(1197,14430027799),(1198,1085494518957547718),(1199,1085494518957662409),(1200,7785075489943191248922),(1201,36876185524866912287842330),(1202,409845160357371918),(1203,127008761233447),(1204,127008023060630),(1205,8966203116541158547657),(1206,132506990485703),(1207,132506990485680),(1208,118210788843673),(1209,133605092925590),(1210,127008022667399),(1211,1085495067505336465),(1212,9150679564477508780242),(1213,1094504467595583690),(1214,1085496717980950733),(1215,127008023134409),(1216,74962366992199751793229870),(1217,97318457368710),(1218,119860794843274),(1219,8966104026352293486731),(1220,1058466873409224843),(1221,1058466873409495179),(1222,9150666051479267508390),(1223,127008761258150),(1224,8966180598543021744346),(1225,127008022642823),(1226,968390481809039495),(1227,118210788909194),(1228,16175038676),(1229,36876296263881447094837295),(1230,3505174140419878133785),(1231,3505174138220519301142),(1232,98416425255046),(1233,1094498968359354514),(1234,1094498968963571890),(1235,1094498968963571893),(1236,8966135553749580988562),(1237,869283249371987984),(1238,14228390033),(1239,3505174138220385083409),(1240,1040455772025503878),(1241,4169392038360845066257),(1242,427872754617073686),(1243,136903225057464),(1244,1040449725651320982),(1245,7932816107608877383704),(1246,10671087680),(1247,1040449725651321031),(1248,6862837375892594237487),(1249,8707921672960638042284),(1250,35667370430758767548620847),(1251,128107534688406),(1252,16712106041),(1253,73450951463264431780536494),(1254,1121528813870399654),(1255,4722659249833927507985),(1256,1089990964712218714),(1257,1121528814205796553),(1258,129207784546474),(1259,531486885819433019),(1260,711647911263723535),(1261,86871082655759),(1262,11678236718),(1263,3468343696068628963350),(1264,28412671594231251891118105),(1265,4722875425364820361245),(1266,508942495175147549),(1267,837756402579128347),(1268,8855274911783164182555),(1269,1085496717980573866),(1270,119861129699418),(1271,864777994169081871),(1272,1089970077414260850),(1273,837768498281513018),(1274,810742502202261534),(1275,279807698286561964601404170254),(1276,864790096045736000),(1277,1117026313418776754),(1278,1094503917571063974),(1279,8486466149785069477952),(1280,1094503917638443174),(1281,995415378779332754),(1282,132506722140336),(1283,1053962723422060682),(1284,1121502422503882887),(1285,133049028091982),(1286,1089950282781990928),(1287,119860995817628),(1288,121510666248348),(1289,119860257620124),(1290,1053929181807484958),(1291,968389379210018962),(1292,14228791441),(1293,1080993118353195178),(1294,1085496717980590253),(1295,995405479415865374),(1296,133605831123152),(1297,13960224913),(1298,16616688732437931716369072554770653190),(1299,1116991675178483832),(1300,1121528814205984944),(1301,1049465722005807314),(1302,102814940921886),(1303,86869405491230),(1304,74959230563730791508213790),(1305,132506990280849),(1306,990912328639144093),(1307,73148498570861901959028936),(1308,1121530463943221479),(1309,711653963477475462),(1310,544998782937825309),(1311,124806650757288),(1312,1121523315976298665),(1313,1090003059340124272),(1314,8855491117550761377904),(1315,1117012564825276509),(1316,132505916407953),(1317,1099011914909573335),(1318,133605361377415),(1319,508965587939500061),(1320,1044962122311098536),(1321,5829819707764255350814),(1322,9150296692529155244062),(1323,16242131067),(1324,711625371812421662),(1325,1094501713648107550),(1326,1040418382992457758),(1327,127004197216286),(1328,4501550552768135569437),(1329,810742502202212376),(1330,1053941280395296874),(1331,98967590625448),(1332,98967590600782),(1333,128658296397871),(1334,981870484633411611),(1335,65892212976519090115174414),(1336,9187564043226314031272),(1337,4058499894839288782865),(1338,481918149437243418),(1339,1089997561647743031),(1340,963853886832238615),(1341,517946396499173398),(1342,1053944571010342955),(1343,14430126103),(1344,517946396499173414),(1345,711654509138894875),(1346,6862891406993494630427),(1347,117657944973335),(1348,3947868970543292342289),(1349,1094502817254269129),(1350,1094495120404390089),(1351,1094502817254269082),(1352,4058639521273291726862),(1353,4353823445353052291103),(1354,968389380619190406),(1355,4722875425365692973103),(1356,4722659249834464370713),(1357,3800385093794521276447),(1358,3468199572634148716561),(1359,136905372786872),(1360,133055269232695),(1361,16711614624),(1362,133056611369071),(1363,102266662445195),(1364,118211594313875),(1365,3800452665383265624078),(1366,13959946393),(1367,3468402267055859392538),(1368,7895918079570966880271),(1369,1058470171944239243),(1370,995362595643334716),(1371,38690016845524641283047447),(1372,74961296887332059491041312),(1373,1098995969708179513),(1374,9187573052624927580329),(1375,35738154893344),(1376,35738087784480),(1377,1121528812595126448),(1378,14765252765),(1379,508942495980576800),(1380,101709188136992),(1381,101709188128800),(1382,15705260155),(1383,1116978473857392668),(1384,85767141990461),(1385,136905506619573),(1386,13960224925),(1387,130306960687304),(1388,58033752395643783844462623),(1389,833263246433067040),(1390,531476438915244054),(1391,133601266884638),(1392,1103448985089613884),(1393,1121528813870096557),(1394,58034859520060273776132118),(1395,16107036779),(1396,15435948079),(1397,15436791927),(1398,1085496717980688557),(1399,4464621008333423632416),(1400,16107036719),(1401,1116971876787626000),(1402,1062978719373934731),(1403,864770297587687439),(1404,70727990195108728535638046),(1405,1080949679992610877),(1406,8855419025868774957083),(1407,133055269265494),(1408,544971292730982429),(1409,70727916408132433697431580),(1410,47757882928914488057135135),(1411,292187098568775833105761493039),(1412,3209999211442194341917),(1413,711631420401696798),(1414,981870485908709403),(1415,136349911801884),(1416,65893541556477990894166048),(1417,134702188298408),(1418,1116978477548445757),(1419,981886983952621703),(1420,131953878589552),(1421,837719562094108699),(1422,1085494517749383337),(1423,5756032705081943482384),(1424,409863302299230222),(1425,136905506594969),(1426,131957099815024),(1427,8154420235271450837128),(1428,131956026073200),(1429,131957099700302),(1430,136344676868153),(1431,1080962878159519856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a26bc24109ad 0x13d428d4b318ef2 0x2cce29686808a37 0x6bc59ac1d914cd) (w 0x342858590966f 0x164648c80070016 0x19da48cca2f0c49 0x19f2517c50b0a0e)) (q (w 0x231253bca2f14ee 0x1cbc2a94b39868e 0x2cf61148a3e9677 0x2cfe36f85050ce5) (w 0x2d0631085310c21 0x188a4c6c1a31319 0x25942fc4a5394a6 0x187406e4b438c2e))) (q (q (w 0x181c390862681bb 0x149c34747218d2a 0x2d1e0738914968b 0x18425a4c5230c41) (w 0x18425a5c68500d2 0x27043484b4d84ca 0x1b0410a85b49383 0x1d36293874c969f)) (q (w 0xf843074b518aa6 0x17cc4b2868896a7 0x188c4f4891496ab 0x149c4f94b578b7e) (w 0x149c290869293e7 0x19a4282869496b3 0x2d7629285b896b7 0x170a5afc5250dad)))) (q (q (q (w 0x50422b4a899512 0x176c29985d096c3 0x19ec28286f496c7 0x173c28785de96cb) (w 0x19cc299866896cf 0x3451f80dc96d3 0x3764f38130801b 0x16ba297c52f12c5)) (q (w 0x140c2fd496380ba 0x1842dc49e78c0e 0x1b6c2dc88410d76 0xeec052484195e2) (w 0x2d12052c11f024a 0x115c35d411f8a46 0x372092c9df0d0a 0x85413240dd93be))) (q (q (w 0x7ac1ab8488968b 0x17e2028c1dd00a2 0x140437444898ec6 0x1c843784b6b89fe) (w 0x1bac28386f68e43 0x73c2454b6b96d6 0x1c0e38185c2839f 0x1e005800702f1)) (q (w 0x1a45a580f50d75 0x8bc22e87b88017 0xb6418141798316 0x222422b85fc85b3) (w 0x2dbe2b186da96db 0x1bea5b8c39311b1 0x3144dd46fb83de 0x2aae20a8aaa9377))))) (q (q (q (q (w 0x2a4a083c411020d 0x12c43834a938a22 0x2b0e1898ac28e0f 0x702137c54d04dd) (w 0x12d43b8415f82be 0x273e0a689ce8ee3 0x2c1a54ec14d1539 0x14ac26b4b078962)) (q (w 0x2dce25a81f689af 0x20924efc41913bd 0x148c2394b75895a 0x2096290882488e7) (w 0x14ba277c55f09dd 0x15743f9452f8822 0x1fce2868b068abb 0x2dd226bc51109ad))) (q (q (w 0x210c4104b078a46 0x299e0ef8a6696eb 0x186a52cca590c3d 0xc7c342495792ae) (w 0x14b42e84b778d1a 0xb1451e4b798bca 0x1a241fe85f2947b 0x16e40a485da96f7)) (q (w 0x5242d24b7d8c36 0x223644685c696ff 0x2e0631181430c05 0x2dfe446814316fd) (w 0x158a5c1c3811555 0x1845c14b8596f6 0x16bc3468685170f 0x2b7656e86aa9713)))) (q (q (q (w 0x1bf437384b10d81 0x3825c5c5530dfb 0x188a1adc42506b6 0x1742de489f913e) (w 0x2e3e5c085e2971b 0x10924adc31912b5 0x1dea5c8ca13151a 0x5b45ab4b938742)) (q (w 0xfc25abc14102ba 0x294c5a64b958742 0x17a2529c9db0c42 0x255e308862112ae) (w 0xc5a416c82d1431 0x20fc4df4b4d92fe 0xe4c3bd4b9787ae 0x2e6e25686bc9733))) (q (q (w 0x22342f4814f0b4d 0x14b4348488d96fe 0x168c5a385c496ff 0x29b430d4b9d8b8e) (w 0x3ac2974b9f9506 0x2d5e0b28b569743 0x1aea50dc17b1435 0x2aca5d1c6850e12)) (q (w 0x14cc36d4ab3839a 0x5f44864ba58d22 0x1a125d3c17f0312 0x1a625d4c68d0962) (w 0x2e6c37249ff93fe 0x2dde2938b769737 0x2e6c25584b10d7d 0x26404d84e69737)))))) (q (q (q (q (q (w 0x2eae2938b4a8137 0x169a5d6c99908d5 0x1aea5d7c6231172 0x104e209861b0832) (w 0xa41eb839b1329 0x187c20c86bc932b 0x2ece0a585d69763 0x2ed631184190d81)) (q (w 0x2ede2e384190bad 0x1af2428c80910a1 0x1b025dcc6d70822 0x16e25ddc6db0822) (w 0x10444e84bbd8822 0x25242f949d19416 0xb0c4664bbf8a96 0x161420c86389783))) (q (q (w 0x2efe5e08bbe8b0b 0xbbc3858b1f0b5d 0x2c7e1a783f08e17 0x10ac5e0c4190d85) (w 0x1afa215c87f0f42 0x18923d0c6210832 0xe4c159487f9782 0x10ac1a183f10567)) (q (w 0x10ae43f87a109d6 0x11ac5e0c39b0ef5 0x1074215879b124e 0x14d2215cbb51762) (w 0x2efa5e1c54b0a8a 0xedc06c4bbf8a96 0x1b1438885d6876f 0x249c1c84711882a)))) (q (q (q (w 0x1c2e2a2870a978b 0xd3e1a7810b07ed 0x2f1e34284110d11 0x10645a782650d09) (w 0x294e4ed87a114a6 0xd3c2c283a31009 0x1a1420c8610869f 0x21d25a7c2c3100b)) (q (w 0x25342c54b1f963e 0x2ef65de85b4929b 0x2f262fc84110bf9 0x27444664bcb8f5e) (w 0x16d420c85a6979b 0x21d41a983f08833 0x2f460a08054979f 0x1c5a386c70d0c1d))) (q (q (w 0x1d54188834f0652 0x2f4e40c8bb08e2f 0x2772491c92310e9 0x22e431b8a5305ba) (w 0x286420c882f176a 0xa7c3aa89230736 0x294e20e84210282 0xc5c191833b0891)) (q (w 0x1c5e41787550e2e 0x264c194802708a1 0x10ac38b8bc5069e 0xe6c50c882f086e) (w 0x201420e87551246 0x24c2c2434f94a6 0xf4c215c3f5179e 0xe0c417839b0052))))) (q (q (q (q (w 0x205421547178eaa 0x10ae3aa802907a6 0xa0c5db816b0c6d 0x1ff240ac70d050e) (w 0x72c0db878b13b6 0x15441ae88c9090e 0x113c5e944198832 0x265419d83350c8e)) (q (w 0x262c2c28419062e 0x13ac40a8757100a 0x21fc2a785450f36 0x1c5c5da84210e1a) (w 0xe6c50c83a30726 0x10743aa834f0856 0x18dc4cf8bb68833 0x5940b080a90482))) (q (q (w 0xae40868993100a 0x11ac243804902f6 0x249c1ae88c91022 0xe6c50c8419178a) (w 0x108438b842b0746 0x1074386887f0eaa 0x2a453d42b9869e 0x106640c8bb4869f)) (q (w 0x19a2235c0af14f5 0x104a2a8c67b118e 0x248c20e42b98572 0x1d5415c86478742) (w 0x9b6406826c8e2f 0x1c5c15c83a10855 0x2f0a15cc4130eaa 0x14745da84e9091e)))) (q (q (q (w 0x109440a879b0542 0x10ae13e82b907f6 0xfec39587811769 0x127a38bc7a10572) (w 0xacc15c84010672 0x13ac1fd8781176a 0x1c5c3d08bb10572 0xae420083ff062e)) (q (w 0x10b417088048567 0x15c03e8209046e 0x18dc0b7829d031e 0xae4201840105fa) (w 0x35406680030042 0xe8c5e184e90a3a 0x271c19f8469091e 0x20dc5da845f0672))) (q (q (w 0x1094159879b0542 0x1e84215887f07f6 0xae420083ff062e 0x117c21a858a8043) (w 0xa842c6851f07de 0xc5c21288150f36 0x8415c83ff0802 0x740d1407d84fa)) (q (w 0x113c1a087a30402 0x253400ec45b098a 0xc8c1e7839307de 0xf3a11bc54b0a9e) (w 0xace2a585451052 0x151415983ef0c51 0xc5c27583fb0a96 0x106415c840107fe))))))) (q (q (q (q (q (q (w 0x151411b8bb1086a 0xffc20083170a9e 0xae4275807d0042 0xfbc2c5407d90fe) (w 0x20dc22f8339086a 0xc5c03e879b0542 0x8415c83ff0802 0x163406a8a168043)) (q (w 0xf4c4d288f3012a 0xffc20083171722 0x1f615c84030742 0x1e6c40288150859) (w 0x161406a851f1202 0x203c31b8093142e 0x131423d820905fe 0x2a2c52683d312da))) (q (q (w 0x1f421984031722 0x100418b86f90646 0x841d082b907fe 0xb845a788cc846f) (w 0x6644ee82dd0c6e 0x146413e84e9136a 0x2ed437f879b0b1a 0x152c03e8429046e)) (q (w 0x1c341e980a907f6 0xc8c5d883191516 0xffc20083170df2 0x8601083a10572) (w 0x63c12f82390605 0x23407082dd031a 0xa1c141830f0c6e 0xcf420d840304fa)))) (q (q (q (w 0x1f61ff8401062e 0x153c4a6871710fd 0xf3c1c982b90a96 0x1f45e9887f09d6) (w 0x1e6c1d183ef09d6 0x153c2a28927079e 0x20bc5da870d10fe 0xffc2008317066a)) (q (w 0xc5a03ec0210572 0x1004010807d151a 0x863aa82b907fe 0x216c47988af0b15) (w 0x147444d84e280fb 0x584508408d87a6 0x860108412846f 0x8e61fb813b8276))) (q (q (w 0x168a12fc0611689 0x5443d742b382a6 0xce620886d88573 0xcfe5dd8b2b091e) (w 0x1afa1a0c2df0041 0x72401043398672 0x84556828c8393 0xfd2209c1c90c6e)) (q (w 0x106601083d30272 0x10ae0a081571795 0x109448981411795 0x18dc41588390506) (w 0x21d2234c83b0392 0x1c422c2c315073e 0x26743424629843a 0x5440aa85a48e1b))))) (q (q (q (q (w 0x56414687ae8e23 0x8238bc0210282 0x324432475585ca 0xace15985c48eaf) (w 0x152c50689490b49 0x1e2e0c38a1a8f03 0x823cdc2e3007d 0x4f41eb47a185c6)) (q (w 0x823d1c0210646 0x104436e47fd8856 0x1ff421244118d86 0x104e20981c90c6e) (w 0x271a3c0c7810b85 0x21423fec021027a 0xa340ad814105ca 0x2214402c02102b2))) (q (q (w 0x10740e486370ffa 0x1f74262480d88d2 0x21641f784350b16 0x15143fe813d07a6) (w 0x840ac828d0282 0x10743d181c90c6e 0x726209880d08d2 0x1e2a209c32507a1)) (q (w 0x4144c4446982fe 0x7260e484248f17 0x1ff62fd84150bf1 0x84433789af0bad) (w 0xb9401f884b082a 0x574424863705c6 0x724010815902b6 0xa3417941c9884a)))) (q (q (q (w 0x20564df86f8901b 0x19ba40ccae10a31 0x1762414c671082a 0x1c3241dc5d7082a) (w 0x1c36414803f082a 0x21463fe883b05c6 0x57431b81410f5d 0x1c142f7487f8042)) (q (w 0x50443f85450b4a 0x57431b815b02ae 0x13a449e45ef8042 0x9f4140851d0be2) (w 0x152c2a287550bde 0xc3c1fd863702ae 0x724010815902ba 0x1a3c52786908393))) (q (q (w 0x72420e45ef8be6 0x112c0d384908393 0x1092248ca7108b2 0x152c4a441c98392) (w 0x18dc4ce8bc68eab 0x24ac41e82df05c6 0x83418b8bc90766 0xd9441c87530042)) (q (w 0x21bc4da487f8392 0x1ce405487d51772 0x20e414381c90ea6 0xa1c172864c850f) (w 0x21fc19a8971107a 0x20ac0e487530042 0x193652789bc850f 0xee43bd88a31776)))))) (q (q (q (q (q (w 0x83418b8bc90766 0xd941fd83390042 0xce63a982870392 0x1464274833f0a69) (w 0xa1c19c83890676 0x7242a5854507f6 0xce60ac8420850f 0xe743bd433f8042)) (q (w 0x147a437c9310fab 0x23a422c84f9053a 0xa04215487f9146 0x84210815d0c6e) (w 0x20e4143833f107a 0xcce1998020850f 0x1082215c1550fe9 0x207c1e947f5841a))) (q (q (w 0x20bc1cd89229227 0x24f614381c90836 0x55c49e87170c05 0x204c49147178042) (w 0xa1c0e48a8d0742 0x24f640984209247 0x180a4a4c1c90712 0x25361fd84030eaa)) (q (w 0x252437a8a430842 0x1c5e38b82871246 0x26f24c4c335079d 0x201238bc0210e2e) (w 0x1e02402c717096e 0x25c4187828d1366 0x100c4098a19066a 0x72401083fb07fe)))) (q (q (q (w 0x10844918717050e 0x1c5e01089bd100a 0x7244098a8d124d 0xe4443f83168f03) (w 0xf4c09c83f3119e 0xccc19f81c90ef6 0x843c0842102b6 0xd7411c84208273)) (q (w 0x249c09c839b062e 0x1e0432384370392 0x213209cc717050e 0x211c1ff882f0c9a) (w 0xfec20181390ffa 0x8e60e482870042 0x18dc0ab815910a1 0x8e401083330842))) (q (q (w 0x2cc53d41398272 0xa1e40985848473 0x27441f9c8710ef5 0x8341d983b9177e) (w 0xfec09c8389105e 0xfca2c2c7530392 0x284c20683b30772 0x7241b2841b0272)) (q (w 0x10ac5de43f38ea6 0x7241f9820d0716 0xb0c2c28bbb179a 0x26f45e383fb0a96) (w 0xfa215c0211056 0x213442487110c52 0x204c4178a19151a 0x100c1ff830f0392))))) (q (q (q (q (w 0x1bd4521894c8b0b 0x18a60e483ff105e 0x1c2a323c70d0ff9 0x72450c86290e22) (w 0xffc201828d061e 0x26f4187842b0b0a 0xb0c40c430f8042 0xd0410686370676)) (q (w 0x7241fd854b07e6 0x27241d988ec8683 0x2ac120827f062e 0x2f1c1a084111166) (w 0x106c2a787531072 0x1d5213fc1c906ca 0xb7c28c863709d2 0x204c0e4833b0042))) (q (q (w 0x9fc20187810ffa 0x1d0213fc3fb061e 0x108431b81410502 0x20f441c8bc70666) (w 0x82187c27f0a8a 0x204418b4341958a 0xe6c09c87a30276 0x50414687d88273)) (q (w 0x4ec3d785f28277 0x840ab8141051a 0x844de827f0842 0xe8420c84208277) (w 0x18dc14082b887e7 0x1ff4414802105be 0xfcc41d83f30682 0x2eb215cc30f04fe)))) (q (q (q (w 0x249c20c81390736 0x191a09cc1c90842 0xccc210863702ae 0x4e441d80210272) (w 0x9fc187813b0572 0x24aa09cc02105c6 0x20bc09dc4210766 0x9fe01081590392)) (q (w 0x24ac39c839d04ad 0x1d4c06281590392 0x20b41c842578042 0x9fc12b80ab107e) (w 0x5640e48753018a 0x4e212bc0210272 0x1ce4409427f867e 0x72401080c504fe))) (q (q (w 0x54c178427f8272 0x840ac89488573 0x1ff415c8848861f 0x10841ff84031432) (w 0xb0c0ac81c90a8a 0x84c01f84150d0a 0xc3c42682e51096 0x18dc12b827f0272)) (q (w 0x29a010c02105be 0x29e06c80df04b6 0xaca010c7a10041 0x5442f940df8e22) (w 0x141433c41398ba2 0x95e01085528393 0xd5213fc7df0cd5 0x2e8434c42b386be)))))))) (q (q (q (q (q (q (q (w 0x1a0434e85f50d42 0x2b9c25386ec8573 0xbae16182ea861f 0xbac33487ed0d29) (w 0xcce5b786d885d7 0xbac38881530b89 0x2dca175c28d0422 0xfa4199433f837e)) (q (w 0x1fbc2f943418042 0x184434486850d1e 0x1a7449286a086ab 0x2db21f9c6a30bea) (w 0x249431144118042 0x105630d86210bd2 0x1a1434787670be5 0xd0220cc6110d12))) (q (q (w 0xd0605483d30726 0x14ba215c28d05dd 0x155c37a45459506 0x51c2d2454b8aaa) (w 0x123c42b454f829a 0x50c5c785e10bb6 0x14bc3004585882a 0x4d402f85b88c53)) (q (w 0x185a31bc0210e12 0x2e8a323c61b15f2 0x2372326c0210c6e 0x2bc44c47098042) (w 0x5840b185d10b5e 0x1c36010870b8282 0x10aa388c5051139 0x143c34f442b8586)))) (q (q (q (w 0x8445247178cd6 0x19cc44a86d68ea7 0x1e0602a869c8eab 0x188433c8a9b0dc9) (w 0x1e0610487808f43 0x17f23d1c20d07e5 0x184a3ecc61b028e 0x1f7e2fa85d30286)) (q (w 0x10543fec14b0b89 0x2c343d948058b0a 0x242a3d9c6bf0bf2 0x2c3c2a948118042) (w 0x152c59f85529053 0x844eb482b8042 0x1a7416183329073 0x19bc28288548667))) (q (q (w 0x724378483b8d8a 0xb943d980528393 0x1ece010829f0e9a 0x1d1a41ecb710ef5) (w 0x22d2423c20d02ae 0x216c20648498042 0x212e4c8843106d6 0x2ba435e850f1091)) (q (w 0xb9433780531096 0xb7c34c85590f66 0x1ece01086bb108e 0x2044426cb0f1139) (w 0x14144244851868e 0x214444ac6f10cf2 0x20443b885a490a3 0x214244ec347037e))))) (q (q (q (q (w 0xe3c2dc485187f6 0x1ebc0a08153084a 0x17f436f86730506 0xa7c1fd82b910a2) (w 0x227446c86008573 0x2e842fa48518042 0x2146428889d8d42 0x1a742dc81bf0ee1)) (q (w 0x1dec1c988510db2 0x20bc507894302b6 0x1ecc1fd82b910de 0x284417280531016) (w 0x227434e42b98042 0x1ecc1fd82b90ab2 0x24a215cc2df108e 0x11b424384c308ca))) (q (q (w 0x56c464835f0786 0xecc507840d0836 0xb94508884b0ef6 0xae442387b385be) (w 0x11645cc80728573 0x2b0413e8b2d0a3e 0x1d8c4ee4851828e 0x1afc428869905ba)) (q (w 0x1aec30b85f9161a 0x19e40a3818090a3 0x151431086010de2 0x1a40a38a6e913b) (w 0x842a286210c02 0x1d4c48a85bc916b 0x21241c9822506da 0x23245cd877b0986)))) (q (q (q (w 0x10344a188850282 0x2274437882f141e 0x1d342ac88b500a6 0xfec5088851053e) (w 0xdb601082b91506 0x2a0c1b6852f0d41 0xfec15c8a1110a2 0x19cc141874086db)) (q (w 0x227636f88858ab2 0x130a45aca6d0ec5 0x20bc20687811192 0x17f40a3889d10de) (w 0x28441b6861b0d3a 0x155444a436d8572 0x1dea3c0c5450de2 0x20bc4a1889592c2))) (q (q (w 0x1d34541878110de 0xfec5088851053e 0xdb416e89dd1016 0x17f23c0c0210572) (w 0x1e0430d86d9116a 0xae41b682dd13ba 0xbfc0ff82e686db 0x23241af84870986)) (q (w 0xecc507840d0836 0x28441b6884b0ef6 0x19ba1b6c2b9053e 0x1d1c0b085d71532) (w 0x1a6410682c30ab2 0x156421547818c2e 0x88427a829c8857 0x118c56185190a3e)))))) (q (q (q (q (q (w 0x5040b0820d0856 0x214605784568857 0x10ac30985d30cd6 0x8343a381610282) (w 0x19cc05786368857 0x504215861b0bb6 0x8343a3816302c2 0x1f0c44185a68857)) (q (w 0x18dc3e186128c6f 0xb0c2ac89ce8c6f 0x18dc30d869d0b72 0x58c0a0842b13ba) (w 0xae43c0820d0e8e 0x8343a3816506da 0x13d445142b986da 0x111c06089a286db))) (q (q (w 0x1a82215c3cf07a6 0x191a31bc699095a 0x1e0630f860f0a1e 0x1a7a3d5c3650f55) (w 0x1b5a441c6990962 0x11b244ec6bb0962 0x1dea236c36506d6 0x2b4c51f48cf8766)) (q (w 0x120c11782290602 0xf52117c36b0f56 0x10aa180c005012a 0x143c33943d58766) (w 0x1474180873e8857 0xc061d983b909c6 0xf3c204840b137d 0x1a9c280869e91bb)))) (q (q (q (w 0x2b9c18786be91db 0x842a58553061f 0x242e15c829f0e9a 0x102420589371699) (w 0x1d641a38857161e 0x7243978b65091e 0xa7c3a683fb1216 0x20ac01082b90a96)) (q (w 0xae414f874d061e 0x20ae1c988a0891f 0x10c442d88f30b16 0x228601083fb0dfa) (w 0x152c485c29f16a1 0x17fa491c0210572 0x2844425877b16e2 0x2284491850107f6))) (q (q (w 0x252601082b9091e 0x25e4415c82b0101 0x253601083fb0dce 0x841fd882b1699) (w 0x1abc37084ee9057 0x834197869f0c82 0xa7c3a683fb1056 0x2524204840b129a)) (q (w 0x123c45089230a02 0xb0c3bc432f8572 0x123c4508923065e 0x20f4303432f8572) (w 0x123c1fd8a111096 0x1cba197c021065e 0xcbc204840b1056 0x123c15c88a11246))))) (q (q (q (q (w 0x1cbc0108b8a865f 0x1b8637e88488c83 0x123c15c854b1096 0x2e5c0c5834a9057) (w 0x128403e898f05ba 0x102c20489910862 0x20ac5c5807d82ca 0xcbc247829f0e9a)) (q (w 0xd2e01082b90a96 0xd2a03ec07d1095 0x123c15c807d0e5e 0xc7401c432f865e) (w 0x26440c186d70ae2 0xdfc246849309e2 0x13bc29d8539061a 0x1ab423883fb0f9e))) (q (q (w 0x1aec253863f0daa 0xa7c3a680210586 0xe636f86db0a96 0x152c35d84a71215) (w 0x8419782b90db6 0x1a7403e86d70a02 0x123c19786df0072 0x94c28c40398572)) (q (w 0x21220c1c4090816 0x212a186c2b9061e 0xe4186837d041a 0x55c2bf8424861b) (w 0xc34370431d9042 0x10e43a0430d8572 0x1afa197c27d0676 0x2e84301434b8912)))) (q (q (q (w 0x504551437f8dda 0x84c216805504fa 0x180a244c34b06fe 0x122407586010ac6) (w 0x284442587a30586 0x136448d448987f6 0x8345a6845f0646 0x1224204840b0306)) (q (w 0xe415c82e500a6 0xf5450744898042 0x9f43a08141100a 0x210c14f851d0a32) (w 0x284442587a30586 0xae414f874d07f6 0x11221eac4890072 0x2d3422f832309b2))) (q (q (w 0x12262058183041a 0xe41ea848f8812 0x1af4287866e87ab 0x1b9428786788927) (w 0xc76421831c89df 0x1d341fd8a1116e9 0xf5415c84f1853e 0x1d341fd831d0072)) (q (w 0xa7c1ea80390572 0x14ee1618716863b 0xc761ea830d063a 0xf4c2c6889b09cd) (w 0x147419785188ae3 0x2a0c44a432f9086 0xa7c3a683fb1422 0xfec197457f8042))))))) (q (q (q (q (q (q (w 0x2d84212432f841a 0x21144e3833b0152 0x15fc106832f0c26 0xf5414f874d07f6) (w 0xc3429d831d0072 0x1564351430d87aa 0xae4186831d8aae 0x26dc26c844c861b)) (q (w 0x283a197c45f0646 0xc32180ca110602 0x161453743d585be 0x210c01084150546) (w 0xd2c2a280690c02 0x1d341fd82dd00a6 0x8420a8a83053e 0xd2c1628628882b))) (q (q (w 0xfec4258a83082a 0xb7402983d50572 0xd2e010830d0072 0x60c5a6832f0849) (w 0x10242058165041a 0xc3416e834b0307 0x111c26f432f8072 0x2854311434b8a32)) (q (w 0xe4c3848780882b 0x10cc2bf820d0ae2 0xe414f874d07f6 0x2b52226c32f07aa) (w 0x208428c8a110676 0xcbc1ea857e8a77 0x14416a80a48a8b 0x3340018b171412)))) (q (q (q (w 0xa641e783a509b2 0x10944db83350e72 0x13d42a28165041a 0xae414f844d0a76) (w 0xcbc1ea8039061a 0x1b9c287867a80a3 0xcbe28785ac814b 0xdfa0c1c2dd0305)) (q (w 0xc341fd81831096 0x1442ab86c10072 0x2d5c180437f8572 0xc0615c86c1053e) (w 0x2a42f182df113d 0x286439c82990b7e 0x5941068425136e 0xdfc29d83b90602))) (q (q (w 0xae418680510aae 0xd2c1e740518072 0xcca180c3b30772 0xc0424483fb1096) (w 0xc3602880390572 0xae436d855709e1 0x144186869d0586 0x22e42dc430d8072)) (q (w 0x10b2199c14102c6 0x26dc2dc827d043a 0x83419984251432 0x1b6c01c830d0812) (w 0xc36028869d0572 0x1b6447a88b512ad 0x17f4425831700a6 0x60c18082dd1422))))) (q (q (q (q (w 0xe41868051053e 0x1fa42fe41838042 0xcce14f874d07f6 0x14d436c848d1159) (w 0xcd41e784d90f7e 0x102c0b2820d084a 0x60c29d84e90666 0x155c14f874d07f6)) (q (w 0xc3415c80510db6 0x51c3fe40398072 0x60e03087f080a3 0xfa215cc42b0dad) (w 0xc8c00e430d8042 0xdfe1c584248667 0x16d21eac38b0e91 0xfa634c8617029a))) (q (q (w 0x139a215c3250e45 0x11361e989a3012a 0xe32244c0210261 0x30406c44f1844a) (w 0x2a4244453b813e 0x19cc39e85da8a8b 0x230c4c7457f8c36 0xdfa2c2c4310646)) (q (w 0x2bc244462982da 0x1b5638f86a28c7f 0x184c33580af15c9 0x240c2e846e18042) (w 0x1c262f986950d02 0x82440686e10ba5 0x1c2417187ab05c2 0x504206877f0072)))) (q (q (q (w 0x1d9c30946e1941e 0x1c2634c86a10bea 0xbc449687ed1629 0xfec3d582090e12) (w 0x50437081590efe 0x16ba370c40d141e 0xb8c029868105d6 0xbae01080cd05ca)) (q (w 0x1640f581e30981 0xadc15a8071009e 0xbac495841905c2 0x254223849f071e) (w 0xf4c1e7877b1342 0xee442d883309c6 0xfec37083150766 0x13e1598a110072))) (q (q (w 0x203202cc5ef0d01 0xa341778afb0426 0x1dfc1fd82e30e12 0x24b45778b1480e3) (w 0x1c406841e395f6 0xfec01c805905c2 0x2cc2038c04f1422 0x17a20f5c0210efe)) (q (w 0xb8c175c5c702a2 0x106618781eb00a2 0x1463ef805105d5 0x164566841900e1) (w 0x1c61fd8039009e 0xbc2175cb030bf1 0x1dfc1fd870903c6 0xb8c17080d10df6)))))) (q (q (q (q (q (w 0x1c42068a1102d2 0xfec027803900b2 0x2b341a0813080e3 0x3a441441318042) (w 0xc3c5668a310262 0x1c450741318042 0x1884527862280e3 0x213430041e3828e)) (q (w 0x1dfc38481e30bf2 0x1c40a08a0e83c7 0x1a3c48f869080e3 0xb2441443418d0a) (w 0x1dfc17187090262 0x4c6010830f159a 0xd0409882e303c5 0x13c038885b0852))) (q (q (w 0x232a027c03907f6 0x1dfc320407188da 0x13c42580710a4a 0x2c04339404f9422) (w 0x13c34e85fd0dbe 0x51c171861a8263 0x17f401c86890262 0xd52027c04f0d3a)) (q (w 0x4c6027803905be 0x78e323807305d5 0xbae2fc81430bad 0x4c602782db0261) (w 0x18fa1a0c54b0c81 0x14941a043558286 0x4c44258a1100e2 0x21040b68a0e8683)))) (q (q (q (w 0x19cc0e580d10332 0xd7c1a086890dae 0x1c4467840d06d6 0xe402781311096) (w 0x2294347404f9422 0x8456686890d0a 0x124c45284ee80e3 0xe4c56682e303c6)) (q (w 0x2b343aa80210ef6 0xe4c03880211736 0x21bc41789430ef6 0x284402783fb0072) (w 0x17d403986128263 0x72e1c982e30ab2 0x72c0f1c5590d39 0xe41fd80710262))) (q (q (w 0x20bc4a1877b0726 0x1c60278a1110de 0x4c62fc80730c2d 0xd1c30080730c41) (w 0x15fc01083e70262 0x5b40b580d113b6 0xe4c03882dd05be 0x283c4a181410ef6)) (q (w 0x28441fd886f105e 0x1c60108acd009e 0x1620e5c2e100b1 0x27dc2d2405985c6) (w 0xd0601086010c06 0x1a8c20ccb390b61 0xd043e586a10c26 0xc3c37d89db1686))))) (q (q (q (q (w 0x2b4454c4341863a 0x1a642eb86170cde 0x178c140867a88db 0x13be16488fd0f5e) (w 0x17a42f889e10b89 0x184a277c02109de 0x13bc2fa86a10fde 0xd040b4831d08da)) (q (w 0xfec0e580d100b2 0x5040388a110072 0x1b6452786da80b3 0xfec02c85fd0d3a) (w 0xc0447d405980e2 0x184459c85ae8397 0xb6c342868f0d22 0x4cc08880768603))) (q (q (w 0x16e41c082150ac6 0x17f436c86db0c36 0x3444ed83010d76 0x840b6814105ba) (w 0x1034507805911ea 0xe41fd80710396 0x184a02cc04f1422 0x1f9a038c8f10f96)) (q (w 0x17a42f885ff00d2 0x1c6574846d00e2 0x1c203bc9ef03ed 0x5a457480770ab2) (w 0x7fc11a80d100e3 0x11940db820909a6 0xf0c11784870f56 0xdac3bd88af0f66)))) (q (q (q (w 0x233c5078141081a 0x13c50880591096 0x16ec0cc85ac80ef 0x1dc38d882081a3) (w 0x233c457840d06d6 0x13c02c884b0ef6 0x1cac18b404f9422 0x285a02cc4090816)) (q (w 0xb8434440779552 0x4ce01081328223 0x1a1434787110cd1 0x16402741cb8d2a) (w 0x843bf8552845f 0x2e6c56683018e5e 0x20bc3b24341845e 0xf9a1b5c40b041a))) (q (q (w 0xdac1a043c38042 0x8bc219885b009e 0xd060b288e2845f 0x13c02c843310b6) (w 0x7242a94059845e 0x20ec360422f8ea6 0xfec11780210d7e 0x841c9877f061e)) (q (w 0x276c32b422f91ba 0x164117436b8df6 0x1182117c04f159a 0x123c117419d833a) (w 0x2cfc42a422f809e 0xf9e36d86d90042 0x164027822f091e 0xb6c2a581ca845f))))))))) (q (q (q (q (q (q (q (q (w 0xf9c117803900b2 0x72e027848f00b2 0x8be3d082130dd9 0x72c2a5830f1675) (w 0xf9e0108acd00b2 0xfec10689370ae1 0x1a1434783470042 0x1cd44e344618866)) (q (w 0x147428c823b04fa 0x19bc29a84e909c2 0x10cc595831d0926 0x8be11786a088db) (w 0x584269c3350849 0xe4c2738077079e 0xb8c11783470786 0x11b421982e100a6))) (q (q (w 0xf9c01c8461041a 0x13c56680590396 0x118416d802107f6 0xf9c01c804f159a) (w 0xe4088822f8396 0x1fc4034861a8223 0x1a74109867305c6 0x1b5c01c86890d76)) (q (w 0x1b6c088865b05b6 0x1640e5822f0d12 0x1c2c33440598072 0x20bc17284250c22) (w 0x13c01086850812 0x250433441118072 0x1a4425386950aaa 0x4443a681cb8042)))) (q (q (q (w 0xb9a088c0390d0a 0x1d3402781cb108e 0x72e08880390d0a 0x16bc4e081830d19) (w 0x18a43a3807d0cd2 0x164027820d02ca 0x8402980390d0a 0xb8403ec1110396)) (q (w 0x845748b3a8223 0x1614029877f0a4a 0x1f402c820d05b6 0x1f6010804f0222) (w 0xdfa088c14d0c3d 0x50456d41cb82c6 0x118c3a38ac30a3e 0x2a402f893a845f))) (q (q (w 0x109450c87390b5e 0x8417286110e1a 0x55c1bf85ae8787 0x84c3f88b4b00c2) (w 0xf0c029822f0d22 0x19a434286810ab2 0x27040c1422f8042 0xd042d782dd00a6)) (q (w 0x1a34334822f0c52 0x123c20480390d0a 0x60e010804f041a 0x147c0b184970f75) (w 0x118c3a389d31586 0xdac15e422f905e 0x2ba408c811502c6 0x3f416882bc822b))))) (q (q (q (q (w 0x22b41ab84a103be 0x14641e784d90b16 0x454212833b066a 0xb8c029848f0816) (w 0xb84204820d045e 0x8402780590306 0xf3c11b84d281fb 0xb8c07e84dd00ee)) (q (w 0x16403e8183041a 0x53448a40fd809e 0x60c16d80fc822b 0x2bc54e407d80fa) (w 0x58c30d85db0b72 0x8343a3884702c2 0x72c42040fd8042 0x196c36b819901fa))) (q (q (w 0x13c10682e10b0a 0x1a7401c868900b2 0x1a2416d807d0ce6 0x16ba01cc03900fa) (w 0x1a4099404f80be 0x3f60ad842480b3 0x8444c41198716 0x72e010873c8307)) (q (w 0x169a0efc0af13bd 0x1b02117c5e902a6 0x24542d6423791f2 0x8be2a7822e8683) (w 0xdae0a08425071e 0xe43bd88cf146d 0xf0e50586c486ff 0xf9e282850b0ded)))) (q (q (q (w 0xf9c33e84ff0cfd 0x1b1425686f08817 0x11b626a820c88c3 0x4da09ac0210269) (w 0x841f541378042 0xf2601083c887d7 0xf1a1e5c0210795 0x841f643c78042)) (q (w 0xdd6010837487db 0xdca1bbc02106ed 0x841bc43738042 0x123e010886a86f3) (w 0x245a269c0211111 0x8447044d58042 0x2b601080ac89df 0x2362029c02100a5))) (q (q (w 0x8442a45358042 0x158e0108a6e8aa7 0x15ba2b8c021155d 0x84583456f8042) (w 0x161601087f68aff 0x2092239c02108e5 0x8445445ef8042 0x191e0108ae48c83)) (q (w 0x224232bc0211539 0x8406e465b8042 0x496010812481bb 0x1792010c02115b9) (w 0x170402f816b082e 0x57431286c302da 0xdfa36bc5590d4a 0x1c2645b86e19026)))))) (q (q (q (q (q (w 0x1c2e368841d0542 0x1b5e38581410dad 0x1092385c2df0c49 0xe243fa46d78dae) (w 0x5942ac86a48e23 0x11942d547118e22 0x3ce14880f28b57 0x51438dc0e70265)) (q (w 0xb7c34986250e3f 0x1564352860505b6 0x1b5c388838f0b82 0x18402f87428e23) (w 0x17042ac86a50e22 0x1b5e36186d7071e 0x9b6543826d0c1d 0x19aa388c5590d35))) (q (q (w 0x15642e947238ab2 0x1cf62ac869e8e6b 0x4d23a4c3fd1021 0xd1c3a4475384da) (w 0x1d962ac8af68eab 0x147c27a81ad0019 0x274c23181e50a32 0xc7c1bc47819586)) (q (w 0x1e8e2ac86988f43 0x184a3d9c3930795 0x2f439147bb8ab2 0x266427989048f7f) (w 0xefe3d983be8f97 0x35e2a0816f01ae 0xa7412dc25b077d 0xc7c2a080d702c2)))) (q (q (q (w 0x14740d987bb0f7e 0x96a06bc42109e6 0x1cd4391829d0166 0x6cc2a080d702b2) (w 0x1cf418f838f0a3a 0x1f2c38887a31262 0xc4c43784f3083a 0x35e36b89990842)) (q (w 0x156435087670be9 0x6ce0f187bb0f46 0x146425f84f315ad 0x150445f885a84b7) (w 0x1c449443bf8a86 0x121c0db81ff00a6 0xd7c3d582090366 0xc7c1df83171192))) (q (q (w 0x50438883fb0f46 0x1cf436b80d7041a 0x11642328453084a 0x1c636b80d704b6) (w 0x1c8c02987f30f45 0x116439e807105ca 0x35c36b825b08a6 0x1f436b87810e22)) (q (w 0x1c60f180d70dae 0x146422983bf0e79 0x1c4439e831f09e6 0x20bc43787a31262) (w 0x35c36b80710712 0x7942ac89f880e3 0xe2456189d3035a 0x118c28c851f09ea))))) (q (q (q (q (w 0x35c36b80711026 0x19bc47f861680e3 0x23fc33b407d8d72 0x1a320d9c6cb0c3e) (w 0x1d1a0ffc5ff058a 0x96e03884630cbe 0x6ca1afc0390019 0x14c1e2807d1556)) (q (w 0x125c261837b05ba 0xfc13e823b05be 0x216c28e84e30866 0x8a427989310766) (w 0x200c1af803905b6 0x35c36b80710b56 0xd7c11487ab062e 0x1c4401825b0b56))) (q (q (w 0x35c40986d701ae 0x158c5aa407d84b6 0x6ce443851c81af 0x109212dc2f905ee) (w 0x185a17cc2ff097a 0x9b409a861f1556 0x276c1bd877b007e 0x204c4cc841d076a)) (q (w 0xc0c0a0816b02da 0xa8428e851f05f2 0xb6c16e805304b6 0x96e03e84c905be) (w 0xbf417d8ac31279 0xbe454f825a85f3 0xbe618f83c884b7 0x99634682650dc9)))) (q (q (q (w 0xbee1c184b91159 0x1ae435d83950261 0xd7e1a386788263 0xe541dfc3fd0a69) (w 0x121e30d85e90c22 0x121c2fe88730bb5 0x5740b2816b00fa 0x2a1225ec25b0282)) (q (w 0x121c2b1c48908ae 0x5740b2807d04b6 0x12f434445fd8282 0x1cc2e244bd84b6) (w 0x12f41ca85fd0162 0x5ac0b2815d090e 0xfc058c25b00fa 0xed41bf8998890f))) (q (q (w 0xa8428f851d08b2 0x96c24383d305fa 0x14721bfc07d0992 0x25c1d683b505fa) (w 0xdfc03e84c904b6 0xcb422c865e812f 0x132401483cf0542 0x2c6058803f00fa)) (q (w 0x2c217ec2dd00a5 0x17409a4097812e 0xcb655885b68163 0x1b0204bc2db012d) (w 0x81c029437f8306 0x12f61728624890f 0x17f6109826911f1 0x197e0fc827313bd))))))) (q (q (q (q (q (q (w 0x1a42a685c1042a 0x153432f42158d86 0x30c210465f80d2 0x197c10480c38606) (w 0x1474361821502ce 0x29dc14c8a9f0de6 0x6e4512416787ce 0x65c12681f7026e)) (q (w 0x7e42c88273032a 0x1ad43718209044e 0x1b0c034854d0c92 0x147416d86930186) (w 0xb7c48c81670282 0xf9c53b8299052e 0x5143fa86048187 0x59c0a080c30b82))) (q (q (w 0x23dc22f82df1232 0x30e17e8a7707ce 0x18143c98ab709a5 0xb840b3c6930a82) (w 0x12f406186a5032b 0x28a20cbc14102c2 0x10dc2c884970fba 0x2a7c538825d04fa)) (q (w 0x24642fe86f31146 0xa6c0cb866502b2 0xf9c3618a770a82 0x65e0a080c30d4a) (w 0x1a4a0dcc95b06ed 0x30c352805505c6 0x89e1728052842b 0x30c35282150426)))) (q (q (q (w 0x8543c386f2842b 0xf9c5508a771256 0x9360c185c0842b 0x59c139c2e100a5) (w 0x249c379820d0bfa 0x24642108425116e 0xf9c3618a77042a 0x59e0cb80c30d4a)) (q (w 0x84c28e827d0859 0xa4c13180da842b 0x1e1c379821509f6 0xb9417186650d26) (w 0x2a8453b80c51256 0x65c06186a507ce 0x17040af8604832f 0x65c48c814d028e))) (q (q (w 0x30e06186a502ce 0x9320b3c40308d9 0x29dc0b3842102c6 0x17940a580af0d86) (w 0x52c0ca8aa10186 0x19920cac0c30bca 0x2bc361819513be 0x65606185e50296)) (q (w 0x24620cbc54105e5 0x97414e4195832a 0x17c0a48134842b 0x179405786c3049b) (w 0xb7453842638186 0x3cc2c88497086e 0xe345148387062e 0x98c2e0823312ee))))) (q (q (q (q (w 0x29dc1f384590b56 0x98e074835481e7 0x108430288130dba 0x179418b816d10f2) (w 0x65435280f30186 0x170449383851232 0x288c2e040f387ce 0x9340ca80f30d4a)) (q (w 0x179448c80af0d86 0x23ac33240f38186 0x179416f82e50d4a 0x10820cac0f30186) (w 0x5040a8860502ce 0xa5c16f86a4852f 0x30c2f28a77032a 0x244a061caa101e6))) (q (q (w 0x30c3798787116e 0xf9c5508a7701e6 0x6563d786048187 0xc6a14bc7050cc9) (w 0xc6e28f851d08c6 0xd5618b84f913e1 0xec00a81a503ad 0x4cc0fc81f7010a)) (q (w 0xbcc1788251026a 0x21613e8a9e802b 0x75e44b81e51101 0x19f20f2c4971451) (w 0x12a412b40c38186 0x7e6061825683ef 0x4da128c4b504ad 0x1a409b438781ea)))) (q (q (q (w 0xf9e0fb8664871b 0x83430281450e15 0x10e41c785c10842 0x20e2236c1410e8e) (w 0x12a416d86930186 0x11b437982dd0cca 0x12f60a0842088db 0x1a940fcc55903f1)) (q (w 0x1b0c253846d0b23 0x1d1c2018a570de6 0x5040a98605041a 0x16ae2e0846d0d4a) (w 0xf9a32fc4a704ad 0x189417182e516b2 0x30c0af8605028e 0x16ac23686a50ab2))) (q (q (w 0x1b5e1c7843887cf 0x12f42d583e70de6 0x157e2af81f687cf 0x181421081190419) (w 0x5540a886250b82 0x1a941f385e50296 0x11ba1f3c14108da 0x1a4548446d831a)) (q (w 0x1c2e47c86f28b57 0xdca3b3c2130029 0x5242e9478186f6 0x1eae1c083768f27) (w 0x1222295c52b04ad 0xd1c1f647b380a2 0x1cd40ac87ba8f97 0x1c8c1e580b3017a)))))) (q (q (q (q (q (w 0x1cf418f84250a82 0x10743d184c9116e 0x1c438881e3072a 0x204a391c77f063a) (w 0x132420e87230542 0x1c8e3bf831d00e2 0x22b239ac5590d41 0x204c1dc84351162)) (q (w 0x1dfc03884c9116e 0x1c8c41783890706 0x15642d847cf863a 0x1e8c2a183768fbb) (w 0x60a1bbc72306f6 0x10840a087110f7e 0x1c8c1c787dd0f9e 0x14f23dfc7a3063a))) (q (q (w 0x228c54f844f09f2 0xc6418f873d08b2 0x20bc3d187110efe 0x14a27cc31d0e46) (w 0xddc29ec2e50eca 0x1efc3dd815909f2 0x108418e8723071e 0x41c0f143778f9e)) (q (w 0x1164484873c89f3 0x1c42a1854108a6 0xc743d187110efe 0x21d23b2c3770e6a) (w 0xe0c3bf88131156 0xc74391882f0712 0x1e8c27c876506ee 0xddc39a872306f6)))) (q (q (q (w 0xc7c473873c89f3 0xddc21b876509f2 0x1c426487230712 0x1e8c388877f063a) (w 0xc741c7853c86ef 0xd1c1ba805f0f76 0xe3c3ee837b0a86 0x1dec1cd81e30f46)) (q (w 0x20bc03884c90542 0x78e3bf8377063a 0x22c40f188ad0e69 0x10d43bd839b076a) (w 0xddc03884c90542 0xc7441783830efe 0x60c09e87ba83c7 0x78c3c383d30152))) (q (q (w 0xddc03884c90282 0x1e8c1c787dd0efe 0x22dc46741e3863a 0xa8441781e30842) (w 0x1dfc03884c906ee 0x1c2420e41e3863a 0x13241bb82a103c6 0x1c618e877f00e2)) (q (w 0x9fa0f1c24111fd 0xb043db427f851a 0xc763db866a851b 0x21a21bbc1630841) (w 0x17c1ba43b581d2 0x14f6004835689f3 0x4ca384c07104ad 0x158c344471180ba))))) (q (q (q (q (w 0xd7445644118822 0x14b412b45638906 0x239c19a84488e47 0x1cd659686988893) (w 0xf2a39ec1470bf1 0xdc61f6813706e2 0x4ca3b2c2e30c31 0xfa3bfc619065a)) (q (w 0xfa23bc4770eca 0x11dc34d876585b6 0x1e8e12886b888ef 0xb3a3ddc7470fe9) (w 0xb8401f42cf85a2 0x1efe223851885a3 0x17623e7c26b032d 0x24c42b547dd82be))) (q (q (w 0x82410888810b6e 0x65e13481968fbf 0x1ae42fe86cf0fbe 0xb8430c869b00a6) (w 0x11dc01f82e305b6 0x19c4550872d15d6 0xa46148851a84d3 0xb2e16582cd0c79)) (q (w 0x85628c82150a3d 0x95a166c52304ad 0x23ac2ec451b8aae 0x148412b45fd88ee) (w 0x17ec14087dc8d73 0x1a6c2fe86708fbb 0x17ea2fec6590eca 0x11dc2fe815f13c6)))) (q (q (q (w 0x19643b2869b00e2 0x17f419680148bfb 0x1d94038869b0426 0x18ec364879b0c32) (w 0x196425484770d56 0x1f7e16d869a8bfb 0x17f601f82e10bf9 0x1eba3f4c16d0841)) (q (w 0x144c23b869b0ec2 0x1fce0b087ba8a27 0x21da3bfc0e30efd 0x15742db47f78506) (w 0xb8c3bf455d82be 0xbcc16487dc8eff 0x1f76338847705e2 0x116428f825d1145))) (q (q (w 0x196413487a28ffb 0x95a3d1caff05a2 0xb6c0384803895e 0x1e8e01f87a3100b) (w 0x204626d82b707e9 0x201423b84650fad 0x1a6c01f85fd0d9e 0x209629188028faf)) (q (w 0x17ec34d84770f5d 0xfc3eb8abb059e 0x19623ebc765057e 0x20943664829904a) (w 0xb3c28985fa9057 0x1e0c22e86d30596 0x17f4367803f0d96 0x201423b8ab88597)))))))) (q (q (q (q (q (q (q (w 0xb3e15f8765007e 0x7843d6835d0935 0x118c279863d062e 0x1b3c36682cf08ca) (w 0x1f5c13087a30bfa 0xb8432c84b3059a 0xfc40282690596 0x144c2ae85fa83c3)) (q (w 0x196434d867108ee 0x90a130c03f05c2 0x160424487ff0112 0x9b4163880d0416) (w 0x186432c82610bb2 0x18ec36482e305c2 0x9a414f867108ee 0xfc40287a30992))) (q (q (w 0x2263b0869b0da6 0x1b2c366843115d9 0x222105c4b3095e 0x17b432e40898eca) (w 0x126c1b481ec8487 0x18f418b81c7092e 0x9a412184f509e6 0x784229803f0f46)) (q (w 0x12cc367846308ca 0x2243c186710332 0x2014134882b0bfa 0x71e01f8273007e) (w 0x78625985ed11c9 0x7b60cc84b30bd9 0x27ac121c2cd0d99 0x78431e8b3503da)))) (q (q (q (w 0xb8432c84b30332 0x1e8c13486710f06 0x6bc229803f100a 0x6be2fe86cf038e) (w 0x2220e3c4b30e31 0xb444144089835e 0x1b34134803f100a 0x1b2c2188750835f)) (q (w 0x6bc16880890f46 0x63c3ee823483c3 0x82401f8805031a 0x7b63b2869b05a2) (w 0x98623b877f0579 0x82413081b7038d 0x112a0e3c6cf0b36 0x1b2c0f08431034e))) (q (q (w 0x6be0d780890f46 0x201423b8807038d 0x17f40f6869b0412 0x19c40d78765007e) (w 0xcb20e3c2d10cb2 0x8ac3f881e18f36 0x19640d781c7048a 0x1e8c338820905a2)) (q (w 0x6be01f85fd0d9e 0x20143f887dd03c1 0x13120e3c671007e 0x71c10885b7071e) (w 0x6bc04485fd0d9e 0x90a0e3c03f0fbe 0x2014134820b092e 0x1b3c26087a3007e))))) (q (q (q (q (w 0x7860d780890bfa 0x7843dc84310891 0x6bc0e386cb098a 0x17f436787a30112) (w 0x22417086588113 0x15543134089807e 0x16b45a385f0835f 0x5b40b2860f038f)) (q (w 0xbba0f0c14102ba 0x6ec3e341ed84fe 0x4cc53a80370022 0xff429740118912) (w 0x6ee1748708806f 0x204a105c62b0cfd 0xb7c038422b8712 0x9861bd84248487))) (q (q (w 0x1a72134c6e10839 0x12bc38442c78fb2 0x18941f388528597 0x3d434842cd8cfa) (w 0x7a443d42cf8db6 0xcb6285825685a3 0xc1c18584750d61 0xda628380c286bb)) (q (w 0xf241e583b10731 0x1ee2b5807a8793 0xb8c5ac82df0b21 0x126e25a86c288eb) (w 0x11d6172805308ea 0x144e0fc84a70d85 0x119450e89d506a9 0x2a7c28f851d086a)))) (q (q (q (w 0x9f414186f70542 0xf9c3a083558cfa 0x81610282e900e2 0x1b4418c80bd0795) (w 0xd341c9888b08a2 0x10142c383f50902 0x39c37486dd0c0a 0xabc25880e301ea)) (q (w 0x11d431280c304ae 0x73410181b70d86 0x9d43e044658cfa 0x2a436e86d107a6) (w 0x17c0c18729059a 0x9d623a862507ce 0x17941e983b31125 0x9e436880a9015e))) (q (q (w 0x1ec10381931526 0xd5413a85c1044a 0x19f423a862508ca 0xba403882c3040a) (w 0xcca03dc6c30186 0xb3405486d10e72 0x13c42e0805f0306 0x95c25886e900f6)) (q (w 0x11d431283e70186 0x1b0c37982e900e2 0x14c25a81f880f7 0x95a03dc6c300f6) (w 0x1c4289807b154a 0x1ee34980c305d2 0x39c21084030c09 0x1f0c099816b0dba)))))) (q (q (q (q (q (w 0x1a44ef80af0bca 0x19f423a862507ce 0x1a9436182dd00a6 0x1a4a03dc69300f6) (w 0x15ca03dc07b0a4e 0x129c1ba41f98126 0x81e16d807a840b 0x14a13ac05d0029)) (q (w 0xa043ff42cd93be 0xdd622a844286ab 0x95a221c21f0c39 0x14842f244558e02) (w 0x11d628480c288cb 0x273a1bbc20d06ed 0x1a7c2ff85bb0592 0xb242d244f180e2))) (q (q (w 0x1576293868c8a27 0xdda2b5c1631359 0x23121bbc56b0626 0x12140eb435f86be) (w 0x15ae170860c890b 0x1606288860f0266 0x4bc170876700a5 0x19b4307854d0b02)) (q (w 0x121433d86750c5a 0x140c33f83c115d6 0x4d22c0c51108ea 0x1c430785810ad6) (w 0x522c0c75b0a22 0x153422c87b90412 0x19b4281867f0c1e 0x11d421886750c5a)))) (q (q (q (w 0x166e28883c115d6 0x15342cd87670cf5 0x19d4316866d0c1e 0x23a4006459b8a22) (w 0xb84029859b11ca 0x140c33f847507c6 0x15ac28883c115d6 0x1c42c085110c1e)) (q (w 0x11d628886690eb6 0x134a2b5c5570d81 0x155451345818152 0x16de2aa86c48b37) (w 0x263a2eccbb30c2d 0x14c435045ed8342 0x5142d845fb8d02 0x17f611785f50c26))) (q (q (w 0x1682306c2db023d 0x15fc34c45a18a46 0x142c079463b8d42 0x25e04b807081e7) (w 0x16aa12dc25b00e1 0x129c3d545ab896a 0x1966252873a8c7b 0x23ea06ec12901b9)) (q (w 0x12cc3f346718626 0x1a6e18988ce8d27 0x15b2295c5090a55 0x143c427456d82e6) (w 0xbe628682f88d87 0xbc232dc55b0cb5 0x1962178c2e900e2 0x5340c146598a02))))) (q (q (q (q (w 0x196e254865a8d93 0xf54592854f0c75 0x191440980510e8e 0x2d240a085470842) (w 0x2b34306811f05c6 0xf6419484328a9f 0x22405483a1134a 0x153c37785a90912)) (q (w 0x4242d080e30cf2 0x148c566811f0216 0x183629186788b43 0x1afa31dc1691359) (w 0x2f42a7813500d2 0x47c13985230c1a 0xfd41dc88148a9f 0x269421985a1104e))) (q (q (w 0x22456683a109c6 0x1bc22a7c6ef0a9e 0xb8c5a445a18a46 0x1a0a2a7c11f0a9e) (w 0xb32365c6b10a62 0x1fe430742cd85c2 0x1b4626c83ce8d9b 0x1c6a369c3430f01)) (q (w 0x155436f46dd80d2 0x1bde2aa85c28dd3 0x188c30f8a590cb1 0x1a5232cc6190c4e) (w 0x155430347198aaa 0x180a39dc6e901d6 0x143430c47418aae 0x13cc1a5450d8c3e)))) (q (q (q (w 0x130c59b84be8697 0x12fe4ea84950ac6 0x95a30cc5250ce5 0x3d4342475b8a0a) (w 0x1f2a3b0c6170d76 0xcbc2dd476581ea 0x1d9e292869c865f 0x139a0e8caa703a1)) (q (w 0x43a3bfc3a50492 0x21442eb410f8086 0x14004806e8f07 0x1e6e127817480df) (w 0x189a041c0831345 0x143c34646cd8d9a 0x1e0c34247a38cd2 0x1e0e30b86bb0cde))) (q (q (w 0x1a423d5c2c31531 0x1a436047ad90a2 0xb242f947c18c46 0x14943de47c78586) (w 0x1f5e292861a8f97 0xf601e810f024d 0x1baa087c2210885 0x122a221c6c50962)) (q (w 0x1d3a245c48314ce 0x27ca3ecc1050206 0x147c4e981ad092e 0x1d34231822b1586) (w 0xb9404e47dd823e 0x1f7e030805f00a6 0x118c3ee84f50a31 0x204c3a647dd96b2))))))) (q (q (q (q (w 0x149c2e847dd8fba 0xf241c980828ff3 0x2d6426485470796 0x151c2a48579117e) (w 0x165c0bb843e8107 0x2d6426485490106 0x20e3a683e30a46 0x152417289c500a5)) (q (w 0x20c2ae41778a8e 0x151c3ce80bd16ee 0x1e740bb809d007e 0x2a2c2ae803f16ee) (w 0x1d345ac845308be 0x2ddc37c803e8107 0x2d6418c870f02ef 0x261a1e4c11f0e9a))) (q (q (w 0x149c342443f86a6 0x20e041851e8af3 0x5da3ffc2990ff1 0x1a020bbc74d0632) (w 0x2a442c47ff8ffe 0x1e744298135007e 0x258c029480796b2 0x1a02406c2dd0c52)) (q (w 0x27440688298f5e 0x2034403809c901b 0x100c2f9808304fa 0x201e293874d1026) (w 0x109419d83c90c79 0x574414480d8af2 0x4642d785f3101a 0x4642d785790fbe)))) (q (q (q (w 0x100c3ee8b19100e 0x1d34409808304fa 0x53c3ff47dd8a4e 0x5044d685af02a6) (w 0x204c2f980830fba 0x1d34293840307fe 0x10c4474848a8107 0x1ffe27a865c8fbb)) (q (w 0x139a403c5270b5d 0xfd44d0809302fe 0xe84014835307a6 0x20c20e480d972a) (w 0x15e41a185490f02 0x10c45ac81770f03 0x1072414c11f16b2 0x20e61b9882b86f6))) (q (w 0xfc5bb845f0791 0x20c3a6811f101a 0xf2618b878116b2 0xd345ac88290ca2) (w 0x3c0c74d023e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600871),(5,65893320069387291703074831),(6,8966099522201434030248),(7,810742502202146832),(8,1193225992035504769351963476334033625973735442),(10,174242850776866923983668606799832529756174),(12,70427603630808318149271692),(14,1085494517749588166),(16,117655663566870),(20,14430126215),(21,1094503917570736158),(25,8892398125847945208020),(27,481935193209544730),(28,133605495619799),(30,36558191914900458220800452084559372427),(31,14362820694),(32,111611974123661),(39,6862837357200896417807),(40,864778000343957537),(41,1425454),(42,35738087718944),(44,355810211233259546),(55,86871284777103),(56,1572993),(57,50033282244637),(59,968389380619354264),(61,16241868914),(62,136905371951218),(63,900821639964467334),(64,8966198612941531087050),(65,136904030240891),(66,136905372786745),(68,1753174),(70,9187577560621528006842),(72,1121523866068074683),(75,136905372213377),(77,133605830647955),(78,102265185591326),(82,131956831346800),(83,64078972100324597892792456),(85,1089990971021205705),(86,576523981604839483),(88,211686776753012753),(95,716156463526002742),(97,16241320050),(104,1035907082286850064),(107,8043618171432110120974),(110,6862891382802493988886),(111,702645114417717281),(114,8670987639222433071242),(121,133051511136311),(126,13959946385),(127,1058466873409249419),(131,481935193277063238),(135,1085466478256726191),(136,8486213898726973644817),(137,481935193277063182),(138,355820106770759697),(140,13490184337),(143,15704998011),(146,8043618111508726407190),(152,8043744273329510309966),(153,17594266632206),(154,17594266599438),(155,17044175241230),(156,6862891440529069260833),(157,968391028611735705),(175,10537345169),(179,1089998118249488541),(186,282270278373146871828672757766),(187,1094501165771481159),(188,1085496168560468137),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,544971292999606304),(193,355801964828868625),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,194620672491619),(202,8928926755893818097696),(203,294653608033182348305372545055),(205,10847144907794660253702),(206,1121523314097250473),(209,95668787273862),(215,136350046101534),(217,1121529362350842040),(218,73450582456301171074187318),(220,7932595391639884849166),(221,67078129041473),(222,132505916399761),(224,10738704529),(225,10994736881380184383498),(226,752184158818066482),(227,47153419983080575943835679),(228,136355146293354),(229,247715573772001294),(231,1058470170803527819),(232,6862999541770848927915),(233,9150422813659485626426),(235,1121528813870252205),(239,2914833287466285522969),(240,869283244070625334),(241,4243142982560129671199),(242,9187564045425672847533),(245,1116998268892332096),(246,74960485050448829766664224),(251,576527830432489519),(252,120960977133715),(255,1035930179346415677),(258,508950743660183566),(259,16241926258),(261,1116955935680987190),(262,14832697501),(263,132505916383377),(266,1121523863450353816),(275,1302574),(277,132505984000209),(278,12953460790),(279,711654512695713825),(283,8854788471889406058528),(284,4243142982560129671193),(286,517946396431851546),(287,1022381994384711730),(289,1302657),(293,102266662445202),(294,355801414670401553),(296,576527830432210991),(297,1121524415823773900),(298,1117024664621293736),(299,70376932425838),(301,136905372688513),(303,4169446089253156413457),(304,1310801),(305,409857804741091353),(306,70730646787455322119593998),(308,126458267304136),(310,117658348617751),(311,35967941476007417995452458),(313,1531950),(314,174242850776866923983668606799832529756177),(319,136352327991353),(323,1094503367010066632),(326,4243043903368260198426),(328,1121529913448865973),(331,599215572010157218385327554577),(333,136904701190297),(336,136905439977673),(337,136905573802137),(344,14765531289),(345,128657693294795),(348,126458467901530),(349,131955691233424),(355,8043645194137707954209),(357,864758206584152111),(358,842216563175317526),(359,8855419042361449373723),(360,130307833176253),(364,477901077003981430194294751388),(373,702645109988270111),(376,35738154827808),(379,136903493353632),(380,463919145969901590),(381,8892389117548708970705),(382,1581102),(384,1117019164310978670),(390,549489738181656602),(391,16108044399),(397,1121528812528042168),(398,7084067673450014531610),(406,576527830231138359),(407,126453501845520),(409,1085494518219407561),(412,14765252761),(415,3947959048583220944910),(416,5313018107287874822170),(418,2028466290842674116885172300431366),(421,9187573050424696651975),(423,680106769611423799),(426,4353724365611158724633),(429,55616786528941771397922950),(430,1053909390396850243),(431,70726329821487465503121425),(433,74962367014719950362837190),(436,16241320039),(437,1085454382084399137),(438,1121529914053157045),(439,9187523454194013405216),(440,2474746153001047640506682271023126),(441,495439944778072134),(442,36574175502955779451183151),(443,1286289),(444,495439394686681102),(446,9187573052624927908041),(447,8854941576133116870673),(451,409860003764289550),(454,355810211166109718),(460,12470512453668838203410),(469,1090000317138518221),(471,995415927863967901),(474,409870998880624657),(475,7859263322892843270280),(479,50033282474013),(481,136355683147854),(482,1085482419764977679),(483,531473140380483606),(484,9187433423992169906299),(485,531472590289027094),(490,13490135185),(493,1094498968695120058),(494,15638167753),(495,1058472916629209118),(496,1058432781837066270),(499,16241279009),(500,864777999538044961),(501,549489738181591066),(502,549489187821797402),(505,72544183234994528905068603),(514,121510733349021),(515,132502963200081),(517,16644980855),(519,4501523517975896342554),(520,8043618171432110120982),(521,968389382095683719),(522,1080992564033462302),(523,391830761847857166),(524,475412500584538248063121621023),(533,118210990121095),(534,35738087784496),(535,1121502420356202632),(537,15705358563),(538,16242229475),(539,16242262243),(540,1703969),(541,75264303281177234289287352),(543,8966176086146227085451),(544,16174547089),(545,136354877866095),(548,1044962122311319761),(550,1094498968695095482),(554,8855473078960982540406),(555,409860003831472150),(560,136355146301551),(562,133051108515864),(563,1085494518957547689),(564,1080993112984207494),(565,4243016880121228550169),(566,1117024664621220021),(569,38689574245281104958677018),(570,58034269048607881879306272),(571,14362001441),(578,1121529914053157037),(579,792727004046802990),(580,17594266632214),(581,1058470170803470504),(583,8121114734),(584,9187564044875917443246),(585,15436013646),(588,71032730754029767500349595),(589,133048558280751),(591,1085496168627699916),(606,1802273),(607,8892389113699881296052),(611,876498424405501562999670620242),(617,265729972281516054),(618,576527829895405623),(619,4243192539750297198647),(622,1121529913650340019),(631,67078330433646),(632,69520318880206195565912095),(636,4058644027621966602257),(637,134706416476340),(646,1035945572643561502),(649,702640711069573136),(653,67078129066094),(660,128655343706227),(661,576523981604741207),(663,481935743771074586),(666,414381199000559645),(667,14765531293),(669,7932820613957418115208),(670,119860459298963),(674,83015275634714),(677,16644964481),(679,15704932475),(680,8855274860649027862560),(681,7919771755),(686,126456320450662),(687,549504033309073455),(688,117570471193471488694116358),(689,1062978719844090065),(690,14315123789751604543522),(691,14942159955973048975366),(692,123615100291544634567647238),(693,16107184206),(694,262473513392659557448776220682),(695,265742616665235481),(696,414381198463688730),(697,990912324880752787),(700,12483256398),(701,127008022716551),(703,64878770217039),(704,680075981473701917),(705,8633553655887474974734),(706,64878770217019),(707,986399382491603098),(708,8966176093294126874824),(709,1080993118353596618),(710,1121514518809747640),(711,1035926881885814886),(712,1089976671128141934),(713,12507189738243388162054),(714,1080944184179867760),(717,1116991675178483841),(718,702641815480746012),(719,1116972981198831736),(720,136355146326136),(724,391843406298734618),(725,355825057190502431),(731,16644055118),(741,684627416971264024),(748,711652309243273249),(758,1040455772226838663),(759,64878904483950),(765,1053947878404218944),(766,864778000343892001),(772,86865042857999),(773,391845605254864921),(774,15704481846),(780,14630740022),(782,98968060395688),(788,13490462865),(789,66528171753532),(791,80273610948662),(793,837749804301860922),(795,128655746261056),(796,80273610948686),(797,14228332689),(798,508950193299922958),(799,247715573772009497),(800,70376663924795),(801,4243165518152532975642),(802,14698152093),(803,7084333437505344110614),(805,14698561741),(806,65893320006343494056796182),(808,1121529913046376658),(809,15704383542),(811,292759816382890001),(812,74962256289207962059456542),(813,549505682576826415),(814,1121530463943221474),(815,576527830432489551),(816,1094495119531794579),(817,1094503917571096746),(819,3357663223379967320081),(824,1121529913986040021),(835,136355683942519),(841,463901001343385614),(845,126458670014677),(860,70376663965806),(865,463901001544753174),(867,981902372550991895),(868,355820106770726929),(869,128655343706179),(870,1116998271307816990),(872,1103515514604019910),(873,941363929933275206),(874,8855301932278463569979),(875,16174424097),(878,2914851301864795004957),(880,126458670014664),(884,136354072633434),(887,16242262139),(891,136349106577424),(892,133605361377478),(893,1080969473349263407),(894,16108011631),(895,544997684231815238),(896,131956831797359),(897,614061785242768743040991707167),(898,4722659247634904252433),(899,3800470679781707800623),(900,105561304514670),(901,73148867037286541061120032),(902,56220991170780567198687263),(903,1094503917638443206),(904,211686776753045521),(905,8486484160886587252763),(906,950357939344203914),(907,126456723071040),(908,136351925149754),(909,265729972281516046),(910,72541305137525238052282400),(911,265729422391386126),(912,74962034730089907481411631),(913,576525631207882811),(914,128657491705979),(915,136354878636151),(916,409860003831472142),(917,132506856513737),(918,16644751479),(919,16644882551),(920,517963990832963606),(921,1094477525801844870),(922,136352327385145),(923,136355885252793),(924,118211527385238),(925,9150566931049268863003),(926,702604427185627167),(927,102266997989522),(928,131951865372700),(929,12952387614),(930,7932820615056929751176),(931,16174882976),(932,50032745603101),(933,118210788843655),(934,14631256187),(935,864771402066083904),(936,1044962122310992040),(937,7895918115853844078606),(938,481935193209790493),(939,133605092483219),(940,16643973198),(941,576527830633791543),(942,117660630048832),(943,117658348347422),(944,981886983951990811),(945,481917598876016666),(946,36876185511350615042121759),(947,119859653337152),(948,136350046019614),(949,131951999442974),(950,105560700477504),(951,131954281144384),(952,355820107844632593),(953,10670784566),(954,120410952876179),(955,1117025761380720704),(956,136352327721024),(957,126458267320520),(958,1094504467595583658),(959,1094498968694907027),(960,1121511769560793211),(961,8043618172539675197472),(962,131951596937240),(963,1121529364297343187),(964,71637378225854510466957447),(965,1058466873409265803),(966,1094506661450473502),(967,126454441304094),(968,128653464559646),(969,7084234306634415071249),(970,4501298320399858393117),(971,1053928081825734717),(972,105560565874735),(973,282270278373169389826809610246),(974,12483256374),(975,14698422429),(976,4058747614811778531342),(977,126456320417850),(978,120410483171473),(979,8486340030308973068315),(980,131957100232815),(981,4722659249284708556825),(982,594267438040075142523951243289),(983,35737886261277),(984,4501487472134567878682),(985,58034269215274599438303254),(986,33249260316405307319509009),(987,517946946456313882),(988,1085496168627437740),(989,16174547101),(990,1035947767102824487),(991,1121530463137849543),(992,1080950779504091151),(993,3357663238224448061471),(994,136355885252797),(995,102265050898493),(996,9150639008432972570679),(997,1035947769317416999),(998,58034047701203540477452312),(999,4390617853758443618327),(1000,13959930001),(1001,4501523500931586908202),(1002,1094501167718375624),(1003,119857371635742),(1004,8080538682834816122944),(1005,32438948716573),(1006,9187573052624927801524),(1007,837737155957760015),(1008,9150639005139001606187),(1009,9187559539076595622088),(1010,50031738896413),(1011,4058747597217444741134),(1012,14765531281),(1013,129207784136843),(1014,544971292731113504),(1015,481935193209561117),(1016,463901001410535438),(1017,16174522521),(1018,13423083677),(1019,544971293066715168),(1020,102264782938136),(1021,36876591447815424003498039),(1022,136905372786869),(1023,1121529913650462901),(1024,4464643520833666670617),(1025,576527830432440367),(1026,1532033),(1027,102264246067216),(1028,1080959577744744497),(1029,15704383535),(1030,1094503916833038551),(1031,1094495120404332698),(1032,9039999091788108751027),(1033,14832853192),(1034,8966158071747718054092),(1035,864776894657568827),(1036,9187523450897290502204),(1037,990912328974876819),(1038,16712007797),(1039,14765252759),(1040,1121530463741853896),(1041,120960239001757),(1042,70376663900207),(1043,120410617782426),(1045,1802321),(1046,968388829588406417),(1047,16174973137),(1048,128107333427404),(1049,995413728840712327),(1050,8154429270512010625174),(1051,136905439903956),(1052,990852396463243334),(1055,1679520),(1060,70376663924827),(1064,3357573164031870754841),(1065,391843406298734606),(1067,576520132038713373),(1068,133605361377430),(1069,133605831188693),(1070,1094498968963555482),(1071,120410617389210),(1072,648548036309671951),(1073,783705503623798799),(1074,133605092409491),(1075,14765236377),(1078,1058466323184050376),(1080,1099011915513651410),(1084,16107872413),(1086,1085497268072095913),(1087,75264524642109967161622680),(1088,1121528813870252208),(1089,126456723005504),(1090,8043325401174662144032),(1094,711654513233231905),(1095,9187573055923731357870),(1097,14765203601),(1099,1121528814205984976),(1101,102266997989527),(1102,126458467835994),(1105,136905574195431),(1107,3357699267022003896351),(1113,136905439903965),(1115,1121529364297343197),(1117,1094495670428213395),(1118,549502933797789788),(1120,544998782937866269),(1123,508942495980584992),(1124,1941709),(1126,549502932388159548),(1128,4501415417289309044767),(1129,9187573052624995147950),(1130,136905372541043),(1131,14228742344),(1133,15906537672),(1135,4501275802401184669725),(1140,136904701657257),(1142,1117019164310954048),(1143,1058466873409683661),(1145,1117026313418997970),(1146,13758898335),(1147,136904768495769),(1148,508942495779250208),(1151,391843957598208031),(1152,1058466323049701515),(1155,1121528813870399662),(1158,1117026313418735794),(1159,986403230916862106),(1160,4722888963654446178333),(1162,355801964828901393),(1164,133051511136286),(1166,133605831123122),(1168,75264192600716640523985070),(1170,508965587872342045),(1171,136905439715529),(1173,118211594150041),(1175,103916332540050),(1176,1121529914053157077),(1177,120960507445393),(1178,3357663238223441420305),(1180,132505983516829),(1182,14698479776),(1183,7449927734),(1185,9187564044875917402320),(1186,1085495067773624465),(1187,11744493598),(1189,133605361377485),(1191,1085495067505336481),(1192,1089990971021230278),(1193,544998783004925981),(1194,120960977551507),(1195,70730204065628346663690270),(1196,1044962122311000233),(1198,1085494518957547718),(1199,1085494518957662409),(1202,409845160357371918),(1203,127008761233447),(1204,127008023060630),(1205,8966203116541158547657),(1206,132506990485703),(1207,132506990485680),(1209,133605092925590),(1210,127008022667399),(1211,1085495067505336465),(1212,9150679564477508780242),(1213,1094504467595583690),(1214,1085496717980950733),(1215,127008023134409),(1216,74962366992199751793229870),(1217,97318457368710),(1218,119860794843274),(1220,118211594559689),(1222,74962256293718159831400582),(1223,127008761258150),(1224,8966180598543021744346),(1225,127008022642823),(1227,118210788909194),(1228,16175038676),(1229,36876296263881447094837295),(1233,1094498968359354514),(1234,1094498968963571890),(1235,1094498968963571893),(1236,8966135553749580988562),(1237,869283249371987984),(1238,14228390033),(1240,1040455772025503878),(1243,136903225057464),(1244,1040449725651320982),(1245,968361341193633816),(1247,1040449725651321031),(1249,8707921672960638042284),(1253,73450951463264431780536494),(1254,1121528813870399654),(1257,1121528814205796553),(1258,129207784546474),(1260,711647911263723535),(1261,86871082655759),(1263,355810211233259542),(1266,508942495175147549),(1267,1117010365802012700),(1268,8855274911783164182555),(1269,1085496717980573866),(1270,119861129699418),(1271,864777994169081871),(1274,810742502202261534),(1276,864790096045736000),(1277,1117026313418776754),(1278,1094503917571063974),(1279,1035945574924869696),(1280,1094503917638443174),(1281,995415378779332754),(1282,132506722140336),(1283,1053962723422060682),(1287,119860995817628),(1289,119860257620124),(1291,968389379210018962),(1292,14228791441),(1294,1085496717980590253),(1295,995405479415865374),(1296,133605831123152),(1299,1116991675178483832),(1300,1121528814205984944),(1301,1049465722005807314),(1302,102814940921886),(1303,15436013683),(1305,132506990280849),(1306,990912328639144093),(1308,1121530463943221479),(1309,711653963477475462),(1310,544998782937817117),(1311,124806650757288),(1312,1121523315976298665),(1314,8855491117550761377904),(1315,1117012564825276509),(1316,132505916407953),(1317,1099011914909573335),(1318,133605361377415),(1319,508965587939500061),(1320,1044962122311098536),(1322,9150296692529155244062),(1323,16242131067),(1324,1035914781552861214),(1325,1094501713648107550),(1326,1040418382992457758),(1327,127004197216286),(1328,4501550552768135569437),(1329,810742502202212376),(1330,1053941280395296874),(1332,98967590600782),(1333,128658296397871),(1334,981870484633411611),(1336,9187564043226314031272),(1337,4058499894839288782865),(1340,963853886832238615),(1341,517946396499173398),(1342,1053944571010342955),(1343,14430126103),(1344,517946396499173414),(1345,711654509138894875),(1347,117657944973335),(1348,614061785242755238289490698271),(1349,1094502817254269129),(1350,1094495120404390089),(1351,1094502817254269082),(1353,391843957598109727),(1354,968389380619190406),(1355,4722875425365692973103),(1356,4722659249834464370713),(1359,136905372786872),(1365,463918595744325646),(1366,13959946393),(1369,1058470171944280203),(1370,995362595643334716),(1374,9187573052624927580329),(1375,35738154893344),(1376,35738087784480),(1379,508942495980576800),(1380,101709188136992),(1381,101709188128800),(1382,15705260155),(1383,1116978473857392668),(1384,85767141990461),(1386,13960224925),(1388,58033752395643783844462623),(1391,133601266884638),(1393,1121528813870096557),(1396,15435948079),(1397,15436791927),(1398,1085496717980688557),(1399,4464621008333423632416),(1400,16107036719),(1401,1116971876787626000),(1402,1062978719373934731),(1406,8855419025868774957083),(1410,47757882928914488057135135),(1412,3209999211442194341917),(1413,711631420401696798),(1415,136349911801884),(1416,65893541556477990894166048),(1417,134702188298408),(1420,131953878589552),(1421,837719562094108699),(1422,1085494517749383337),(1423,1053963273782313099),(1424,409863302299230222),(1425,136905506594969),(1426,131957099815024),(1427,8154420235271450837128),(1428,131956026073200),(1431,1080962878159519856),(1433,864793391291850816),(1438,8892353066758370107560),(1439,136354072551514),(1440,1053944577990287390),(1444,128653464657950),(1445,837756396002205711),(1449,129203220439070),(1452,16241868923),(1453,136351925067834),(1454,119856432111632),(1455,126458467934310),(1457,981886983549706264),(1458,136355548946544),(1459,126454038716440),(1460,119859250683958),(1461,136355684073591),(1467,1035930177131700295),(1468,1089973374606598168),(1469,981886983817895994),(1470,8043492068451037167649),(1471,1080966173405634672),(1472,8855148809891132743705),(1473,4169428079254035374094),(1474,65893320060416381432594490),(1475,4169428079254035619857),(1476,69520097465217072086073391),(1478,8633724803119682150415),(1479,8855148809893817745441),(1480,1094492920441208988),(1481,1094501167986827464),(1482,1094495670428688586),(1485,15705358447),(1486,391236206129603897594650820632),(1487,981871590654828571),(1490,1080983769819603056),(1491,1117026308049682566),(1492,126456320352314),(1493,837756400364281871),(1495,72541378996559127129620510),(1504,1035948325248606408),(1506,9187568551772603121808),(1511,990912328639283339),(1512,88515048595504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d643c0839f0791 0xf263a6811f069a 0x18f23c0c5270be5 0x2c6440385790fbe) (w 0xfc41cf89991432 0x2d64041874d083a 0x6840bd45798792 0x2043f5849908a2)) (q (w 0x10c438784590cc6 0xf241fb895502ee 0x1d3408f85790632 0x122a041cb590106) (w 0x203421941778ffe 0x38c156823b134a 0x5f21e4c3a107ea 0x21641a98095149a))) (q (q (w 0x8ec15680e3101e 0x13a426f84e30866 0xe841e483fb0a72 0x20621e4c5410a4e) (w 0x2952228c2c30a4e 0x1f9224cc62507f6 0x1f40d745798482 0x187c287860e8c7b)) (q (w 0xe420083ff102a 0xe43af47df8ebe 0x1fac3c887088fd7 0xac50f881305d2) (w 0x212425787428057 0x204c30d863d0fd6 0xac3098a5b0992 0x1e343ef851a8057)))) (q (q (q (w 0x287c015851b8c46 0x287c3b582568057 0x188c2ab802b1232 0xac45b84988e13) (w 0xb2451644998e12 0x189c51e86110932 0xac3128709116e 0x8342f488130c36)) (q (w 0x126616d86108057 0xb14384ca830f6d 0x204c30d82db0c22 0x183c312820d0bd2) (w 0x1fae3c782568f1b 0x95c40cc4b304e5 0xac30f8369143e 0x1842414c78d00e2))) (q (q (w 0x184c16488290e12 0x186c312860f0f1a 0x1c2610685e91026 0x132431e8a1f0fd5) (w 0xac370850d0e12 0xae50f87090a36 0x16d2286c4b10bad 0x16b228dc5bb1556)) (q (w 0xfaa1afc67b06be 0x2a0c2f9463d81d6 0x1c26536868901d2 0x2f41a0c3410cdd) (w 0x5342d6478d8912 0x5342dc47eb8cd6 0x2c6c33945b98d3a 0x20ee0348b209053))))) (q (q (q (q (w 0x20f618c836313fd 0x210631181470c05 0x1a62102c3470409 0x9142a745d98bb2) (w 0xd9c44048438dde 0x10c404d43679452 0x211e0a68710908b 0x10c41918997131d)) (q (w 0xe7454a891c9097 0x213e16186a6909b 0x2cf225fc97d097d 0x9bc12b485582f2) (w 0x8344114869837e 0x21ae1c081129047 0x70a437c5270d01 0x23b412b41c38afa))) (q (q (w 0x21ce38d85f48afb 0x216243ac3d51025 0x70402848778126 0x1c42be487b8282) (w 0x66425984448afb 0x28a40d38a70888b 0x1f8c50c4887939a 0x54c2ef85bb07aa)) (q (w 0x17fa25bc4b702a2 0x1f8e212814113ca 0x17fc3f184b713c9 0x5041b744b78806) (w 0x12dc373874708c6 0x100c40985ff0592 0x163a25bc2e900e2 0x281424f8497035a)))) (q (q (q (w 0xc4c417831113a6 0x118c28c84f50a3e 0x53431144f58542 0x183a2c7c6a30b7e) (w 0x2d7412b46e78fd6 0x1fcc3c947e3829a 0x1fcc2d147938b62 0x1e4e3c9814b029a)) (q (w 0x100c3f184a70b69 0x5342e18505029a 0x1e4c2c786e700e2 0x1c432f47e38bfa) (w 0x1f8c3bc86990a4a 0x100c2dc87930b1e 0x3d41f645b98bfa 0xb2e16586a087db))) (q (q (w 0x1ad431282750b81 0x9d610882748fc7 0xc5a3f5c403083d 0x22264db851d077a) (w 0x1092445c5250bb5 0x17f40a08891905a 0x226642482c6912b 0x95a44fc3d51279)) (q (w 0x14941e0807113ce 0x228630184a705d2 0x21c428885530c01 0xecc45088210be2) (w 0xf5450785f90772 0x8bc02881411126 0xba41b58603058e 0x17be27f85ee845f)))))) (q (q (q (q (q (w 0x17bc410c4a70bf1 0x19b400845ef8c0e 0x5cc04382670cea 0xab42448219049e) (w 0x14c402a82ef055e 0x167a008c5590586 0x268a043c0cb0192 0x2b020b9c3a105c6)) (q (w 0x213c177421984fe 0xbbe28286a70a82 0xb8c17287e108f1 0xd4c37881730852) (w 0x21c08283f90686 0x15341d088590192 0x30c28880890a8e 0x1082043c5050a16))) (q (q (w 0x30c28880890072 0x504043c0870a16 0x21e0ac808682e7 0xf364d883cd1345) (w 0x5cc043827f05dd 0x141417182df0d2a 0x5ce2828627010f 0x280417283291305)) (q (w 0x1b444af42ef8e1e 0x11e624f8317066a 0x215426c892b0429 0x1164177836d1146) (w 0x1a10aca9f035a 0x8542258491043e 0xdb454f82ef035a 0x11644988a0508b2)))) (q (q (q (w 0x30c2888089010e 0xdf423c40878a16 0xd9c49888a3062e 0x28fc4e6421588b2) (w 0x8a41734007800e 0xdb40d68007043e 0x14440448215153e 0x21c14f850b0186)) (q (w 0x1de41198a88835b 0x8cc381421590d2 0xc8c1d742ef8ef2 0xe8437c882707ea) (w 0x39c07a8607167e 0x1a9c0a6801101c6 0x22411282230b86 0x1bc404386270a22))) (q (q (w 0x141428580c30862 0x8540294011835a 0x150421886f10022 0x142c06185470a9a) (w 0x21c28281ad0c4e 0xf6c18b40118412 0x257c0db87e113aa 0x85413782ee842b)) (q (w 0x30c28880890a9a 0x6b4313829f0a16 0x4410480870a0a 0x2454362421580a6) (w 0x269c0a68b3f01ea 0x88c2e18a270d4e 0x8541128221043e 0x30c28880890022))))) (q (q (q (q (w 0x14140d686270a16 0x9ac5604011810e 0x2cfc16e86a708ae 0x6b404385050c4e) (w 0x24bc2704215897a 0x594523426b8f8a 0x2cfc2828547061a 0xc0c39f89fa84df)) (q (w 0xe4c1d2826b04de 0x144404483db11e6 0x4414f850b0186 0x21c3138b3f01ea) (w 0x179a135c1ad0a0a 0x211c54c85c31126 0x14c13586a70586 0x2cfc07a8541042a))) (q (q (w 0x21c28281ad0c4e 0x26a404d83f4842b 0x144404482150742 0x26e14f850b0186) (w 0x8561d0887707e9 0x2c7c10a8a4d0b3d 0x141428880890742 0x85628580c30862)) (q (w 0x170a135c54d09f1 0x189c1bd826b071e 0x10c437886c5068e 0x2cfc282850b0186) (w 0x6b4043809b042a 0x4600884c484d7 0x85459f84bd08ad 0x14140d686270136)))) (q (q (q (w 0x111c1ec80a9010e 0x1444044826b0022 0x151c3b240118136 0x141421886f10c4e) (w 0x21c04d8215167e 0x30c0088393035a 0x14140d686c50a16 0x21e19188128023)) (q (w 0x22400880390df2 0x4628580c30a22 0x1cbc28784f51025 0x226c272409b8022) (w 0x26c01c41ad8a3a 0x142c06185110112 0xe74279808c8137 0xf4a10ac317011b))) (q (q (w 0x6b61ce84f3035a 0x1f5204dc09b0839 0x1dea135c82f0712 0x9ac04d426f9312) (w 0x30c28880890022 0x7fc1e440118a16 0x1134219880d0806 0x30c28880890742)) (q (w 0x26e287829f0a16 0x2d9a0ffc3bf0bfd 0x58434f861f0f56 0xe4c0ff853702ae) (w 0x150420e842104de 0x22404d80390572 0x143c28580c30a22 0x30e3df83ce8137))))))) (q (q (q (q (q (q (w 0x6b61ce8a2b0359 0x7fe18b834b079d 0xae61e784470899 0xf3c15c84470efd) (w 0x165c27684c68573 0xd241a38567068a 0x283c1dc851885df 0x8ac212430d8842)) (q (w 0xb8403d43458842 0xd2605780b080f7 0x19f21a5c2070b21 0x1c414b43678502) (w 0x1a942f285c102aa 0x1a942f28367040e 0x58c0ca4297840e 0x1a941f3838f084a))) (q (q (w 0x19943858297040e 0xd9c10386a507ce 0x65610386a50bca 0x189214bc49b0cc9) (w 0x1ad4371815904ea 0x81c03886a50c92 0x6541a281690b82 0xa5c1a58a5707ce)) (q (w 0x279430243678cca 0x1bcc52b83e70806 0x199410386a506ce 0x1f8a1a5c2970696) (w 0xd2c449842102b2 0xf9c03886e30c92 0x1bcc1098195052e 0x199410386a506ce)))) (q (q (q (w 0x2dc1b8407b80f6 0x1c454c40b7872e 0x1124440419585d2 0x5ac212420788b2) (w 0xb5e57182d6852f 0x168a1a5c0eb0be9 0xff431e436786ee 0xdc628084ee86db)) (q (w 0x178425585230bce 0x9d42e3437d8bbe 0x17542e4814102ae 0x11ec33043978bba) (w 0xffc4b68a1711e6 0x1be440688130742 0xdc4290807b1116 0xdf440c85e705c6))) (q (q (w 0x12cc32043718bbe 0x14042aa82dd0b9a 0xebe1fd842086fb 0xb0c56085390282) (w 0x179c2aa85d304fe 0x177c2e885e706fa 0x9ba1b8c3710ff2 0xdf620e8999073a)) (q (w 0x138c04a813d0199 0xe8442c8a4d068a 0x13ac03d837d0072 0xdc62f3837109d2) (w 0x25c1b4846504ad 0x12c41b8842106fa 0x171a1b4c5df0bae 0x1ebc0c185d302ba))))) (q (q (q (q (w 0x4f42e343bf8282 0x2a41df85d6827b 0xe420185c510b2 0x25144ef85cc8793) (w 0x5042eb83c90b46 0x4f401c88590152 0x147c01c827d10b2 0x1a6c23182a10e8e)) (q (w 0x4f61b883690dc2 0x204a150c6f90071 0xecc1508951003a 0x171a00ec41d079e) (w 0x5742d182a18cce 0x50446085d302da 0xe403d88b70bce 0x83440985c50bb6))) (q (q (w 0x1074212801d0646 0xa8200ec13d0bae 0xe3c2d185d702ba 0x11943e68141003a) (w 0x179c03d83fd09d6 0xda625a83968543 0x14c17089350ba1 0x55c2e985c706d2)) (q (w 0x106c15085c50a6e 0xe3c2d185d70282 0xa862f38555003a 0xb242e882db0ba5) (w 0x10242e2862b058a 0x179c150842107f6 0xa8603d801d105e 0x24d432b82730ba1)))) (q (q (q (w 0x14dc0ab85d30b8e 0x168c2eb83bf0b8a 0x10840a0801d071e 0x1e1c13e83d30152) (w 0x4f41508a9f116e 0x2f3c0fc85ca8543 0x204c1cd83d30052 0xe2441782a10bb6)) (q (w 0x176a150c01d0706 0x175c2f08287020e 0x207c3bf8a16820f 0x41c21883db10b6) (w 0xe741e983cf0632 0xdec41783890542 0x178a00ec13d003a 0x17442e9801d158e))) (q (q (w 0x41e17285cd05c6 0xe209ec8690bc1 0x5cc03d808d102a 0x2362e78b670a16) (w 0xe4150ca8d1025 0xda45ac81f686d3 0x207c212883f011a 0x504172813f0b9a)) (q (w 0x1c400e85e3020e 0x175a046c2e30252 0x6ec2e94107894e 0x2d9c331813c86e3) (w 0xb942e6821306e2 0x171416087b700f6 0x12c02480f716c6 0x173c04680e3020a)))))) (q (q (q (q (q (w 0xb8c2e885d300e2 0x12600e85e3020e 0x2365bc880f16c5 0x1784331832d00f5) (w 0x2343f885df067e 0x175c2e688090b9e 0x1ac0368043008a 0x41c024805b008e)) (q (w 0x174c038801d0bc6 0x172a021c2e30ba2 0x26c03d857b0eae 0x21645b140498a16) (w 0x1242af405b96f2 0x178c17285cf0b9a 0x16c2e885d3003a 0x10e17180431376))) (q (q (w 0x742f181070e45 0x173a024c07b00e2 0x174403d80490a16 0x1440a683668093) (w 0x16e02185c70ba6 0x114422f88130071 0x1c41b7406b87f6 0x174c2e882c300b6)) (q (w 0x286410e85a280db 0x107403681ad118e 0x16c2e885d300d6 0x12600e85e30092) (w 0x174c035c07103d9 0x16c2e885d30586 0x2d9c12b40498092 0x742f1810700e2)))) (q (q (q (w 0x1eca024c7f90092 0x171c42c84030152 0x157a02dc0390086 0xb842e785cd01e6) (w 0x10c2e9801d0bc6 0x16c036c4650092 0x236201803880b7 0x216405482cd0bad)) (q (w 0x171402880e90bb6 0x23402480430b8e 0x9ca02dc05b00da 0x12a4139406d84ea) (w 0x17542e4806c811b 0x2794139406d8bba 0x1b42d183770b8a 0x10c2e385d300e2))) (q (q (w 0x742f18049011a 0x10e02d84210282 0x12602f81b90305 0x2e7202dc2db0085) (w 0x1b60a0816d02ba 0xda4046c4210a6e 0x175c02d85d10086 0x10c04685d681e7)) (q (w 0x2f12046c05b0ba2 0x15e42ed410786ca 0x18a41bb88130b8a 0x3cc03d808d020e) (w 0x16c2e880430b9e 0x2b54036408d803a 0x10c2eb808d084a 0x176a036c05b0ba2))))) (q (q (q (q (w 0x17142108813147a 0xc4c15d887902da 0x16c2e88043003a 0x113a046c06d0bce) (w 0xcd419d8739038a 0x6b602485c6827b 0xe4441f88f50282 0x23450c85a3027a)) (q (w 0x16c2e8807b0482 0x173c03685e70a0a 0x175c253837b0086 0x168a046c01d0bc6) (w 0x5040b6815d035a 0x129c04683690842 0x10c00e85e30bae 0x2b403d408d86f6))) (q (q (w 0x2342ef84a501e6 0x178c2ad805b0ba2 0x7603685e7003a 0x171c073823d0b9d) (w 0x10940b285c502ba 0x7402d85d10086 0x176c1c9853480db 0x1224054885907a6)) (q (w 0x10741fd806d00f6 0x5742e380e70282 0x7421281650b8a 0x7602d85d10086) (w 0xaaa036c9fd00f5 0x2361208a8103e2 0x177a079c9a500f5 0x17c337413d8a1a)))) (q (q (q (w 0x17c36241ad8b5a 0x1f6c30041b98b86 0x71612186210fe6 0x1b8413d80b30111) (w 0x66421089391426 0x71424885e10dca 0x13241208345086e 0x7bc2a0807d012e)) (q (w 0x1f82059c6ed0cf2 0x7bc34780b30aaa 0x2ce2ab807105b6 0x10841a287f30819) (w 0xa6434882f7107e 0x1c416d87190aae 0x17ca0e2c0b3037e 0x1084344893904c6))) (q (q (w 0x29f42ab8691068a 0x7142e882df0c22 0x1c416d80b3037e 0x1b841b488b6838b) (w 0x7c62ab85be83db 0x188a11ec5570cf5 0x2bc02d42438aae 0x184202dc0b104da)) (q (w 0x5742e885af0692 0x201453e816b02da 0x50405981bf00e2 0x15542f340b3838a) (w 0x716038816b037f 0x2bc155c5550cfd 0x7140d786f70162 0x1c40a0815d012e)))))))) (q (q (q (q (q (q (q (w 0xaee057801c838b 0x109219fc54303f5 0x1a42db4367812e 0xd9e1e28367035e) (w 0xd9c12180690ad5 0xdbe29b807086cf 0xaac37b87b5035d 0x1f9a1b8c0b30a86)) (q (w 0x13240d943978a86 0xbd41b8807d05ee 0x6ce0e2807105be 0x19da17ac5550dd5) (w 0x10dc248868d0fa6 0x2cc29f807d0992 0x7bc0d98805057e 0xb4c16f872086e3))) (q (q (w 0x1082169c0710b36 0x20bc3aa86e907fe 0x7a416a84c30c0e 0x201438c85b705a6) (w 0x6cc17a807102f2 0x6ce1b885550de2 0x57430388df035d 0x14fc2aa81b302ca)) (q (w 0x1c6415f80b300e2 0x1c7a0d9c80506e2 0xb4451941e980ba 0xe3c038816d0846) (w 0x5b40e241b38366 0x155439041c580e2 0xb4603882df05b6 0x1cac168820d06dd)))) (q (q (q (w 0x2cc155839705ea 0xb4603882df06ce 0x4ca169c0b3067d 0x10841c78939111a) (w 0x19a430780f5084a 0x15bc49c85fe85ab 0x187c34685df0842 0xb4c3de82d50332)) (q (w 0x96c26484370922 0xc0c168807d0532 0xb6c16f8367038a 0x6ce0f780710366) (w 0xb7c30f805d04c9 0x10dc24881b30412 0x7bc038807d0992 0x10dc24880d105b6))) (q (q (w 0x8cc0f7807d0992 0x8b20e2c0710366 0x1c40d981c50332 0x6cc104854303ea) (w 0x2aac04440b38166 0x716273807a8367 0x28ca059c0b305a1 0x17c2119c0710466)) (q (w 0x77a0f4c5ad03d2 0xa1c03d42658292 0xb462ab8690850f 0x59412187410e36) (w 0xb4e038814102ba 0x71216ac5570dd9 0xcfe1c98429099e 0xd9e0f8805d0485))))) (q (q (q (q (w 0xb4a1b7c2df0c1d 0x2cc0b6815d06ce 0x7c4121805b00e2 0x5040b5816d02ba) (w 0x16e059823d00e2 0x4a44f487630d21 0x5241a442d38aae 0xb6c16982d486e3)) (q (w 0x1d0403882df0486 0xb4e059805b0382 0x20fc21282f71061 0xb56038829911ee) (w 0x7c416a83710f09 0x16c16f824305a6 0x1c4059854b047a 0x2bc1b3813480b7))) (q (q (w 0xb7c12181f10292 0x1d02059c23d00e2 0xb4405981c10ade 0x1c416f824305b6) (w 0xc32059c785047a 0x22dc21a842505f6 0x96c21089390992 0x1f602d80b300fa)) (q (w 0x168c2e3826d0161 0x5740b68141003a 0x90a058c07d00e2 0x5b40a083670396) (w 0x1f404b807102ba 0x1c6c33440978162 0x17c43078863100a 0x5b40a081ef012e)))) (q (q (q (w 0x1f4038815d02ca 0x16dc13286f680fb 0xb7c0d78425071e 0x152c0df82ab00e2) (w 0x2a2c409409780fa 0xd240d740b18072 0x5040b6815d0dee 0x1c415581bf012e)) (q (w 0x264403d407d80fa 0xb6c21889c2812f 0x6be16d89c28167 0x1c20dfc0bd0111) (w 0xd6a0e5c07d0562 0x20fc50788330776 0x10a403d84d70112 0x6bc3a387f30166))) (q (q (w 0xaac0f7859b051e 0x21f440287190466 0x1c40b583450dd2 0x72c02d854b00fa) (w 0x135c1e780888167 0xaac2418429088e 0x1cec1f5807b0686 0x20bc10689910766)) (q (w 0x8a426184c112de 0x1ba40e583fb0166 0x16c0b5853f068a 0x152c03888050e32) (w 0x6c1ad40b380fa 0x166c14780db01c2 0xb6200dc07102d6 0xeec00d818d052a)))))) (q (q (q (q (q (w 0xa5c18b838f0976 0xb6c3a387f30842 0x5ac0598497092a 0x152c02d807100fa) (w 0xf140d985b68037 0xa5c17a86e106f6 0x5ac16f87470562 0x6c2a5807100fa)) (q (w 0x1c403e816b05aa 0x16e15d8a788037 0xbf203ec60b0b9d 0x95c00dc0710036) (w 0x2ce432807a80e3 0xb1430980e70639 0xe444940e18bea 0x6ce3ae81af913e))) (q (q (w 0x17f40a080e100f6 0x6c32040e180a2 0x1db422086a28397 0x3842fe81410396) (w 0x5040d7875e81c3 0x6bc117847683e3 0x5042fe814700a2 0x17f40a081f1113e)) (q (w 0x17f40a081b300a2 0x1db444c41b380a2 0x1440d986a3113e 0x7c600d81410bfa) (w 0x8a600d84a71091 0x17e444f84a71131 0x6cc0f881471082 0x6c0a085fd00a2)))) (q (q (q (w 0x227c3eb825683e3 0x17f402881b30ed6 0x6ce0f8801b0282 0x224a0f8c73d0d31) (w 0x8ce3a3822f8056 0x6ca11ec01b1091 0x17820d9c5fd0dae 0x148c35f42438a46)) (q (w 0x1b9212dc9df04af 0x154c34842658a46 0x384340428f8d1e 0xa561f9868081c3) (w 0x197a155c01b152d 0x52c2d142b18036 0x5342e342bb8b4e 0x1eda15dc2bb02aa))) (q (q (w 0xbec2c442d18586 0x214c41442d38862 0x1f5c03842d58f1a 0x2de07780b685b3) (w 0x3be4bc84f710e1 0x1ea17ac01b0659 0x6c391430d8efa 0xd2621887fe865b)) (q (w 0x9421adc01b0d71 0x6c3ad42518036 0xdc61d0807a86cf 0x1ea122c24500f5) (w 0x138403d4247848e 0xe8626f807a872f 0x1ea1dfc4e300f5 0x1ccc03d43c98862))))) (q (q (q (q (w 0xf662648436879f 0xbb2179c01b05e5 0x13241d642ed8036 0xf9e00d8516875b) (w 0x1ea1f5c01b0a29 0xe7c03d439d873a 0xe9e1d3807a873f 0x1ea1d2c3a500f5)) (q (w 0x13cc03d441b89b6 0x926124807a8853 0x1ea218c4c90eed 0x132421a4437901e) (w 0x111e2648836886b 0x1ea224c85d00f5 0x6c26a444b91e6 0x113e4a5807a889b))) (q (q (w 0x1ea228c97900f5 0x25ac03d44659262 0x120e387807a88f3 0x1ea24dc01b1221) (w 0x216c03d449f9302 0x12ee48e807a8957 0x22da260c01b10ad 0x223c03d44c78992)) (q (w 0x13564bd807a899f 0x1ea26bc6f900f5 0x132449344d991a6 0x2ae26480aa89b7) (w 0x2b21d5c4c90755 0xd8c03d40ad8036 0x137e45d807a86c7 0x1ea270c9a900f5)))) (q (q (q (w 0x197403d44e3934e 0x206040807a89cb 0x22ca0dac1b500f5 0x28e403d44e78992) (w 0x13be510807a89db 0x1ea279c90d00f5 0x293403d44f58b12 0x13e6525807a89ef)) (q (w 0x1ea1edc3db00f5 0x2a3c03d45019346 0x1456546807a8a1b 0x11ca28bc85900f5) (w 0x272c03d44738036 0x14c6331807a8a33 0x1ea29acabd00f5 0x6c382453995be))) (q (q (w 0x150626486868a7f 0x2d622a1c4c916d5 0x2e4c03d454b8992 0x15565c8807a8aa7) (w 0x2f122abc67100f5 0x2e9c03d45598992 0x102e264840a8ab7 0x1ea01cc03900f5)) (q (w 0x205403d455f972a 0x15be3ab807a8ad7 0xf0a26ec4dd00f5 0x13243c343c38992) (w 0x5600d80148af3 0x1ea295c01b0a55 0x132427d400d801a 0x1626500807a89f7))))))) (q (q (q (q (q (q (w 0x1ea148c29100f5 0x6c41245919022 0x1216242807a8b2f 0x1bba2cdc4c914ad) (w 0x6c38e459f8992 0x16de328807a8b47 0x1ea2e0c7df00f5 0x1f7403d45c5901a)) (q (w 0x172e3ff807a8b93 0x1ea2e6c01b1005 0x1dfc03d443f887e 0x178641e807a8bbb) (w 0x9d20bbc17700f5 0x212c03d42758036 0x1816422807a8bcb 0x11520fbc01b03ed))) (q (q (w 0x7fc03d44558036 0xf361e6807a83ff 0x1ea135c26b00f5 0x25cc03d460b909a) (w 0x6e00d88688c4b 0x59a15cc2b900f5 0xdf403d41678992 0xa86150807a86fb)) (q (w 0x41a1b4c36900f5 0x85403d41078992 0x2c6058807a842b 0x1ea0d7c1af00f5) (w 0x6cc03d44c99646 0xb4e169807a8367 0x1ea077c0ef00f5 0x2bcc2d8407b8692)))) (q (q (q (w 0x18f643a88928693 0x1c2320c6d50d21 0x13fc038464995e2 0x19765cd80708ca3) (w 0x1c232fc6fd00e1 0x143c03846618b3e 0x19961b88a068cc7 0xaba333c281157d)) (q (w 0x3ac1fe82c508e6 0x12b434743fd8a4e 0x102c03844738d0a 0x19f640580708ce3) (w 0x16a343c4af00a5 0x1424038469b82d6 0x1ad63d480708d4b 0xcb235cca2f00e1))) (q (q (w 0xb7c33546d18816 0xb143b946d58c1e 0x8b61168302858b 0x17c2181c1570c89) (w 0x224c2d646d793ca 0x183c0a181450b9e 0x1cb2371c5f105be 0xafc10546e58546)) (q (w 0x82e0a0822d05ee 0x19fc16d89530cd1 0x109450c820b0532 0x82e1fd8141035e) (w 0x19ec33986e50451 0xe3c44f83b90cde 0x16b410581411432 0x10940a185cf028a))))) (q (q (q (q (w 0x183c2f881410dc6 0xaac327420b85be 0x10941c7867b05ca 0x51c30782c904fa) (w 0x19ac0a985ad0282 0x8f2371c5f10416 0xecc17b892b0e5a 0xb9432784b5141e)) (q (w 0x18f433786731126 0x51c30781510b9e 0x19ac0a985ad0282 0x82e37185f10416) (w 0x1e7403842f782be 0x28c08d89328dc7 0x1b960a081c08237 0xbc1068079084d))) (q (q (w 0x19e43528482805f 0x1845c18677040a 0x149425382e50c9e 0x19cc1bd866f0112) (w 0xcec19a833d0e8a 0x834201867b155a 0x82c0a086e70fe6 0x1e625e82f70b5a)) (q (w 0x19dc33c848f0905 0x193c030865b040a 0x10bc292867f05ba 0xcec19a833d0ce6) (w 0x19ec1c884a70806 0xbdc2d680790416 0x19bc25e836506f6 0x1e414b820b0fe6)))) (q (q (q (w 0x1b428482b080f3 0x97c5c186790cee 0x1fcc1eb867b0112 0x8c17186690f3a) (w 0x16b403080bf004a 0x18bc172864f05ee 0x19bc1058079013e 0x4fc08b83388047)) (q (w 0x1e40a080bf0046 0x142419640238416 0x11602280470a62 0xfec33f862b08a1) (w 0x1084212883f1112 0x19dc022813f01a6 0x28c04483a91706 0x12d40308079013e))) (q (q (w 0x19e407b86450586 0x19ac3f9867b04be 0x82c172864f05be 0x16b417186690282) (w 0x1ce4106404585ee 0x1140628421084a 0x19bc011820b0282 0xea429583be8047)) (q (w 0x34c1eb87370112 0x8b419a86730532 0x109408e820d0806 0x50416d824b0842) (w 0x1e404f80a10146 0x1fcc33d84a70dce 0x19bc10582f70046 0x11608d80d88047)))))) (q (q (q (q (q (w 0x16b40a481550da9 0x28626d87f480f3 0x83445e833b1039 0x1e205fc42107f6) (w 0x1084212820d0716 0x8c2e7820b0282 0x1e657580708047 0x34e01182190cd5)) (q (w 0x3de33480231581 0x8c170853f0c9d 0x46e32b8272822f 0x22401184170c1d) (w 0x17c4a3864e823b 0x8a4339415580c2 0x1024417867b0806 0x55c21284210cde))) (q (q (w 0x1cb420580388417 0x1084201820b0433 0x2fc33c420b82ae 0xc0c339852509aa) (w 0x109421089390cf6 0x2e0a05fc20b02ae 0x127405f415582aa 0x55433b883f0102)) (q (w 0x19bc33d80390112 0x16b418184211272 0xaca05fc15706ee 0x55433b80bf0906) (w 0x19bc01c867b0112 0x83449c833b066a 0xddc2d683030842 0x10940508157084a)))) (q (q (q (w 0x1c2050c1570416 0x28bc33b866f0962 0x12433740bf8a42 0x59c20e85ad06f6) (w 0xd6c284808906ee 0x2fc050860f0046 0x82e5658a9e82ab 0x19a433580d30046)) (q (w 0x2fc0b382e10a6e 0x19ec3f984b50c9e 0x2fe0aa866f094e 0x2fc069c26d0305) (w 0xddc2d680230fe6 0x55433784a70cf6 0x19ba05fc0a10c1e 0x1520aac67b094e))) (q (q (w 0xddc2d6821d0046 0x59c29b866a82cf 0x100c394867282cf 0x8c33d81ad02ce) (w 0xddc33480a10c1e 0x5841a282d482cf 0x6b40b380230ea6 0x224050860f06ee)) (q (w 0x87620180388307 0x8744cc846506f9 0x59c05f81830453 0x60e1bb81ac82cf) (w 0x28430780230e52 0xddc2d6422d8cd2 0xdc41fa80e3122a 0x28430780230112))))) (q (q (q (q (w 0x183a14bc0bf0806 0x15920c1c0a10306 0x1541458289042e 0x15843f9867b01ee) (w 0x4d409980bb04da 0x19cc14b83c10306 0x19b43168675045a 0x19a4050860f0046)) (q (w 0x19ac33781670cfe 0x2fc10e85368177 0x60e32282d482cf 0xddc0d681670112) (w 0x183c01180bb02ca 0x8c0c140bb8142 0x2843078377035a 0x58408e85ce82cf))) (q (q (w 0xddc0d683c102ce 0x1c208ec0a10c1e 0x55410e808908ea 0x2fc050802305b6) (w 0x1fcc29280bb053e 0x59e32286730842 0x8c0d6821d0ea5 0x108405f80a10c1e)) (q (w 0x45a0b3c16706ee 0xddc2d680bb04fe 0x59c0b081650cd6 0x19bc11480d28177) (w 0x16b4050860f0046 0x2ec0b3816106ee 0x8c02440bb817e 0xe0425380a10c1e)))) (q (q (q (w 0x16b405d867b0cde 0x58433780d306ee 0x8c1bb85ad02ce 0x2d6a050c0a10c1e) (w 0x20c03840118022 0x34e27483ea8177 0x257208bc8530111 0xa0c53d416792da)) (q (w 0x8a61a5869c8307 0x8b639a83eb0d89 0x2c9a145cb9f0f6d 0x1fe1dd80db00fe) (w 0xbd214bc1f70c45 0x192402942b38952 0x25428b42d585ca 0xbde270809581e6))) (q (q (w 0x57416288cd0cd5 0x147c21280d5142e 0x2842f8860d0896 0x209c18b83fb0a2a) (w 0xdc4286844907ea 0x3cc12484f909d2 0x13e20aec43305ee 0xb1617b80f30b22)) (q (w 0x15ac317890102b9 0xdc428b882709ee 0x57617b80f30492 0xbdc08584f70369) (w 0x6d4255815c836b 0x24c28b415d858a 0x12c27b862f036b 0x12e1b8855f07ea))))))))) (q (q (q (q (q (q (q (q (w 0x183c124c4d30be1 0x2404082843f0cd2 0x13dc01180930c5e 0x24e1b885170152) (w 0x193c17084d30cd1 0x183c05085f113be 0x10dc1a9817f0192 0x13dc0ae80230126)) (q (w 0x24e33785170152 0x135c0ae80870865 0x71a025c0930096 0x19a401180a10c7a) (w 0x24e025812904da 0x2a7c451825d000d 0x71e110821f02bb 0x18ca10fc4a300e1))) (q (q (w 0x205a110c103020a 0x129403842c58f8e 0xd2e2018a34866b 0x19121a9c4a70659) (w 0x12cc038436582c6 0x14c3438b8c8703 0xefe5a480708777 0x1a021e0c11f00e1)) (q (w 0x187a162c2c50f8e 0x26c3d143eb8cc6 0xfbe1f78a028813 0x1c21d6c3ad0071) (w 0x2bc417e44178812 0x10be2a58070884f 0xe6221fc843023d 0xf2c1d8808b0b26)))) (q (q (q (w 0xd4033831f05f2 0x2c2a045c1350912 0xbe602986870966 0x8635580bd0041) (w 0xc1c02986871335 0x1a0c23886cb0616 0xec616d82dd0733 0x1b2c1b9840706b9)) (q (w 0x11c4183830505c2 0x225c35b4407895a 0xdec03a848d0fda 0xc141bc837306ba) (w 0xec434b8471060e 0x210c0874075895a 0x16cc03a86cb0a9e 0x11c42038209044a))) (q (q (w 0x43e171861480eb 0xc1c18283990b56 0x1d6354807500a6 0xbc2112c2e50c29) (w 0xe3c3e8435d8412 0xe6412685b28733 0xe663f985d500b6 0x514170871b0d05)) (q (w 0xb240ca43b180be 0x5b40b486970baa 0xec42d9838f084a 0xe6635483990bee) (w 0xc24185852d0ff5 0xc2418383ec8763 0xc1c18285aa8613 0xe661cc86550d52))))) (q (q (q (q (w 0x63c4e1410f821e 0xf6c18b8495097e 0xe6430a847905ca 0x43c03a86b10792) (w 0x1ab43a485f687db 0x2642558449024e 0x13cc18b824b011e 0x63c0ed81dd097e)) (q (w 0xc340b388871386 0x43c34183c9060e 0x185403a86b105ca 0x119c195408f8732) (w 0x13cc3c4861d1362 0x43e24b84950792 0x1d4425c84ef0065 0x23c267810f031a))) (q (q (w 0xf241cc861505ca 0x1d61f680750d62 0x1d603a850b0761 0x185403a82e30d05) (w 0x14cc18440758732 0x1abc28781ca811f 0x43e170868300ea 0x49e28b80e30a89)) (q (w 0x1abc08784b10d51 0x23c112410f80ea 0x59e1d88682811f 0x1952069c45301a5) (w 0xc2c182810f088a 0x1d603a86af0a1e 0x16ca087c6ff0d6d 0x1854030837b01fa)))) (q (q (q (w 0xc142d5837906e6 0x195435484a9060e 0xb84030c0750d66 0x43e041810e81fb) (w 0x1aba010c0210449 0x43c03a86b3066a 0x1acc357830b060a 0x1a0a087c0fd00ea)) (q (w 0x63e03082e10a4e 0x59a0edc21f0d61 0xbdc01040fd81fa 0x1a0c1e4808f0d5a) (w 0x18408780fd05c2 0x1d4359818f03b6 0xc1401c88388043 0x1aac354854d060e))) (q (q (w 0x1d6010850b0a22 0x135c17083230429 0x1adc3558075089e 0x142c28285110d5e) (w 0x8603080210a1e 0x19b2030c2c105e1 0x27541ab40218042 0x140412c82b50916)) (q (w 0x120c0d583a1038a 0x1b41e480050006 0x137417d836280eb 0xf2418984bb09de) (w 0x1cc587408f8906 0x12d411640fd967e 0x13a41ef80fd03ea 0x8d41cb82e302c6)))))) (q (q (q (q (q (w 0x76410482ff0a32 0xcc26181b70e2a 0xd8c4ea83830842 0xea401c85e5062e) (w 0x64c03a8393011e 0xf2424181ab08a6 0x6840298003000a 0x10a446b403380da)) (q (w 0xcc272845f02ee 0x1b424181ab0792 0xc5c01c83dc8067 0xb8410183db13aa) (w 0xf244d8848300da 0x23c1d440758066 0x27541ab80090a02 0x1b417082030a62))) (q (q (w 0x1d401983c91362 0x140404884508067 0xc8c1ab80090752 0x27542988317066e) (w 0x13b203ac0330792 0xcaa047c0750852 0x14c41ce83570006 0x1d4189803313aa)) (q (w 0xf1409a40918792 0x1074054814107be 0x127c1e9842105c6 0x11744ac832b0a02) (w 0xc344f58b130f12 0x12ac189803313aa 0xf241d080750976 0x3be047809101de)))) (q (q (q (w 0x62c2378a510a01 0x275418680ef0942 0x23c1e480750626 0x2754298853d0122) (w 0x25c20e40758792 0x13ba047c3c90ac6 0xad41ed40918792 0x12ec040809105a6)) (q (w 0x11fc1e48313062a 0x1d42048c075011e 0x25e12583c9031a 0x3be04888db011d) (w 0x28140d381fd0ea1 0xc444c783370102 0x23c23f80330792 0xce077809100ea))) (q (q (w 0x77a03aca190839 0x166c33840818296 0x2a4c01a879a811f 0x842d4885304f6) (w 0x16c40a486128123 0x2ea077c2bb0ba6 0xf2427940fd8dfa 0x59e0198acc821f)) (q (w 0xf242c480d3072d 0x9e411d81930a9e 0x1142069c50504ee 0xf2400483a50c16) (w 0x1bd40c08690831f 0x25a0d0c6a30cf6 0x263204bc24b08da 0x73404b84f3031a))))) (q (q (q (q (w 0xe744dc831113aa 0x63c23483c90a02 0x18944dc40979326 0xd840e78096834f) (w 0x69c1e4849508d2 0x13426a8993031e 0x27544c9818f02f6 0x1722026c3c9034e)) (q (w 0xf240d383510b96 0x62c0e8404d809a 0x162412382030346 0xe942ee82b9038a) (w 0x27544c9804d02f6 0xc02026c3c9034e 0x25e0f7870105d2 0x1c20bdc1ef08a9))) (q (q (w 0x27a4244418b8c6e 0x9c194806c831f 0xddc30140279326 0x19ec12682630b7e) (w 0x32c36086230bc6 0x264c36d80a9018e 0x14ec0d880da80db 0x2afa06dc09f02c2)) (q (w 0x6520d1c6a30c82 0x18fa0cac6a30c82 0x1b3a0d3c6231702 0x1e5435141ab8b52) (w 0x180c081862305ba 0x1a441208b7f01f6 0x1ec20d8c67b0212 0x1edc30286ed0a9e)))) (q (q (q (w 0x1904348809901c6 0x14c33d80fb0212 0x2dfc37e82f4836f 0x6aa0e7c67b0212) (w 0x40c31180e3036a 0x16fa0d5c1cf0cf6 0x188c5c781450c7a 0x3ec0d581b58c06)) (q (w 0x1f0417e41ab8206 0x42434886230e36 0x40c07d81b50c06 0x68c13382ac839f) (w 0x153c32086910912 0x6dc0d8867b0c0a 0x42404c80e3039e 0x3ec0da81ab0c46))) (q (q (w 0xf241ac40998206 0xe9c17b8437104e 0x19ec288850b0d9e 0x19ea07dc0990012) (w 0x3ec05241038a16 0x144433286ce81f7 0xe9c0e283c90cf6 0x240028103079e)) (q (w 0x3ee07d80a50132 0x14c20182dd0329 0x40e2f1862313be 0x1b0408184030369) (w 0x145c05480c90182 0x40e1d3809907ea 0xb52084caf1044d 0x6d4269419581f6))))))) (q (q (q (q (q (q (w 0x6d458441a38c06 0x188c34884030c06 0x1b3c1d3809907ea 0x2c640ca41038206) (w 0x6ca081c67b0206 0x20220cac58f06ca 0x178c0ca82f10c7a 0xb6c15f86a30102)) (q (w 0x14c3608623057a 0x19ec17082e30902 0x40c00283cf038a 0x2404c83a707f2) (w 0xe9c04c8009140e 0x2dfc07d80708103 0x6560d186228207 0x2020d1c34b0369))) (q (q (w 0x12d413941ab8a42 0x6de16d858e8363 0x69a0e2c28108d5 0x3041e941a793d2) (w 0x1b040d88070839f 0x40c0d5c1ab01f6 0xbc02241038102 0xbc02083f6805f)) (q (w 0x100c091812103ce 0x100c2b9809f02c2 0x6ac3488099032a 0x5941aa86a2805f) (w 0x10633d82410c8a 0x178c02081b5031d 0x3ec33d80bd005e 0x188c04081ab0d22)))) (q (q (q (w 0x25fc202402f8d9e 0x73c2f1867b034e 0xe8c08186fd07ea 0xbe0d58099005e) (w 0xbe01781090205 0x1063d480330e01 0x2bc403882e31749 0x1444022c053005e)) (q (w 0x206172867b0d9e 0x15ba022c2e50089 0x19ec04080450a16 0x206064804c808b) (w 0x1c204cc0a500e1 0x3ee017809f9652 0x1094081c3690841 0x48628886cf0213))) (q (q (w 0x3ea059c0c10165 0xcc18740fb8242 0xbc07d81218dfa 0x46c35140fb8cf6) (w 0x16c0b185bf02ca 0x188c07d81610cf6 0x178c33d87ad008a 0x1b6c07d814102c2)) (q (w 0x3ee0228623005e 0x1b0402f81b70269 0x19ec05e815f0b7e 0x190a08dc0450c46) (w 0x1a4436d80fb07f6 0x114311811b059e 0x3ee0b08421005e 0x36c018833d0849))))) (q (q (q (q (w 0x3ec36780c10a76 0xc6002816102be 0x52433d805b06fd 0x188c01885e30b7e) (w 0x1222018c377008a 0x188c017803115fa 0x1f0409b40c1808a 0x1a8c17e80db8c46)) (q (w 0xc457e80c11082 0x30601780450c46 0x16c05481691121 0x188c06080bd0d9e) (w 0xed42df40c1808a 0x180c36d86c10182 0x114311802f0062 0x28641c8402f8cf6))) (q (q (w 0x109441f89b70852 0xc60b582990546 0x2022c0210acd 0x842b440018042) (w 0x3ee01081748183 0x9d200ac0210029 0x84177411b8042 0x86010808a8247)) (q (w 0xb32045c6fd0131 0x1b0417186230346 0x2661b885170152 0x22e04c8b290115) (w 0xe409083471071 0x22c02686ed0d82 0xf5c18c80990db6 0x5d60b08a448117)))) (q (q (q (w 0x14c25a8099013d 0x168a04fc6c105c2 0x178c066828102ae 0xbe0a0802f0cf6) (w 0x108401780c502e9 0x29403680390066 0x22c1708053013e 0xbe04c82db0d46)) (q (w 0x280a036c1290e11 0x144413d408b875a 0x27e28585cc8133 0xf2052c4a506e9) (w 0x4a42dc40098012 0x5d614f864c807b 0x17f20c7c8730d01 0x150c03841a38f26))) (q (q (w 0x6ae18e8680834f 0x1a8434781810de1 0xbd401141b18cf2 0x7460a08644836f) (w 0x16f20ecc5970c41 0x4cc3888863013e 0x2baa04fc0530a52 0xbd20edca2f05ee)) (q (w 0xdc41fa41dd8a96 0x7d60a0883e83cf 0xa0c1f384cd04ed 0x5660ac834483fb) (w 0x1c2101c38d00a5 0x2ba4038421f8ed6 0x8b63c78070844b 0x2ea211acba900e1)))))) (q (q (q (q (q (w 0x178a123c88300aa 0x21042c7814b02be 0xbf2126c6a30c46 0x12d430b4259896a) (w 0x129c2ca426380a6 0x12cc02942678c72 0x12d4113427585ca 0xad61e485008547)) (q (w 0x2bd215cc4b10f41 0x129c36d41cd839a 0x1cd417942bd8d76 0x90440042bf8d32) (w 0x8c61188b1c859f 0x77200ac2130029 0x5cc03842d3853e 0x181c0a785c285df))) (q (q (w 0x136c0f6810685f7 0xbfe1e4875083db 0xc0621086290055 0x1a409b82db00d9) (w 0x18a421088130bf2 0x8c05782dd00a6 0xddc0a083010286 0x1092182c2df003a)) (q (w 0x87410684030156 0xc144468141060f 0xc160a0842105be 0x2ae10680ab0439) (w 0x180a183c3070841 0xb6c2d743098bde 0x5160a285c312a6 0x51431389530931)))) (q (q (q (w 0xfec21281ed0612 0x5160a083070842 0x14c05489db026d 0xb6c03682dd07a6) (w 0x8ac417802b0766 0x109421081450e8e 0x5040848141060e 0x1b415980da8213)) (q (w 0x2a416e82db00a6 0x10941c78301105a 0x36e31e81af0a42 0x8c0a083050212) (w 0x426182810902be 0x29e05383b707a5 0x4220a2c2dd04c5 0x5f4279410985be))) (q (q (w 0x15ec37041ed82fe 0x1d2a131c42b0672 0x28bc33042b3804a 0x15ec172805315d2) (w 0x261419288228603 0x32c00180f907ae 0x16c40a785f4860b 0x74182830b81be)) (q (w 0x39409f82630212 0x15ec21a80030602 0x32c15982e305ca 0x32c0a088910282) (w 0x50421281410206 0x1441bb80ee8007 0x5043fa85fc8197 0x10e419e80030212))))) (q (q (q (q (w 0x40c016887a8207 0x1c2016c0030212 0x4240654103861e 0x22c20940038006) (w 0x28c2108403041a 0xc06380d9000a 0x31c053802d0282 0xb400281410006)) (q (w 0x14431e85fc8007 0xb60e88109000b 0xbea028c0c90ee9 0xa8450c81070c56) (w 0x10941fd83ff068a 0x217c00e81410842 0x217c16283d3018a 0xa3417b408b8212))) (q (q (w 0x8840bf859d0046 0x38c08280f90fb2 0x14400181090116 0x167414680228117) (w 0x41407c87d90442 0x144001810901c6 0x3a051c08b06e2 0x54c0a88a630c7a)) (q (w 0x16740c48187030a 0x1092007c0510006 0x4fc02383d7121e 0x26b406f4047818a) (w 0x3e0a0800f008e 0x740a789ad0b61 0x3c2fa874f008e 0x50402880030212)))) (q (q (q (w 0x22c1cd80a30c8a 0x3e01680038282 0x108200dc2130035 0x20d4495402d8156) (w 0xc2c00e4047818a 0x1084084802d008e 0x5040fa84250282 0x6c3004047801e)) (q (w 0xa540a881390c06 0xa04155860280a3 0xcc3bd408b82a2 0x1a0411481ab073a) (w 0x8c00780510116 0x7450c838b071e 0x4240a081c1058a 0x2bc402382e500a6))) (q (q (w 0x11c1c782e500a6 0x11c0a08a190276 0x51c30840478872 0x129c0f840518be6) (w 0xb14145408b8ed6 0x6cc07080510046 0x1b94023800f0212 0x3c0a0802c80a3)) (q (w 0x42402380510bfa 0xb4c011400f8872 0x3c001874c808f 0x47c20185c48007) (w 0x3c08481b30e9a 0xe007854b0006 0x3e08480cf0195 0x225405482e10405)))))))) (q (q (q (q (q (q (q (w 0x1a64409869d01d2 0x17d400184390716 0x224c08486e50c26 0x3e084800f0086) (w 0x17f2021c6450059 0x4240a0800f060e 0x210404581b6801f 0x10841b4852106d6)) (q (w 0x504084800f084a 0x3e0a084250086 0x10e1a4814d0d99 0x3a016c02d0849) (w 0x52001c00305c6 0x4c13d400f8952 0x7fc189856a8027 0x1460ce8052802b))) (q (q (w 0xcfa051c04f0269 0x664383827b0476 0x2ae3928070814f 0x16da062c1fd078d) (w 0x1fbc2f840c7873e 0x1c2538b2e8193 0x1142bb40cb94d2 0x3c409b40cf8336)) (q (w 0x66c2ba800100c6 0x90453d827b050a 0x36649f86768003 0x103a062c0bd0189) (w 0x2dc2f5806d0246 0x166c284839500e6 0x2de05085f080e7 0x37e1618a3d0f6e)))) (q (q (q (w 0x19da07cc5cd0db1 0x19da082c67b094a 0x2bac32f41078962 0x194c0c084728213) (w 0x24c337412388c2 0x113423b4093817a 0x4ee0b380708273 0x1a5209fc2c5157d)) (q (w 0x53e368859b0ca2 0x54e35382d10cfd 0x59e0a084410345 0x2841a3836d161d) (w 0x445ad80330392 0x1c40a780330e4a 0x53e0a780330e4a 0x176a0c3c59b0ca1))) (q (q (w 0x4a4163814b0fe6 0x53c59f41898d3a 0x61c01987250376 0x53e0a7869d0dbe) (w 0x1fcc02d83770145 0x17cc5bd8a608147 0x1a0434a86690146 0x54a051c14f0a92)) (q (w 0x3d406f415381ea 0x1fcc2fa40df82a6 0x19ac1678a3d0ba6 0x1534051815301be) (w 0x28e0948167029e 0x2a405e804d007d 0x54e07a848901bf 0x53c25680330361))))) (q (q (q (q (w 0x28e09481670146 0x62436f88850d11 0x19ba051c0a30d3a 0x1a6434286c50302) (w 0xb0c3db866e829f 0x61e051814e82cf 0x4a42ec87f303e1 0x28e05181870313)) (q (w 0x61e34282b10d21 0x129c0dd419b8816 0x6ae15e8070833b 0x276a0d8c1b90e51) (w 0xb4433d41b786ee 0x28c2cd819b01ea 0x59c2cd840b0562 0x166c051819b01ea))) (q (q (w 0xaf432886de82cf 0x59e2cd80a302ce 0x1a8c2cd82b10d31 0x59e05181670862) (w 0xc3a0cdc0a316c9 0x66c33d807102a6 0x28c36d8ba50d22 0x1894499415382ce)) (q (w 0x115c2f380a902d2 0x1cb433f81b110a2 0x28449285f08337 0x8645ad819b0a0a) (w 0x54c03881c9167e 0x59c09080330e4a 0x129c0f541218146 0x59c01941538d32)))) (q (q (q (w 0xc39680aa82cf 0x4840b380a3061e 0x2ae29682508147 0xac2090c54b0ce1) (w 0x1a142a5869509fe 0x67437a41678d22 0xf5a0cdc40b0a5a 0x100c19183090b02)) (q (w 0x1faa0d8c0a31026 0xccc40941b986f6 0x1fcc08641d18456 0xf4c5e781f91476) (w 0xc541cd83f50052 0x2812086c1d11332 0x100c22d82c506ba 0x181a0e8c81307fe))) (q (q (w 0x71426985e70fe6 0xfc34a867f017a 0x7d616287f683e3 0x7d43f981d30189) (w 0x7c401f840b0cd2 0x3160518129021a 0x74e2f88acf03c5 0x1edc20e838f0681)) (q (w 0x74e16281d301ce 0x1fcc05f827f03c5 0xfc0e880c503a6 0x31609480a3021a) (w 0x66e362819b0d29 0x1c6a0e8c0c502cd 0x86c144856d00c6 0x15407b82af042e)))))) (q (q (q (q (q (w 0x1edc02c86750cf6 0x14b418482c501ce 0xf4c1d1846880ab 0x29ec05483d70652) (w 0x15405f80ff0506 0x6c40a780a308e2 0x18e062819b03a2 0x78a07bc4a7085d)) (q (w 0x60a0d8c66f0e6a 0x6c402a80bf017a 0x66c031803f02ce 0x114202ac471018a) (w 0xf241ff858b07de 0x263c1008a0480c7 0x59e40983ff08b6 0x11241cf86050569))) (q (q (w 0x59c17341838792 0x59e0c183c91332 0x28643fb87a50589 0x1a5433486c90b5e) (w 0x6720cdc0a30d0a 0x9220cec6f50a4e 0x6c60ce82c50fee 0x74614180d30375)) (q (w 0x2840e884a70341 0x59c0cd819d0362 0x1cb401f80930306 0x28c02a83c905ee) (w 0x134202ac14f0252 0x3042cc819109d6 0xe4c1a185ab002e 0x38c20183f507ee)))) (q (q (q (w 0x27bc4ef8059031e 0x28c238843d0252 0x1a6435386810c6a 0x5e02a84311666) (w 0x28c08683530d45 0x15434084310252 0x3b403380008183 0xfc05e8489026a)) (q (w 0x10c400b866b0182 0x1a9c3408635087a 0x1d3a000c0550d32 0x191c2f08ab30bda) (w 0x11441c983a70796 0x60c0b380df007e 0xf24335877905ee 0x15409480a30002))) (q (q (w 0x4a452481a28003 0x3dc2c740178282 0x156001854107d2 0x224a033c0f70bc5) (w 0x19c2ec40c18806 0x5c0a580550182 0x150409480050806 0x15605180010006)) (q (w 0xf2c18c89671525 0x1cb401183c90086 0xe4c00184770126 0x1420184df056a) (w 0x15405181290002 0x100c0a081831266 0x28c0948001000a 0x54c351400580aa))))) (q (q (q (q (w 0x140708403002e 0x28c00081290a96 0x120c19d841e8087 0xe4c1e583190bc2) (w 0x140c0a08093056a 0x5c00184770d4e 0x384201804309be 0x28c0948001000a)) (q (w 0x1bc425186f48003 0x10e0548516800b 0x1560be817f01e5 0x1cb2033c517007d) (w 0x41e080110096 0x3062fd818a8023 0x30206fc2a504f5 0x6dc06e40c18ef2))) (q (q (w 0x276a07bc129026a 0x4a409a80dd06ca 0xffc200856a821b 0x5c395881282a7) (w 0x51c322830882cf 0x1914070417d8282 0x28c094816702fa 0x40a0b3c1410002)) (q (w 0x42cf840b018a 0x48c0518011018b 0x49c0f340118002 0x28c062872d02a6) (w 0x4008830f0782 0x12008c0010182 0x161435140058302 0x3160b380108183)))) (q (q (q (w 0x100c00b830f0781 0x1cb406281290366 0x405180110006 0x1a0406086a08023) (w 0x28e00881a6802f 0x28a060c5a9007d 0x1fdc33b40a38a96 0x110c0a782c30962)) (q (w 0x28e00880a31752 0x3162ff87f30bbd 0x150c0518b3300e1 0x4405188830022) (w 0x2a405e80668147 0x40e397807080cf 0x49e3a681238022 0x49c0f3840303e9))) (q (q (w 0x38c33486950146 0xe4c5bb83ca829f 0x7d405e840307ea 0x38c0a7803f00e2) (w 0x4434a872f024e 0x10c244814f8cd2 0x53c06081270146 0x4439781cb0cd2)) (q (w 0x28e0088ba90087 0x30614181070e69 0x2b02083c4b10bf1 0x10c00884430182) (w 0x220c03840438146 0x10c008857c8147 0x220c02186810a4e 0xfa021c0110086))))))) (q (q (w 0x30605485170126 0x1bf40c484b10189 0xf2a0a3c14b028e 0x53e18f82b907ca) (w 0xe4c3f586d307e1 0x2aaa0b3c4030796 0xc7c0b3812d0372 0x4b600184770282)) (q (w 0x1fe20b3c5270d29 0x152c0d9880702be 0x5340a581230252 0x10c00881470086) (w 0x49c096869e8247 0x4400187270d32 0x4a4021812301c2 0x4600881231106))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150643533478849101855),(1,1761313),(2,614090803668301655893244043296),(3,9187564043223227007144),(4,4462669911486872341406305186078859),(5,65893320069387291703074831),(6,8043744285425212391538),(7,279804674422274725315143262222),(8,136352328269855),(9,4353679326864226770951),(10,75264155653179249926963314),(11,8855491103258988953664),(12,70427603630808318149271692),(13,302091525798802517463889535023),(14,14429650968),(16,19608425387565177549578421801301827606),(17,442401),(19,1058472920454586482),(20,14430126215),(21,121509457936414),(22,119861197144221),(23,1080982120619196528),(24,1121528261563850866),(25,129208120197234),(27,481935193209544730),(28,121510666362994),(30,9150580461640366694431),(31,14362820694),(32,1080983769014222959),(34,1823976541990764550),(35,63229301055521),(36,64983821448313937288486929),(37,120410952581174),(38,1058472920454709362),(39,6862837357200896417807),(40,1121523314097201198),(41,1425454),(42,8080642258478279213170),(44,355810211233259546),(45,83566574952471),(48,292766414593589277),(49,5030631863957386541208316260008050),(51,8080511636491328544791),(53,9150449835255639015456),(54,981886983817388059),(55,86871284777103),(56,8188248174),(57,2431034422643105748124484023556812076115812358),(58,14765686929),(59,968389380619354264),(60,126458199490670),(61,1121525515335147634),(62,5608202044014502076445),(63,547233880043450850055872970886),(64,8671010164365583343730),(65,16711630971),(66,136905372786745),(67,1040453024656056519),(68,1753174),(69,72542633438256565565906977),(70,302092128416821739677337133103),(71,136354072518766),(72,19608425347941423705113066569419898886),(73,8080511636493476028439),(74,1017933926738583666),(75,9150666050922531528751),(76,391843407506751510),(77,126451823632439),(78,102265185591326),(79,579412159856285568130745622554),(80,1286198),(81,1035933475599728704),(82,4464621029225151258671),(83,292184982321312132606376402966),(85,531487983250399279),(86,63229301415995),(88,128107937456242),(89,118207768846450),(91,442396),(93,136901680873582),(95,10537033782),(96,986390580626186263),(97,9187577554025263587538),(98,1085493960878817304),(99,1121520566727778418),(100,5755866086190589853727),(101,9187518979188869890159),(103,252553672137058329290067755014),(104,1035907082286850064),(105,69820004526785198222139414),(107,8043618171432110120974),(108,15435948086),(109,532372553467179682164659855415),(110,6862891382802493988886),(111,35665488642153879936655382),(114,8670987639222433071242),(119,864778000075456545),(121,1017933926738837618),(123,837695371361902614),(124,8634058078292965802031),(125,34456525915544701768908806),(126,1121528264047149174),(127,1058466873409249419),(129,136354877882478),(130,131956831281206),(131,85769356894236),(132,131956832125050),(134,8080511599656145510422),(135,9150643533478043730034),(136,8486213898726973644817),(137,481935193277063182),(138,355820106770759697),(139,963800558974787598),(140,13490184337),(141,272377034186562443665748516881),(142,102265118187574),(143,15704998011),(144,136351925035118),(146,8043618111508726407190),(152,8043744273329510309966),(153,17594266632206),(154,17594266599438),(155,17044175241230),(156,963837397849006113),(157,1040451368609792110),(158,126454038650904),(159,7084387479601428234272),(162,106113476190238),(167,292184982468904099592683044878),(169,1040453024656056434),(170,16107036726),(172,132505849290905),(174,1121528813869957288),(179,136351925100664),(185,136347428249630),(186,8043428966921446613014),(187,9187537018878160076914),(188,1085496168560468137),(189,1080990362594361391),(191,124804368777350),(192,544971292999606304),(193,8671010166568230797426),(194,92918531571846),(195,1080966173338550330),(196,1085473068547317791),(202,72543629562436545814159382),(203,294653608033182348305372545055),(213,1080983765524594778),(214,79168461332495),(215,968361891083722866),(217,864778000343646241),(218,8855423530570867408929),(221,67078129041473),(222,132505916399761),(223,117651435413527),(224,10738704529),(225,14905446625006609326090),(226,4243043903368260214809),(227,1121528813869998255),(228,136355146293354),(230,1062978719373975691),(231,118211594100883),(235,1121528813870252205),(236,1053929182142521374),(237,1035952173807517815),(238,102262299803703),(239,2914833287466285522969),(240,869283244070625334),(242,9187564045425672847533),(243,990912328974418034),(244,5756032701782938738719),(245,1116998268892332096),(246,9150395788766475239538),(250,58035302232925687024902176),(251,67078129066031),(252,120960977133715),(258,4169446095851635728398),(259,9187564043226314358960),(261,9187564043215508561952),(262,14832697501),(263,132505916383377),(266,9187446934790850691186),(270,121510464561266),(271,1080950780175761438),(274,126452025442351),(275,1302574),(277,132505984000209),(278,1035914783902056478),(279,900806797161537566),(280,1085494517749325969),(281,8892051306340070596638),(282,1035930177064845370),(283,8854788471889406058528),(284,4243142982560129671193),(286,7919747163),(287,1022381994384711730),(289,128653062004760),(290,102816485367922),(291,8486367067296879738912),(293,102266662445202),(294,1080969474289303585),(296,67078128787503),(297,1121524415823773900),(298,1117024664621293736),(299,15704481870),(300,12952920143),(301,8633630195090907717654),(303,4169446089253156413457),(304,1310801),(306,128658296496230),(307,1080944184179867759),(308,126458267304136),(309,1085493968463601778),(310,117658348617751),(311,126458267320529),(313,1531950),(314,10671218791),(319,136352327991353),(323,1053962723623764082),(327,1080992565912584250),(328,1121523863517569138),(331,8855148791199837839390),(333,136904701190297),(337,10671218767),(349,711652313672458273),(351,1116998265939034144),(354,105565599793213),(357,8633940984702653956143),(358,842216563175317526),(359,36574359992890324420911129),(361,63229301055543),(362,131952066642038),(363,75264524642091273853288628),(364,981871588105109534),(373,702645109988270111),(374,35738154893360),(375,1116959785179602974),(376,35738154827808),(377,35737886392352),(378,67077927714871),(380,783713204232380446),(382,1581102),(383,8671014676762310541426),(385,14698143901),(391,16108044399),(397,1121528812528042168),(406,64878904459323),(407,126453501845520),(412,14765252761),(418,16175030432),(423,680106769611423799),(429,7919788142),(431,72544182901672625974984735),(435,67078330368055),(436,121510464987250),(439,12952453150),(440,120410953375858),(443,1286289),(446,1085493968799195250),(448,67078128984111),(451,409860003764289550),(454,355810211166109718),(467,120410684416114),(469,1058466323318284403),(471,1310813),(477,8633859932003519160335),(479,1053929182143037470),(480,128655343665262),(481,136347294523470),(482,1085482419764977679),(484,129208120270962),(485,531472590289027094),(486,4685796232327918636607165634232434),(487,842271545871089778),(490,13490135185),(492,15705333875),(495,1058472916629209118),(496,1058432781837066270),(500,864777999538044961),(501,8486213909725110001694),(505,72544183234994528905068603),(510,58829979475997),(516,126456320417847),(517,16643973235),(520,8043618171432110120982),(522,1080992564033462302),(523,1035930177064779831),(524,475412500584538248063121621023),(525,134704335839346),(531,16107708527),(532,136905641074802),(534,35738087784496),(537,15705358563),(538,15436898419),(541,75264303281177234289287352),(543,15704957051),(544,16174547089),(547,136904768651379),(548,1017933926604423282),(550,67077591982135),(551,120410953326706),(552,9150643533480191475826),(562,1121528813870293106),(563,1085494518957547689),(564,1080993112984207494),(569,128655343607866),(570,58034269048607881879306272),(571,14362001441),(577,1058473471284658290),(578,1121528813869965426),(579,792727004046802990),(580,17594266632214),(581,1058470170803470504),(583,8121114734),(584,9187564044875917443246),(585,15436013646),(589,522480784800964637),(597,124259646742642),(603,75264118768700493536960559),(605,124259109585010),(608,59379735289885),(611,1121528813870358643),(612,136901345615986),(615,9187564045425672831090),(620,9187537022178641166450),(625,1017933926738862194),(627,136904768725107),(632,69520318880206195565912095),(634,8671014676764995158130),(635,120410952753266),(636,1099002568590942322),(637,134704335847539),(649,702640711069573136),(651,120410952876146),(653,8486150840086859743246),(663,481935743771074586),(666,9187537021625127215218),(667,14765531293),(668,86869069914142),(671,292764765259038737),(677,12483256435),(679,15704932475),(680,8855274860649027862560),(681,1035948325248499826),(682,968384431541944434),(683,1121528264047370354),(684,9187559527530582114419),(685,1116972981198831730),(686,126456320450662),(696,414381198463688730),(700,1121528813870276723),(703,64878770217039),(704,680075981473701917),(705,8633553655887474974734),(707,986399382491603098),(710,1121514518809747640),(715,7919722543),(719,15704481907),(720,136355146326136),(724,391843406298734618),(736,995382387054362654),(738,1058466873409724530),(742,67078129016879),(750,1017931725836279922),(765,1053947878404218944),(766,864778000343892001),(772,86865042857999),(774,15704481846),(780,14630740022),(782,98968060395688),(788,13490462865),(793,837749804301860922),(795,128655746261056),(797,14228332689),(798,14698094737),(802,14698152093),(803,7084333437505344110614),(804,131949583581231),(805,14698561741),(811,292759816382890001),(812,74962256289207962059456542),(814,128658296488054),(815,131956831371382),(819,292766964819165209),(830,128651048697903),(835,11677851755),(841,463901001343385614),(845,869283242459783191),(858,1080992565107310710),(860,126452025417838),(865,463901001544753174),(867,981902372550991895),(875,5755893093493025136672),(878,2914851301864795004957),(880,126458670014664),(881,102262501130294),(893,1080969473349263407),(894,16108011631),(896,131956831797359),(902,56220991170780567198687263),(904,211686776753045521),(905,8486484160886587252763),(907,126456723071040),(909,265729972281516046),(916,409860003831472142),(917,132506856513737),(918,16644751479),(919,16644882551),(920,517963990832963606),(922,136352327385145),(929,12952387614),(931,16174882976),(934,14631256187),(936,1044962122310992040),(940,16643973198),(942,117660630048832),(943,117658348347422),(944,981886983951990811),(947,119859653337152),(948,136350046019614),(949,131951999442974),(951,131954281144384),(952,355820107844632593),(956,136352327721024),(957,126458267320520),(960,102265051373596),(961,8043618172539675197472),(965,1058466873409265803),(966,648566177244897306),(967,126454441304094),(968,128653464559646),(971,1053928081825734717),(972,105560565874735),(975,14698422429),(977,126456320417850),(978,120410483171473),(979,8486340030308973068315),(980,131957100232815),(984,4501487472134567878682),(988,1085496168627437740),(989,16174547101),(990,1035947767102824487),(993,3357663238224448061471),(996,9150639008432972570679),(997,1035947769317416999),(999,4390617853758443618327),(1010,50031738896413),(1012,14765531281),(1015,481935193209561117),(1016,463901001410535438),(1017,16174522521),(1020,102264782938136),(1022,136905372786869),(1029,15704383535),(1033,14832853192),(1037,990912328974876819),(1040,85769491177500),(1044,981886976972283931),(1045,1802321),(1047,16174973137),(1053,3357663241522982936605),(1055,1679520),(1065,391843406298734606),(1072,648548036309671951),(1075,14765236377),(1077,4169446095851568111630),(1078,1058466323184050376),(1079,105565599522880),(1084,16107872413),(1087,75264524642109967161622680),(1089,126456723005504),(1094,711654513233231905),(1097,14765203601),(1102,126458467835994),(1105,136905574195431),(1107,3357699267022003896351),(1124,1941709),(1128,4501415417289309044767),(1130,136905372541043),(1140,136904701657257),(1143,1058466873409683661),(1147,136904768495769),(1148,508942495779250208),(1151,391843957598208031),(1152,1058466323049701515),(1155,1121528813870399662),(1162,355801964828901393),(1168,75264192600716640523985070),(1177,120960507445393),(1182,14698479776),(1185,9187564044875917402320),(1191,1085495067505336481),(1195,70730204065628346663690270),(1202,409845160357371918),(1204,127008023060630),(1210,127008022667399),(1211,1085495067505336465),(1214,1085496717980950733),(1223,127008761258150),(1225,127008022642823),(1228,16175038676),(1237,869283249371987984),(1238,14228390033),(1247,1040449725651321031),(1260,711647911263723535),(1261,86871082655759),(1263,355810211233259542),(1266,508942495175147549),(1270,119861129699418),(1271,864777994169081871),(1274,810742502202261534),(1276,864790096045736000),(1282,132506722140336),(1287,119860995817628),(1294,1085496717980590253),(1300,1121528814205984944),(1303,15436013683),(1312,1121523315976298665),(1319,508965587939500061),(1324,1035914781552861214),(1326,1040418382992457758),(1327,127004197216286),(1330,1053941280395296874),(1333,128658296397871),(1337,4058499894839288782865),(1341,517946396499173398),(1342,1053944571010342955),(1343,14430126103),(1347,117657944973335),(1353,391843957598109727),(1359,136905372786872),(1365,463918595744325646),(1369,1058470171944280203),(1370,995362595643334716),(1375,35738154893344),(1376,35738087784480),(1379,508942495980576800),(1380,101709188136992),(1382,15705260155),(1384,85767141990461),(1388,58033752395643783844462623),(1396,15435948079),(1397,15436791927),(1398,1085496717980688557),(1399,4464621008333423632416),(1400,16107036719),(1410,47757882928914488057135135),(1412,3209999211442194341917),(1415,136349911801884),(1416,65893541556477990894166048),(1420,131953878589552),(1423,1053963273782313099),(1426,131957099815024),(1427,8154420235271450837128),(1428,131956026073200),(1439,136354072551514),(1440,1053944577990287390),(1444,128653464657950),(1445,837756396002205711),(1449,129203220439070),(1453,136351925067834),(1454,119856432111632),(1455,126458467934310),(1460,119859250683958),(1467,1035930177131700295),(1469,981886983817895994),(1470,8043492068451037167649),(1474,65893320060416381432594490),(1475,4169428079254035619857),(1476,69520097465217072086073391),(1485,15705358447),(1487,981871590654828571),(1492,126456320352314),(1493,837756400364281871),(1495,72541378996559127129620510),(1504,1035948325248606408),(1511,990912328639283339),(1512,88515048595504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10e0eb823102b9 0x16b433788291229 0x1254231821481c3 0x1ae2091c4c3098a) (w 0x13ec1e941278106 0x1ff4054812d9146 0x2f3c0bf4147826a 0xf4c01483b903f2)) (q (w 0x111a061c39b0186 0x1042061c0c304a6 0x53621085370d36 0x20fc01683b30819) (w 0x2a434d83d30842 0x10440b2802c82bb 0xe40a6402d82ba 0xbf2047c08f02bf))) (q (q (w 0xfc0bec0bd024a 0xbf2047c08f0317 0x19cc33786690f86 0x1082047c08f031f) (w 0x2a434d83d7010e 0x6940b880ce810f 0x21c07b82fc819f 0x152c1b38694810f)) (q (w 0x204a07bc40b065a 0x6b40b8c4210c52 0x19a42f8871b03c2 0x3dc05fc0bf0cde) (w 0x276c09940f7811e 0x54c1fa87e901c6 0xb74029812906e2 0x37207bc08f01ee)))) (q (q (q (w 0x5b40b840dd8f3e 0x37605e80dc82e3 0xb7402980f7007e 0x1b742f8408f811e) (w 0x23c33786690142 0x62a047c2dd00a6 0x132c3f240f7805a 0x17e20c5c6730936)) (q (w 0x63a0c8c6bf07fa 0x113c00a40f781ee 0x182438d401586e2 0x47433485f10252) (w 0x14c00a803f01ba 0x23e07b808f05ba 0xbf2043c08701ed 0xfc05e80dd821a))) (q (q (w 0x21e05f80f7010e 0xbf2047c0f7011e 0x16417e40bf93be 0xe6c4df40f79052) (w 0x9ea086c3d307ae 0x90453d80ed019e 0x1c6c2f840cf8a16 0xa6454f803081db)) (q (w 0x33e07880ce823b 0x19ba078c16b0689 0xb3c2eb418f84b2 0x12d457886c501e2) (w 0x4c067419b8a9a 0x16a42a680bd0482 0xfc0c7819b10a6 0x33e12c86848027))))) (q (q (q (q (w 0x4e047843d0026 0x66e22d846705fd 0xf240c1897d062e 0xb74029880b033b) (w 0x109c04741a1884e 0x3c4167801c8347 0x109c2a6866f0d8a 0x96404781a10026)) (q (w 0x4e04780cf011e 0x23a067c0330cf1 0x4c0be418f831e 0xb401f417d831e) (w 0x4e009818f02fa 0xb61ec82dd0921 0x49405788f70bad 0x21c17e84b50cde))) (q (q (w 0x4c04781a308b2 0x5e42428a64810f 0x11641488687099e 0x68c043808f05ba) (w 0xc09c40138026 0x2bc40098023010f 0x1a12047c2fd0a96 0x5041a24139896a)) (q (w 0x1084106813082fb 0x11c12c817d0e8e 0x4c00181410252 0xe3c3d24047811e) (w 0x5240a185af0be6 0x1ca098c0f10ba2 0x1084342820d0642 0x1cc41e583310e8e)))) (q (q (q (w 0x2f42888141087a 0x1a241ca868b0046 0x11dc023808f0262 0x3e2023c0130006) (w 0xc23b851101ea 0x11dc28885cc80e7 0xf240cd408f8006 0x60c4be831681eb)) (q (w 0x47c35a40f98792 0x8c00184770a22 0xe3435f41498026 0x11dc05e8073011e) (w 0xe3417540738006 0xb740a4408f80da 0xe9c03184208293 0xcc0c1811d08a2))) (q (q (w 0x5f63228032823b 0x4740be81711119 0x50409481490066 0x47602380130006) (w 0x1cac41f8287062d 0xe340c886ba8293 0x14c05e87f300da 0x4740a4802308ee)) (q (w 0x4c0a08003008e 0xf141c38b7c82fb 0x4a41068425041e 0x5040018477017a) (w 0x5240be808f0e56 0x8c05e814100a6 0x11c009800308ee 0xca047c2dd023a)))))) (q (q (q (q (q (w 0x47404782dd033a 0x984089408f808e 0x1a1434481291696 0x4c401982fd0d1e) (w 0x504023808f023a 0x28bc19640138026 0xb743808416808f 0x1c04023408f8026)) (q (w 0x12c03c40478026 0x182439441138026 0x14c08986730252 0xb740098701008e) (w 0x1ef40fd4047811e 0x4d2047c12f00ce 0xaa404781291756 0x1aea047c52d0a66))) (q (q (w 0x14cc296806700b2 0x14c3808047011e 0x23c244801305ba 0x4c16e870100a6) (w 0x24c4ef4067808e 0x2da4025803f0cde 0x14c023852d00ce 0x37c349404785ba)) (q (w 0x11dc05e812b0332 0x93c07d40678006 0x664032827b04f2 0x1140e14035806a) (w 0x1a4c3f8803b03aa 0x16405a80b9025e 0xd409a403b80a6 0xb7401d40358912)))) (q (q (q (w 0x4c346863108e2 0xee34280bf0cd2 0x11605e815f007d 0x12240ba837700d9) (w 0x11e023803a80b3 0xe3c0b6801912ed 0x2acc3cf85af00ae 0x14c02f8223143a)) (q (w 0x1a1402d81df026a 0x25f407886690ba2 0x660238013086a 0x16c1a281e10cdd) (w 0x11c00c80dd01e2 0x6406080dc8033 0x640ae80588033 0x229c44e403b8076))) (q (q (w 0x4d40058052808f 0xfc05e82dd0912 0x2e00c81290076 0x2c337801901ed) (w 0x2c44a785548017 0x17142a9822b043a 0x4c00181088033 0x1e7c446403b8016)) (q (w 0x4a401d80f10882 0x1a2202bc00b0282 0x1c4c3b0814f00ce 0xb7402989db026e) (w 0x4a402b803b0882 0x2f40098aeb0282 0x2c011800308ee 0x1e040a187f88077))))) (q (q (q (q (w 0x15e01d800b0f3e 0x4dc15386c30f4d 0x276c3cf81b51712 0xb7402980570c7a) (w 0x11dc05e80130252 0xec00580230006 0x4c202bc03b0e9a 0x15c01d800b0a4e)) (q (w 0xf02005c03b0e9a 0x2c5cd843303b6 0x102432f403b8026 0x2c009811f0142) (w 0x2f406d803e80af 0x1b4094848900b6 0x14ba02cc03b00ae 0x19e4339866f075e))) (q (q (w 0x15c036800b00b2 0xb7404f40598076 0x1b40058489008a 0x11602c803b00ae) (w 0x17e339835f0cdd 0xec0058059008a 0x16634d8488808b 0x2c022816d00be)) (q (w 0x11601d805700da 0xb7402980731695 0x11dc05e81370252 0x47c011800300da) (w 0x11401d80570016 0x1160b284408017 0x1e0c09a8175009d 0x53c3b0404f8252)))) (q (q (q (w 0x11dc094812b0e26 0x276c17e40578006 0x2df402b813700cf 0x102402d8045009e) (w 0x4c09480a10fe6 0x2a009c00b0076 0x7c1e840458882 0x283c1d98b2700fe)) (q (w 0x16c01f814d0e8e 0x1b4244878d0152 0x11401d800b0026 0x7e01d804501c2) (w 0x2f409b844100cd 0x7c00184770046 0x4c036800b0252 0x7a4334400b8076))) (q (q (w 0x1b416e805300b2 0x5b40a0803b0026 0xe8c0e7400b8016 0x7e1d1881a8027) (w 0xbba01dc173043d 0x55403840458016 0x14c12f85f8809f 0x15e2f985a505ca)) (q (w 0x105a02cc1070bfd 0xac21040678106 0x8b2015c4250712 0x1024005806d813a) (w 0x1fe259841680e7 0x2662039c2df00e5 0x6446a8bc10dc2 0xf2c05387428033))))))) (q (q (q (q (q (q (w 0x6401f826d14b2 0x5ac3c7861705b2 0x1024005861f0056 0x20c204865d05be) (w 0xae0f782e68033 0x1ea2047c1ef0e01 0x7bc267409383de 0x27e0f784d8813b)) (q (w 0x241a053c1ef0ea1 0x7bc07240b183de 0x2e629a8052816b 0x14a05fc1ef0c8d) (w 0x7bc24840c19566 0x376520805281b7 0x14a06fc1ef0799 0x7bc1dd40e1838e))) (q (q (w 0x3c60f782f881cb 0x14a020c1ef0081 0x7bc17f4053839a 0x3ee0f7892081ef) (w 0x11da07ac1ef01e9 0x123c1ef41078006 0x1ce005862700e6 0x2c03983e10175)) (q (w 0xe4210407385be 0x1cc08f80448213 0x44e12f82fc808b 0x4ae0b8811d8b4e) (w 0x13042f481c10239 0x188c310812b0c36 0x44c4d5411d882a 0x188430b8623023a)))) (q (q (q (w 0xb7c039800b0c22 0x121414880068227 0x640bc802d08b2 0x51402280730226) (w 0x19a200cc2df0016 0xb60828677015a 0x2e005801906dd 0x2c008840900d9)) (q (w 0x5ea022c2270033 0x149c20b406d8812 0x6413a800b0d02 0x8d2039c00b0d3e) (w 0x1cc0c080ad8812 0x89c204822480e7 0x2c43741058032 0x44c18181f48227))) (q (q (w 0x6400580730e9a 0x1b6036804480e7 0x28e204800b0145 0x157458c8b770149) (w 0x114039810700da 0x2c03f869e80db 0x1fc02240a5808a 0x10941c785ba80ff)) (q (w 0x1a3416182ed0422 0x504052828300fe 0x116036804500e6 0xc0c3fc81510f01) (w 0x1143a6811302b2 0x6600c807300da 0x6600c81670209 0xa0411c404580ce))))) (q (q (q (q (w 0x6420480fc80cf 0x1ce53f808880db 0x1fe00c80830145 0x1dec1c18ac90635) (w 0x175a051c8d504d2 0x31425885f90fe6 0x564584878e814b 0x292062c13d014a)) (q (w 0x19c062889d0fca 0x90416180a30112 0x6403f80451752 0x20c056406780da) (w 0x824123407f8032 0x28e005826b0246 0x11c16186670189 0x220c29c80a30112))) (q (q (w 0x19c0058227008a 0x89403f801900da 0x11e00c80830812 0x9043f287bb00b1) (w 0x20c17a8ba9113a 0x1b40238141068a 0x89411340598032 0x50402c87bb0366)) (q (w 0x64041806d008e 0x184200cc00b0812 0x11e0058001044e 0x2c00c800105dd) (w 0x401d40598a5a 0x89c296800b0032 0x189a01dc019008e 0x110415d40478302)))) (q (q (q (w 0x8cc2fe40678282 0x11c0a080670fe6 0x6400086110c26 0xee113803b0016) (w 0x11e161808d0859 0x19e01d81390241 0xa0c023405980b2 0x12d4362852d0f32)) (q (w 0xec005806700b2 0x13404080de8077 0x43a023c3c9004e 0xe9c053818d0496) (w 0x60c07c845108b6 0x41ef82270792 0x95420e40598016 0x263c193819f0906))) (q (q (w 0x2d42ad834d062e 0x11441d380630f16 0x11c019818300b2 0x2c00083df044e) (w 0x601d80190792 0x65201dc50b0176 0x11e05e8b091042 0x1a02cc50b0355)) (q (w 0x18e54f829b0526 0x20c005876f00e1 0x61a033c50b0002 0x1fe285806d8106) (w 0x11a4140834f1325 0x100c07f801f003a 0x107200fc64502c2 0x58c00f83ab0ab2)))))) (q (q (q (q (q (w 0x30a00fc4030c8a 0x99c06080531192 0x14e00e801312ea 0x71402980470111) (w 0x1fc00f82d30ed6 0x7e03380010032 0x11e285806d0001 0x16417a88d10ed5)) (q (w 0x404180470482 0x20c324801f00ce 0xb5200fc0010a16 0x7c000850b0106) (w 0x23fc0398276803f 0xce411f887e808f 0x1a0412080470c26 0x228c274850b0016))) (q (q (w 0x2a7c13e84470af2 0x400c845909ce 0x1bc3194047803e 0xfc424380250012) (w 0x1440b7847d08f6 0x1c03180dd0352 0x2c07081e51452 0x20c3428251153e)) (q (w 0x240378184800f 0x11ec1f88487004a 0x6a4028816f08fa 0x28a4065806301ba) (w 0x1c070832d03ca 0x10741c7800b05ae 0x2a7c12e8447077a 0x139c2bc84211146)))) (q (q (q (w 0x4285801f08b2 0x1e005802b0032 0x11c0038157027d 0x139c54f842104fa) (w 0x64005801f08b2 0x21e44d640078002 0xec04584a707d2 0x1c0a0800b049a)) (q (w 0x2bc41694009844e 0x4285806d0012 0x116427384208013 0x400381410012) (w 0x14440dd40078032 0x9f45498a5c8013 0x27c28f8193044e 0xd3418b845f131e))) (q (q (w 0x5404488e902ee 0xf2423880330306 0x600380190002 0x1e35184a30d41) (w 0x66000830f03b9 0xa3a00fc09300e1 0xb145c240258002 0x4347800b0e1a)) (q (w 0x15c5bd8a4e8057 0xac308815b02ae 0x5434280390842 0x14443d18b5b0112) (w 0x43478019004a 0x96348800b0d02 0xae005801105dd 0x5e0058001002d))))) (q (q (q (q (w 0x418780010781 0x11e04983c08077 0x42fd800703d5 0xddc20c40078016) (w 0x5434e83f30d32 0x89c3ae809b0c26 0x1a8c3508007002e 0x9400c80010016)) (q (w 0x408f802a800f 0x1c0128005002f 0x9c415640058002 0xac2448bae8057) (w 0x224c0b082c5173e 0x408f80070016 0x5401c8421044e 0x144404480250136))) (q (q (w 0x1600280190076 0x1400e82811581 0x9401d85110112 0x2d0414b4005800e) (w 0x4005801102e6 0x24c05d4007800a 0x760038001000a 0x5844ed80d712ad)) (q (w 0x108400080051126 0x9404d80150072 0x144404480070032 0x2c588402b803a) (w 0x5402d81248077 0x1c00c80250136 0x1444044802b000a 0x6c310402b803a)))) (q (q (q (w 0x5401d802b0c46 0x74288809b0112 0x9400c80070106 0x1e00080050126) (w 0x6e00080470009 0x1bec16282f107e5 0xe4210815b02ae 0x26c0b98089002a)) (q (w 0x1c094801b0a22 0x64000800b000a 0x408f8087004a 0x1eea002c001061e) (w 0x2e6c022400782ae 0x35409640198002 0x2a7c50287fd10fe 0x107200dc459040e))) (q (q (w 0x774232882f1286 0x1400c80170002 0x441138790802f 0x202c00080170016) (w 0x2afa00ec0170002 0x38400d4025810a 0x6e1ec84c70842 0x8244a18bd10845)) (q (w 0x121423287b9105e 0x202c31b84730036 0x6400b801d08b2 0x60058001000a) (w 0x1600580110c1e 0x40164017844e 0x6e563867a8033 0x1a8200ec0010045)))))))) (q (q (q (q (q (q (q (w 0x2c335402b8b2e 0x6c334402d8002 0x6e000800b0cd6 0x2842f8821300c1) (w 0x11622f80fa8077 0x2a1a023c2130aa1 0x39c010878d0c7a 0x12c2f8803f15d6)) (q (w 0x18b430780a10cde 0x861f180010cd2 0x14600086770032 0x1e42ab803900e9) (w 0x4441481150b5a 0x19ac307866f16d2 0x6437e80010016 0xf54117401180a2))) (q (q (w 0x6c11380108033 0xdc4137841c8023 0x20c000804e80a3 0x19a200dc01b002e) (w 0x4005866b0076 0x5e000867b002e 0x43440983850839 0x2842f8858112d2)) (q (w 0xfc00086690c1e 0x17c4334818b0a12 0x4400d80010142 0x18f414e843a8037) (w 0xcc03d80c70916 0xfa01dc3c90172 0x17c4025863d00fa 0x42d686690142)))) (q (q (q (w 0x19cc05080c8807f 0xec33c803f009f 0x39c08a85ad0036 0x284337860f0be2) (w 0x4005866b0cd2 0x3b2008c011002e 0x19a4050860f0c12 0x4611380110002)) (q (w 0x5e0ad81191279 0x400580470cd5 0x29f43b840118022 0x2c335866f0b5a) (w 0x4433d401b8002 0x4600080230002 0x36201dc2510c2d 0xe41be403f8002))) (q (q (w 0x141c5758021008f 0x44000867700e2 0x8601f80050106 0xb2029c0010cd1) (w 0x1400880530416 0x1600080230042 0x102c0554021844e 0x8400086690cde)) (q (w 0x19bc25a8127005b 0x42029c0210002 0x9202bc005000e 0x19ac33485f10582) (w 0xb400880010016 0x7600e805300ae 0x1aa012c0010dc5 0xb04002801102b2))))) (q (q (q (q (w 0x92016c0a10be2 0x12012c72f007e 0xfe000866f0546 0x19a4005802d0cd5) (w 0x1ec4113402d8002 0x33c05085f101d6 0xb04016867316d2 0x19ac33480a10be2)) (q (w 0x7400280010016 0x2e0008023004a 0x89c00d809d00f1 0x74041804b002e) (w 0x440058005007e 0x11c575400b8002 0xfc00e8033047a 0x400586730022))) (q (q (w 0x11941358aea802f 0xfec2b8401d905e 0xd1c010801b037a 0x19cc07580170cf2) (w 0x19bc00385f10016 0x1400880010cd2 0x2002c29f0003 0x914000400785b6)) (q (w 0x461e780008017 0x200bc10b0001 0x9cc000401b8202 0x9617180008043) (w 0x2016c2b70001 0x1423a403f9202 0x15e576800080a7 0x24202cc5dd0001)))) (q (q (q (w 0xbc0004061800a 0x61668000805f 0x7b2002c0050069 0xdc404a84e30052) (w 0x13f42558b1e8053 0x138c27c83710052 0xd629286de8053 0x2842f882c905e1)) (q (w 0x3a405b40638cd6 0x4d409988530d8e 0x148c3e440678112 0xddc01e842080d7) (w 0x1dea01ec1b30282 0x1da036c3710b1a 0x1b41b4842501aa 0x1441b8851701e6))) (q (q (w 0x5c4018888c80a3 0xc60a086450366 0x1b656886670bad 0x1a6434e80370be9) (w 0x3a434e40378d42 0xde30985f5006e 0x19e433780c90ce5 0x14c4f6406f8c1e)) (q (w 0x2ba435c40538112 0x19aa039c5210042 0x19d4316800f000e 0xd6a007c67b0042) (w 0x1de57880758a16 0x297c03840798042 0x1f60a3811680f7 0x8403a80070f31)))))) (q (q (q (q (q (w 0xfdc5688ab480ff 0x434188834d0b0e 0x25943f985f88103 0x38c1e180810d76) (w 0x2bc2eb81bf0266 0x152425a81350152 0x8403e807f00ea 0x1ea03ac07900e6)) (q (w 0x185c25a80730a16 0x10a03ac02100ea 0x844ed8073078a 0x10e010807500ee) (w 0x10c362852106cd 0x1de03a802100d2 0x1dc0f98007057d 0x8403a80690086))) (q (q (w 0x185c52f82508087 0x142c03980210086 0x142c33e80208087 0x2da021c0430b3e) (w 0x12d41ad406992ca 0x30a03ac0210cde 0x131c058857911de 0x84284840b0112)) (q (w 0x46c2d6407580ea 0x1d4034867280ef 0x1242d6400f801e 0xdec4f2866b02e2) (w 0x2240228813083a 0x17c42bf85090816 0x8433784b50142 0x13c33c867b07b2)))) (q (q (q (w 0x11600786790cde 0xf6406d840b04a1 0x3c02285210cde 0x183c03980210c12) (w 0x14241ad400f8086 0x2bc40078043820e 0x1e641ad40458042 0x3c08385090042)) (q (w 0x12d40214049800e 0x3c02482e90312 0xea021c021008a 0x8429081070a12) (w 0x2afa007c043001e 0x1a8a01dc53f0a26 0x1a6434f85b1170e 0x3e012800e8087))) (q (q (w 0xf2402680590199 0x77c34c4045804e 0x1262e986130cd6 0x21b2026c0bf0041) (w 0x23a407b817708be 0xcc1e48021018e 0x411b404f801e 0x3c1ef8021009a)) (q (w 0x100c2248932809b 0x5040d980ef0036 0x6e00780330792 0x117425d800b0c39) (w 0x25f407a84f5062e 0x9fc00d804d00ae 0x1141368033009e 0x2e00780210792))))) (q (q (q (q (w 0x6e2e382810c1d 0x82022c0050d79 0x20ec33940498092 0x2a1c050804b0be2) (w 0x3c01089df00b6 0x124c02d800480af 0x3c02b866f0d7a 0x15e00580490042)) (q (w 0x2a4136851705b1 0x2d4c30f819904f2 0x2ba400780570c1e 0x6a005c00b0042) (w 0x2e024800b00ae 0x5040d981c101dd 0xba005c00f0016 0x182409a401b91f2))) (q (q (w 0x95c0dd40498a22 0x15e010880b13be 0x202cc24300e1 0x6335869900b6) (w 0x2fa034c83b0be1 0x277a039c66b00b6 0x284037407580b6 0xddc036404b8096)) (q (w 0x16c03a86570b6a 0x2c00780730096 0x15c000405b8042 0x12402d826d0016) (w 0x8402d808904da 0x144401580208003 0xac0a580588057 0x408380230a22)))) (q (q (q (w 0x6010800b1016 0x6a015c1d90041 0x5401c841d003a 0x1da43af850f0c3e) (w 0xa04010800f0056 0x113200dc60f0b8e 0x183c00d81071692 0x2c40580010c26)) (q (w 0x79a000c0250042 0x11a005c00f02a6 0x10a4129401b801e 0x11e007851d0a3e) (w 0x12633d80a10dad 0x202bc0d30b41 0x277c0224001800e 0x82022c021001e))) (q (q (w 0x4ea02cc00f000a 0xfc00840318062 0xf241b880f3004e 0x277c39a4011801e) (w 0x12ea013c021009a 0xc5a016c449005a 0xb4010897d01ea 0x152016c00f0792)) (q (w 0x13dc1b88013007e 0x214a009c00f0002 0x156a026c02113de 0xdc4059803f09ee) (w 0x1a6201fc001001e 0x2f4022405593be 0x16202dc089008b 0x2f4013406d817a))))))) (q (q (q (q (q (q (w 0xd65778034804f 0x1604480bd0009 0x8f2036c06d0111 0x1be574869d0e2e) (w 0x4c044804d0cd5 0x12dc43384f0809b 0x1ce000863d0042 0x431e8b050041)) (q (w 0x18b433a807680eb 0x84026807500f3 0x4c04480010c7a 0x23c3f984f080f7) (w 0x8431e807b0966 0x2d7203dc04f0002 0x2ca41098a730c76 0x1f2c2a4800f0aae))) (q (q (w 0x1f602780210002 0x1f4036804f0035 0x18640278b5f0a8e 0x1c5c1c0406d8ece) (w 0x1b402780210d3e 0x65c249407d80f6 0xbc109804100e2 0x13c020c021001e)) (q (w 0x11203fc04f0036 0x13c03f808900a6 0x11603e807b00da 0x283c212838f0aad) (w 0x3a438885ad02d2 0x11433980a10be2 0x3c010804f00f6 0x2f402a40458002)))) (q (q (q (w 0x4404480210cd6 0x124022802680ab 0x44044802d00aa 0x18f403b40118042) (w 0x2ba403a862d0cea 0xfc04480010042 0x460228011009a 0x3c008803300dd)) (q (w 0xd401740278042 0x8401c837d012e 0xcc397805b001e 0x9c022800f0022) (w 0x284034866e805b 0x44010802d0ce6 0x2cc0004011804e 0x1fcc2f44027801e))) (q (q (w 0x2e1c17886230592 0x169c10880010c2e 0x4c31e80890042 0x3c1ef861f0002) (w 0x2d4c16c80110c26 0x3c010801101e2 0x146c55581108023 0xfa44ec804306f6)) (q (w 0x8402781c1084a 0x43f981070282 0x4e00780110366 0xb6008800f007a) (w 0xf7c30f81990cb1 0x8c3f98013005a 0x8400880030366 0x96a001c001001e))))) (q (q (q (q (w 0x14c0dd4011817a 0xb638b80708027 0x2c92019c7cf0269 0xaa01ac5a115de) (w 0xae001860f02e6 0x192a01ec5230d41 0x9f428e80470836 0x187424286fb05e6)) (q (w 0x4010829b0c7a 0x148c3cb403f801e 0x1ac55f80350fe6 0x10fc0008021007e) (w 0xf43068acd0a9e 0x14456640358006 0x3c002800f0866 0x183401a82650a8e))) (q (q (w 0x222002c0210006 0x10cc00280290022 0x84566860d006a 0xc5a48003001e) (w 0x4656c8088800b 0x4201ac6fb0065 0x40a01ec0210376 0x8201fc02114d6)) (q (w 0x2403c40439016 0x18f404480110086 0x140018021002a 0xda004c001001e) (w 0x1a62008c00306ee 0x442d8805d10d6 0x1a744fc84850d46 0x132400180210d42)))) (q (q (q (w 0x24000829b001e 0x6bc4058012806f 0xc007802102d2 0xba009c001000a) (w 0xec0fb827d153e 0x17a017c00f0042 0xbc00e86fb0066 0xe420e842102c2)) (q (w 0xc007802113b6 0xdc0098001000a 0x121400f401d8012 0x2400e8053001a) (w 0x401084c90536 0x2600780050006 0x9c005801702fd 0x4007802912ea))) (q (q (w 0x84002801e8017 0xc0008169068a 0x12bc0728582801b 0x224396800d007a) (w 0x1400180210016 0xc165400b8012 0x2400287790042 0x40b48108801b)) (q (w 0x19f200bc00f0016 0x760108003000a 0x2c3c05087f30069 0x72459f87590fde) (w 0x8400b89db003a 0x2c00480030002 0x140dd400b801a 0x24005872d001a)))))) (q (q (q (q (w 0x2600180211016 0x431e80130021 0x29ac002802c8017 0x3600180210012) (w 0x1ca008c00f00a1 0x2bac03c80bd00b2 0x29ac21980110112 0x2c00180210012)) (q (w 0x6c0204011801a 0x4400680050096 0x4e0018009001e 0x174108803300c5) (w 0x2f40304017865e 0x174430806501a2 0x5c009808900ce 0x3c005800d0022))) (q (q (w 0xfa005c0210012 0x14004800b0006 0x276c102861a8013 0x170400a882b0c2e) (w 0x121431180710ebe 0x1324078829b13ea 0x840008019001e 0x183c310802b07d6)) (q (w 0x84002800901e2 0xc2002c003001e 0x6cc3f980930a22 0x8c00180210002) (w 0x260078005020e 0x1c4007806b00ad 0x24c01181070a22 0x3c00281b30fe6)))) (q (q (w 0x2400180210002 0x140838023017a 0x8ec0cc80988013 0xc010854f04ca) (w 0x140838023017a 0x8c28880710012 0x3c0d987f30126 0x1408380030002)) (q (w 0x1fcc04983bf0042 0x41c0d980230a22 0x40078021000a 0x380250006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h62 h91 h95 h97 h103 h108 h112 h114 h126 h184
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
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
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1160 95),(R u112 Z2357 112),Z3956⟩,⟨Z405,Z1400,Z2745,Z4050⟩,⟨Z654,Z1649,(R u63 Z3023 63),Z654⟩,⟨(R u18 Z890 18),Z2021,Z3553,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1215,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3976⟩,⟨Z497,Z1453,(R (R Z2805 u114 114) u126 126),Z4074⟩,⟨Z719,Z1764,(R u63 (R u62 Z3125 62) 63),Z719⟩,⟨Z962,Z2102,Z3868,Z962⟩⟩,⟨⟨(R u65 Z227 65),Z1248,(R Z2616 u179 179),Z4005⟩,⟨Z542,Z1503,(R (R Z2907 u119 119) u128 128),(R Z4110 u103 103)⟩,⟨Z777,(R Z1850 u108 108),(R u63 Z3233 63),Z777⟩,⟨Z1046,Z2170,Z3915,Z1046⟩⟩,⟨⟨Z310,(R u82 Z1332 82),Z2682,Z4029⟩,⟨(R Z617 u108 108),(R u127 (R u95 Z1594 95) 127),(R (R Z2960 u123 123) u125 125),Z4141⟩,⟨(R u112 Z816 112),(R u98 Z1937 98),Z3317,(R u112 Z816 112)⟩,⟨(R u82 Z1113 82),Z2233,Z3935,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R u112 Z2368 112),Z3961⟩,⟨(R u1 Z423 1),Z1407,(R Z2751 u125 125),Z4055⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),(R u63 Z3030 63),Z663⟩,⟨(R u82 Z903 82),(R u112 Z2054 112),Z3635,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1223,Z2488,Z3981⟩,⟨Z512,Z1467,(R u63 Z2815 63),(R Z4079 u103 103)⟩,⟨Z724,Z1792,(R u63 Z3135 63),Z724⟩,⟨(R u82 Z998 82),(R Z2112 u97 97),Z3899,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1280,(R (R Z2641 u119 119) u123 123),Z4011⟩,⟨Z551,(R u62 Z1516 62),Z2912,Z4116⟩,⟨Z782,Z1867,(R u63 Z3238 63),Z782⟩,⟨Z1059,(R Z2195 u171 171),Z3920,Z1059⟩⟩,⟨⟨Z320,Z1350,Z2693,(R Z4034 u91 91)⟩,⟨Z622,Z1606,Z2965,Z4155⟩,⟨(R u112 Z821 112),(R u98 Z1944 98),Z3327,(R u112 Z821 112)⟩,⟨(R u82 Z1120 82),(R Z2299 u173 173),Z3940,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,(R u63 Z2396 63),Z3965⟩,⟨(R u65 Z441 65),Z1433,(R u62 Z2767 62),Z4061⟩,⟨Z679,(R u98 Z1735 98),(R u63 Z3037 63),Z679⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2060 u103 103),Z3704,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R Z190 u66 66),Z1227,Z2525,Z3985⟩,⟨Z519,(R (R Z1473 u31 31) u157 157),(R u63 Z2823 63),Z4093⟩,⟨(R (R Z747 u31 31) u143 143),(R u34 Z1801 34),(R u63 Z3139 63),(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),Z3903,(R u82 Z1010 82)⟩⟩,⟨⟨Z293,(R u18 Z1299 18),(R (R Z2646 u119 119) u123 123),Z4018⟩,⟨Z592,Z1534,(R Z2933 u185 185),Z4121⟩,⟨Z789,Z1888,(R u63 Z3244 63),Z789⟩,⟨Z1070,(R (R Z2218 u108 108) u111 111),Z3924,Z1070⟩⟩,⟨⟨(R Z350 u103 103),Z1357,Z2700,(R Z4039 u91 91)⟩,⟨Z632,(R (R Z1630 u31 31) u160 160),(R u62 Z2978 62),Z4160⟩,⟨(R u18 (R u1 Z833 1) 18),Z1971,Z3495,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1130,(R (R Z2323 u111 111) u125 125),(R Z3944 u91 91),Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1199,(R u63 Z2402 63),Z3970⟩,⟨(R u65 Z449 65),Z1439,Z2789,(R Z4067 u103 103)⟩,⟨Z713,Z1746,(R (R (R Z3118 u108 108) u123 123) u128 128),Z713⟩,⟨Z935,Z2089,Z3774,Z935⟩⟩,⟨⟨(R u1 Z207 1),Z1231,(R u34 (R u18 Z2551 18) 34),(R Z3994 u103 103)⟩,⟨Z529,(R u95 Z1487 95),Z2897,(R Z4103 u103 103)⟩,⟨Z751,(R u98 Z1829 98),(R (R u62 Z3200 62) u190 190),Z751⟩,⟨Z1025,(R u98 Z2160 98),Z3908,Z1025⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1323 82),Z2678,Z4023⟩,⟨(R Z613 u108 108),(R Z1551 u126 126),Z2946,Z4128⟩,⟨(R u112 Z810 112),(R (R Z1901 u97 97) u103 103),(R u63 (R u62 Z3268 62) 63),(R u112 Z810 112)⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3929,(R u82 Z1103 82)⟩⟩,⟨⟨Z392,(R (R Z1366 u31 31) u155 155),(R Z2726 u181 181),(R Z4045 u91 91)⟩,⟨Z648,(R u95 Z1635 95),Z3007,Z648⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u167 167),Z3517,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2328 u111 111) u125 125),(R Z3949 u103 103),(R (R Z1154 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1166 95),(R u112 Z2359 112),Z3957⟩,⟨Z406,Z1401,(R (R Z2747 u119 119) u125 125),Z4051⟩,⟨Z657,(R Z1658 u128 128),(R u63 Z3024 63),Z657⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2051 112),Z3560,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1217,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3977⟩,⟨Z498,Z1455,(R u63 Z2808 63),Z4075⟩,⟨Z720,Z1780,(R u63 (R u62 Z3126 62) 63),Z720⟩,⟨(R Z964 u91 91),Z2103,Z3895,(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1260,(R Z2619 u179 179),Z4006⟩,⟨Z543,(R u62 Z1504 62),(R (R Z2909 u119 119) u128 128),(R Z4111 u103 103)⟩,⟨Z778,Z1852,(R u63 Z3234 63),Z778⟩,⟨Z1048,Z2179,Z3916,Z1048⟩⟩,⟨⟨Z315,(R u82 Z1334 82),Z2690,Z4030⟩,⟨Z618,(R u127 (R u95 Z1595 95) 127),(R (R Z2961 u123 123) u125 125),Z4147⟩,⟨(R u112 Z818 112),(R u98 Z1938 98),Z3318,(R u112 Z818 112)⟩,⟨(R u82 Z1114 82),Z2276,Z3936,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1184,(R u112 Z2370 112),Z3962⟩,⟨(R u1 Z424 1),Z1412,(R (R Z2752 u119 119) u125 125),Z4057⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),(R u63 Z3031 63),Z664⟩,⟨(R u82 Z906 82),(R u112 Z2055 112),Z3641,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1224,Z2499,Z3982⟩,⟨Z513,(R (R Z1469 u31 31) u157 157),(R u63 Z2817 63),Z4081⟩,⟨Z726,(R (R Z1794 u97 97) u103 103),(R u63 Z3136 63),Z726⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),Z3900,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1282 u91 91),(R (R Z2642 u119 119) u123 123),Z4012⟩,⟨Z556,Z1527,Z2916,Z4118⟩,⟨Z783,Z1877,(R u63 Z3239 63),Z783⟩,⟨Z1064,(R Z2196 u171 171),Z3921,Z1064⟩⟩,⟨⟨Z328,Z1351,(R Z2696 u114 114),(R Z4035 u91 91)⟩,⟨Z628,(R (R Z1627 u31 31) u160 160),(R u62 Z2966 62),Z4156⟩,⟨(R u112 Z822 112),(R u98 Z1948 98),Z3328,(R u112 Z822 112)⟩,⟨(R u82 Z1121 82),(R Z2300 u173 173),Z3941,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1191,(R u63 Z2398 63),Z3966⟩,⟨(R u65 Z443 65),Z1436,(R u62 Z2768 62),Z4062⟩,⟨Z699,(R u98 Z1736 98),Z3071,Z699⟩,⟨Z917,Z2064,Z3706,Z917⟩⟩,⟨⟨(R Z191 u66 66),Z1228,(R (R Z2537 u97 97) u114 114),Z3986⟩,⟨Z522,(R u95 Z1474 95),(R u63 Z2824 63),Z4095⟩,⟨(R (R Z748 u31 31) u143 143),(R u34 Z1802 34),(R u63 Z3140 63),(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3904,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1316 82),Z2647,Z4019⟩,⟨Z594,Z1538,(R Z2934 u185 185),Z4122⟩,⟨Z791,Z1898,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z791⟩,⟨Z1076,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3925,Z1076⟩⟩,⟨⟨(R Z351 u103 103),Z1361,Z2710,(R Z4040 u91 91)⟩,⟨Z633,(R (R Z1631 u31 31) u160 160),Z2994,Z4162⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u167 167),Z3496,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1139,(R Z2324 u111 111),Z3945,Z1139⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1200,(R u112 Z2476 112),Z3971⟩,⟨(R u65 Z450 65),Z1440,Z2795,Z4068⟩,⟨Z715,Z1751,(R (R Z3119 u123 123) u128 128),Z715⟩,⟨Z940,Z2091,Z3800,Z940⟩⟩,⟨⟨(R u1 Z211 1),Z1235,(R u34 (R u18 Z2557 18) 34),Z3995⟩,⟨Z530,Z1490,Z2901,(R Z4104 u103 103)⟩,⟨(R u95 Z753 95),(R u98 Z1837 98),(R (R u62 Z3201 62) u190 190),(R u95 Z753 95)⟩,⟨Z1032,(R u98 Z2161 98),Z3912,Z1032⟩⟩,⟨⟨Z300,(R u82 Z1328 82),Z2679,Z4024⟩,⟨(R Z614 u108 108),(R u127 (R u95 Z1583 95) 127),Z2948,Z4129⟩,⟨(R u112 Z812 112),Z1905,(R u63 Z3269 63),(R u112 Z812 112)⟩,⟨(R u82 Z1107 82),Z2226,Z3930,(R u82 Z1107 82)⟩⟩,⟨⟨Z393,(R (R Z1367 u31 31) u155 155),Z2732,(R Z4046 u91 91)⟩,⟨Z651,(R u95 Z1637 95),(R (R Z3016 u114 114) u126 126),Z651⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3521,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2329,Z3950,(R (R Z1155 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1169 95),Z2362,Z3958⟩,⟨(R u1 Z417 1),Z1403,(R (R Z2748 u119 119) u125 125),(R Z4053 u103 103)⟩,⟨Z659,(R u34 (R u1 Z1663 1) 34),(R u63 Z3025 63),Z659⟩,⟨(R u82 Z901 82),(R u112 Z2052 112),Z3613,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1218,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3978⟩,⟨(R Z509 u66 66),Z1464,(R u63 Z2811 63),Z4076⟩,⟨Z721,Z1781,(R u63 (R u62 Z3127 62) 63),Z721⟩,⟨(R u18 Z972 18),Z2106,Z3896,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1268,(R Z2620 u179 179),Z4008⟩,⟨Z545,(R u62 Z1510 62),(R (R Z2910 u119 119) u128 128),(R Z4112 u103 103)⟩,⟨Z779,Z1854,(R u63 Z3235 63),Z779⟩,⟨Z1053,(R Z2191 u171 171),Z3918,Z1053⟩⟩,⟨⟨Z317,Z1337,Z2691,Z4031⟩,⟨Z619,(R u127 (R u95 Z1599 95) 127),(R Z2962 u123 123),Z4153⟩,⟨(R u112 Z819 112),(R u98 Z1942 98),Z3319,(R u112 Z819 112)⟩,⟨(R u82 Z1115 82),Z2294,Z3937,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,(R Z2380 u126 126),Z3963⟩,⟨(R u65 Z434 65),Z1413,Z2753,Z4059⟩,⟨Z665,(R u34 Z1719 34),(R u63 Z3035 63),Z665⟩,⟨(R u82 Z907 82),Z2056,Z3665,(R u82 Z907 82)⟩⟩,⟨⟨Z172,Z1225,Z2511,(R Z3983 u91 91)⟩,⟨Z517,(R (R Z1470 u31 31) u157 157),(R u63 Z2820 63),Z4083⟩,⟨Z729,(R (R Z1795 u97 97) u103 103),(R u63 Z3137 63),Z729⟩,⟨(R u82 Z1007 82),(R Z2115 u97 97),(R Z3901 u91 91),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1288,(R Z2644 u123 123),Z4014⟩,⟨(R Z559 u91 91),Z1528,Z2922,Z4119⟩,⟨Z785,Z1886,(R u63 Z3241 63),Z785⟩,⟨Z1065,Z2211,Z3922,Z1065⟩⟩,⟨⟨Z340,Z1355,(R Z2697 u114 114),(R Z4036 u91 91)⟩,⟨Z630,(R (R Z1628 u31 31) u160 160),(R u62 Z2971 62),Z4158⟩,⟨(R u112 Z823 112),(R u98 Z1950 98),Z3488,(R u112 Z823 112)⟩,⟨Z1126,(R Z2302 u173 173),Z3942,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,(R u63 Z2399 63),Z3967⟩,⟨(R u65 Z446 65),Z1437,Z2782,Z4063⟩,⟨Z701,(R u98 Z1739 98),(R Z3093 u188 188),Z701⟩,⟨Z922,Z2076,Z3756,Z922⟩⟩,⟨⟨(R u1 Z205 1),Z1229,(R (R Z2538 u97 97) u114 114),Z3987⟩,⟨Z524,(R u95 Z1484 95),(R u63 Z2826 63),Z4097⟩,⟨(R (R Z749 u31 31) u143 143),(R u98 Z1826 98),(R (R u62 Z3198 62) u190 190),(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),(R Z3906 u103 103),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),Z2652,Z4020⟩,⟨Z597,Z1540,(R Z2935 u185 185),Z4125⟩,⟨Z794,(R (R Z1899 u97 97) u103 103),(R u63 (R u62 Z3265 62) 63),Z794⟩,⟨(R u18 Z1077 18),(R (R Z2220 u108 108) u123 123),Z3926,(R u18 Z1077 18)⟩⟩,⟨⟨Z362,(R (R Z1363 u31 31) u155 155),(R Z2721 u181 181),(R Z4042 u91 91)⟩,⟨Z634,(R u95 Z1633 95),Z2995,Z4163⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u167 167),Z3500,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2325 u111 111) u125 125),Z3946,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1202,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3973⟩,⟨(R u65 Z452 65),(R Z1441 u91 91),(R (R Z2800 u114 114) u126 126),Z4069⟩,⟨Z716,Z1752,(R (R (R Z3120 u108 108) u123 123) u128 128),Z716⟩,⟨Z950,Z2093,Z3854,Z950⟩⟩,⟨⟨(R u65 Z221 65),Z1236,Z2594,Z3996⟩,⟨Z531,(R Z1498 u125 125),Z2904,(R Z4108 u103 103)⟩,⟨(R u95 Z756 95),(R u98 Z1838 98),(R (R u62 Z3202 62) u190 190),(R u95 Z756 95)⟩,⟨Z1037,(R u98 Z2163 98),Z3913,Z1037⟩⟩,⟨⟨Z308,(R u82 Z1329 82),Z2680,Z4026⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1588 95) 127),Z2958,Z4130⟩,⟨(R u112 Z813 112),(R u98 Z1932 98),(R u63 Z3271 63),(R u112 Z813 112)⟩,⟨(R u82 Z1108 82),Z2227,Z3932,(R u82 Z1108 82)⟩⟩,⟨⟨Z402,Z1394,Z2733,(R Z4047 u91 91)⟩,⟨Z652,(R u95 Z1638 95),(R (R Z3017 u114 114) u126 126),Z652⟩,⟨(R u82 (R u65 Z864 65) 82),Z2014,Z3524,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,(R u62 Z2339 62),Z3951,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1178 u119 119),Z2364,Z3959⟩,⟨(R u1 Z420 1),Z1404,(R (R Z2750 u119 119) u125 125),Z4054⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),(R u63 Z3029 63),Z660⟩,⟨(R u82 Z902 82),Z2053,Z3632,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3979⟩,⟨(R Z510 u66 66),Z1466,(R u63 Z2814 63),Z4077⟩,⟨Z722,Z1782,(R u63 (R u62 Z3128 62) 63),Z722⟩,⟨(R u82 Z997 82),Z2109,Z3897,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1271,Z2623,Z4010⟩,⟨Z547,(R u62 Z1513 62),(R Z2911 u128 128),Z4114⟩,⟨Z780,Z1866,(R u63 Z3237 63),Z780⟩,⟨Z1058,(R Z2193 u171 171),Z3919,Z1058⟩⟩,⟨⟨Z318,Z1344,Z2692,Z4032⟩,⟨Z621,(R u95 (R Z1600 u91 91) 95),(R (R Z2964 u123 123) u125 125),Z4154⟩,⟨Z820,(R u98 Z1943 98),Z3325,Z820⟩,⟨(R u82 Z1119 82),(R Z2297 u173 173),Z3938,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1188,(R u63 Z2394 63),(R Z3964 u91 91)⟩,⟨(R u65 Z440 65),Z1432,(R u62 Z2755 62),Z4060⟩,⟨Z670,(R u34 (R Z1729 u2 2) 34),(R u63 Z3036 63),Z670⟩,⟨(R u82 Z910 82),(R u112 Z2057 112),Z3668,(R u82 Z910 82)⟩⟩,⟨⟨Z185,Z1226,Z2513,(R Z3984 u91 91)⟩,⟨Z518,(R (R Z1471 u31 31) u157 157),(R u63 Z2821 63),Z4091⟩,⟨Z735,Z1799,(R u63 Z3138 63),Z735⟩,⟨(R u82 Z1009 82),Z2117,Z3902,(R u82 Z1009 82)⟩⟩,⟨⟨Z244,(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),(R Z4017 u91 91)⟩,⟨Z565,Z1532,Z2932,Z4120⟩,⟨Z788,Z1887,(R u63 Z3242 63),Z788⟩,⟨Z1069,(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3923 u91 91),Z1069⟩⟩,⟨⟨(R Z348 u103 103),Z1356,(R Z2699 u114 114),(R (R Z4038 u91 91) u103 103)⟩,⟨Z631,(R (R Z1629 u31 31) u160 160),(R u62 Z2977 62),Z4159⟩,⟨Z824,Z1955,Z3491,Z824⟩,⟨Z1129,Z2307,Z3943,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1197,(R u63 Z2401 63),(R Z3969 u103 103)⟩,⟨(R u65 Z447 65),Z1438,Z2783,Z4065⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3094 u188 188),Z704⟩,⟨Z934,Z2077,Z3773,Z934⟩⟩,⟨⟨(R u1 Z206 1),Z1230,(R (R Z2539 u97 97) u114 114),Z3988⟩,⟨Z525,(R u95 Z1485 95),Z2859,Z4099⟩,⟨(R (R Z750 u31 31) u143 143),(R u98 Z1828 98),(R (R u62 Z3199 62) u190 190),(R (R Z750 u31 31) u143 143)⟩,⟨Z1023,(R u98 Z2152 98),Z3907,Z1023⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),Z2673,(R Z4022 u103 103)⟩,⟨Z603,(R Z1548 u126 126),(R Z2938 u185 185),Z4127⟩,⟨(R u112 Z807 112),(R (R Z1900 u97 97) u103 103),(R u63 (R u62 Z3266 62) 63),(R u112 Z807 112)⟩,⟨(R u18 Z1081 18),(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3928 u103 103),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z377 u136 136),(R (R Z1364 u31 31) u155 155),(R Z2722 u181 181),(R Z4044 u91 91)⟩,⟨Z646,(R u95 Z1634 95),Z3001,Z4165⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u167 167),Z3505,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2326 u111 111) u125 125),Z3947,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1212,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3975⟩,⟨Z486,Z1447,(R (R Z2804 u114 114) u126 126),Z4073⟩,⟨Z718,Z1763,(R (R (R Z3122 u108 108) u123 123) u128 128),Z718⟩,⟨Z953,Z2096,Z3866,Z953⟩⟩,⟨⟨(R u65 Z226 65),Z1247,(R Z2615 u179 179),Z3997⟩,⟨Z539,Z1500,(R (R Z2906 u119 119) u128 128),(R Z4109 u103 103)⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),(R u63 Z3232 63),(R Z772 u111 111)⟩,⟨Z1038,(R Z2166 u108 108),Z3914,Z1038⟩⟩,⟨⟨Z309,(R u82 Z1331 82),Z2681,Z4028⟩,⟨(R Z616 u108 108),(R u127 (R u95 Z1589 95) 127),(R (R Z2959 u123 123) u125 125),Z4131⟩,⟨Z814,(R u98 Z1936 98),(R u63 Z3273 63),Z814⟩,⟨(R u82 Z1109 82),Z2231,Z3934,(R u82 Z1109 82)⟩⟩,⟨⟨Z403,Z1398,Z2736,(R Z4048 u91 91)⟩,⟨Z653,(R u95 Z1640 95),(R u63 Z3019 63),Z653⟩,⟨(R u82 (R u65 Z866 65) 82),Z2017,Z3525,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1157 95),(R u112 Z2356 112),Z3955,(R u95 Z1157 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
