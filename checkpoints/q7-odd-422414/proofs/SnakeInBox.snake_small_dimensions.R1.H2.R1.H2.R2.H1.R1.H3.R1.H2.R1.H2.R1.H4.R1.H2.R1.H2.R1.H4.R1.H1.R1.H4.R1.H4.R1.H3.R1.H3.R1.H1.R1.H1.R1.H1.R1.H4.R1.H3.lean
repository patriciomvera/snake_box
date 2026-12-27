import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136902151184565) (lf 1974507) (lf 138553901154406)) (node (lf 12013756563) (lf 118210990497927) (lf 139104597410012) (lf 12013756563)) (node (lf 106113677861009) (lf 16443482325) (lf 133051376877596) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 53332220182560) (lf 16241868914) (lf 8707709976289488486540))) (node (node (lf 13355835527) (lf 68723570745373) (lf 1085497268139327664) (lf 13355835527)) (node (lf 963853893275631750) (lf 58829174317131) (lf 3187075) (lf 963853893275631750)) (node (lf 1482921) (lf 66526426882073) (lf 15704809578) (lf 1482921)) (node (lf 132504104607917) (lf 1908965) (lf 14362894422) (lf 132504104607917))) (node (node (lf 13624270987) (lf 9298010295745849426076) (lf 66528306159701) (lf 13624270987)) (node (lf 102814874558611) (lf 14027448519) (lf 133050571571216) (lf 102814874558611)) (node (lf 1384489) (lf 136904298930329) (lf 1425509) (lf 1384489)) (node (lf 8929061900174174208146) (lf 136905372803303) (lf 131955220676686) (lf 8929061900174174208146))) (node (node (lf 113811198697607) (lf 11953940565911115726914) (lf 66528238960728) (lf 113811198697607)) (node (lf 17593931055118) (lf 8855378520966094717072) (lf 131951596797976) (lf 17593931055118)) (node (lf 96218878664843) (lf 123709890928797) (lf 15436529766) (lf 96218878664843)) (node (lf 101167352135830) (lf 15772442795) (lf 128657893703776) (lf 101167352135830)))) (node (node (node (lf 1597575) (lf 7084382990303170461848) (lf 1925351) (lf 138554169589866)) (node (lf 954862087519248530) (lf 8486430125394151096454) (lf 3162371) (lf 954862087519248530)) (node (lf 1008894837687255184) (lf 48384350666774) (lf 1425571) (lf 1008894837687255184)) (node (lf 11745452199) (lf 123709823844560) (lf 13825998926) (lf 11745452199))) (node (node (lf 7305658333200028598407) (lf 139101174472891) (lf 63228495937586) (lf 7305658333200028598407)) (node (lf 101715631349911) (lf 1053954476615417994) (lf 10939924496) (lf 101715631349911)) (node (lf 1876149) (lf 123709622509781) (lf 16644333688) (lf 1876149)) (node (lf 8855234388183685070992) (lf 57181517660198) (lf 15436636262) (lf 8855234388183685070992))) (node (node (lf 15944059559947) (lf 106115557105825) (lf 136905641320661) (lf 15944059559947)) (node (lf 102265051635850) (lf 44535523123217) (lf 10939990040) (lf 102265051635850)) (node (lf 11342766217) (lf 50583642456138) (lf 16107552880) (lf 11342766217)) (node (lf 12148170901) (lf 136905372803241) (lf 123159664394326) (lf 12148170901))) (node (node (lf 927837190414786694) (lf 1679561) (lf 136905641107641) (lf 927837190414786694)) (node (lf 6509830173) (lf 1728595) (lf 10940022812) (lf 6509830173)) (node (lf 129205167055019) (lf 139103053717661) (lf 16644489336) (lf 129205167055019)) (node (lf 66524279119897) (lf 68727060930637) (lf 138553498501216) (lf 66524279119897)))) (node (node (node (lf 1335443) (lf 103916399583387) (lf 1892527) (lf 136355683172466)) (node (lf 100615582834835) (lf 13490512009) (lf 3326245) (lf 100615582834835)) (node (lf 1400995) (lf 118761685926086) (lf 1597603) (lf 1400995)) (node (lf 62125695639569) (lf 1859683) (lf 1876160) (lf 62125695639569))) (node (node (lf 900803498022609030) (lf 139100906021037) (lf 133605898215603) (lf 900803498022609030)) (node (lf 6789122479188201341064) (lf 14832771277) (lf 12886081552) (lf 6789122479188201341064)) (node (lf 96218610196615) (lf 136904298930391) (lf 1523886) (lf 96218610196615)) (node (lf 133602945179827) (lf 15638257863) (lf 16241279043) (lf 133602945179827))) (node (node (lf 918820095555379338) (lf 106115490054304) (lf 139104933028053) (lf 918820095555379338)) (node (lf 121508719730843) (lf 62128917192721) (lf 12886147096) (lf 121508719730843)) (node (lf 15637815465) (lf 1810525) (lf 1523894) (lf 15637815465)) (node (lf 12685058197) (lf 1925227) (lf 15033172058) (lf 12685058197))) (node (node (lf 88520417992845) (lf 1026937276964864194) (lf 136904768684216) (lf 88520417992845)) (node (lf 53328528777241) (lf 963886882651390098) (lf 12886179868) (lf 53328528777241)) (node (lf 1417261) (lf 1135030266232471708) (lf 13825949774) (lf 1417261)) (node (lf 136901614297269) (lf 139104127639757) (lf 16108003440) (lf 136901614297269)))) (node (node (node (lf 10134560903) (lf 103366643761306) (lf 16175177937) (lf 10134560903)) (node (lf 118209782161559) (lf 15638143177) (lf 3293509) (lf 118209782161559)) (node (lf 1384611) (lf 118211594469526) (lf 15033720928) (lf 1384611)) (node (lf 97318524493969) (lf 8929278099347788546210) (lf 16241918066) (lf 97318524493969))) (node (node (lf 5033517067) (lf 106115557073053) (lf 1099011914909499570) (lf 5033517067)) (node (lf 7969822190145161560200) (lf 8707854109071898132620) (lf 123154966773776) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 136904298930389) (lf 13825851470) (lf 127005875364007)) (node (lf 133602945163411) (lf 1044962122311188646) (lf 16913031292) (lf 133602945163411))) (node (node (lf 96216999387275) (lf 1630403) (lf 9150688575524852891828) (lf 96216999387275)) (node (lf 8117414157133615939724) (lf 132506252353741) (lf 123155503644696) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 68725987057693) (lf 14362787926) (lf 8560118009301034123400)) (node (lf 101717107859607) (lf 58830449360938) (lf 16643981402) (lf 101717107859607))) (node (node (lf 12013707411) (lf 56630151012359) (lf 68727262249020) (lf 12013707411)) (node (lf 123705863938201) (lf 16443416787) (lf 123155772080156) (lf 123705863938201)) (node (lf 15906218155) (lf 53332488683600) (lf 1876154) (lf 15906218155)) (node (lf 101717107875993) (lf 139104127393965) (lf 128658296356966) (lf 101717107875993))))) (node (node (node (node (lf 1138823) (lf 106115288604825) (lf 1974503) (lf 131957099724906)) (node (lf 14161240211) (lf 127008023109831) (lf 139104597409980) (lf 14161240211)) (node (lf 123705863905425) (lf 1761367) (lf 136349911810076) (lf 123705863905425)) (node (lf 97318524510375) (lf 436899747296051232) (lf 16644522104) (lf 97318524510375))) (node (node (lf 11208417415) (lf 106115557187765) (lf 1990771) (lf 11208417415)) (node (lf 1253401) (lf 58829979639883) (lf 3219847) (lf 1253401)) (node (lf 1876137) (lf 66526426865689) (lf 16107462768) (lf 1876137)) (node (lf 106114751733905) (lf 1941733) (lf 1597530) (lf 106114751733905))) (node (node (lf 11476885643) (lf 9298023808193998979228) (lf 66528306159669) (lf 11476885643)) (node (lf 102814874558603) (lf 14027448463) (lf 136349106503696) (lf 102814874558603)) (node (lf 3825541159) (lf 136903761928345) (lf 1876142) (lf 3825541159)) (node (lf 4094107701) (lf 136904835915977) (lf 133054732320846) (lf 4094107701))) (node (node (lf 783705509597364358) (lf 1646787) (lf 66528238960696) (lf 783705509597364358)) (node (lf 1318945) (lf 8855446076609906966672) (lf 133051108442136) (lf 1318945)) (node (lf 102815948431499) (lf 139103322218701) (lf 15704965226) (lf 102815948431499)) (node (lf 101167352037526) (lf 1062978719843958954) (lf 131956428636256) (lf 101167352037526)))) (node (node (node (lf 1204363) (lf 9150418326558640242840) (lf 1925327) (lf 133057014022256)) (node (lf 1237015) (lf 14027399367) (lf 3350935) (lf 1237015)) (node (lf 1008911880453062808) (lf 47834259308566) (lf 1491107) (lf 1008911880453062808)) (node (lf 792729753094504590) (lf 123709823844512) (lf 14362869846) (lf 792729753094504590))) (node (node (lf 13745036271623) (lf 103916399665309) (lf 134706483716307) (lf 13745036271623)) (node (lf 119307817394327) (lf 1679437) (lf 11678122000) (lf 119307817394327)) (node (lf 1026919682631073954) (lf 136903762043093) (lf 16912449571) (lf 1026919682631073954)) (node (lf 1466419) (lf 57181517430822) (lf 15704342595) (lf 1466419))) (node (node (lf 24740957921293) (lf 106115288670369) (lf 136905641320629) (lf 24740957921293)) (node (lf 88521223397517) (lf 62128917192783) (lf 11678187544) (lf 88521223397517)) (node (lf 15637749927) (lf 50583642456090) (lf 16241770610) (lf 15637749927)) (node (lf 16443154611) (lf 136904835670185) (lf 15369683030) (lf 16443154611))) (node (node (lf 1187857) (lf 1745097) (lf 136905574121688) (lf 1187857)) (node (lf 2214797329) (lf 63228026216531) (lf 11678220316) (lf 2214797329)) (node (lf 129205167022219) (lf 139103053652125) (lf 16912924796) (lf 129205167022219)) (node (lf 66524279021593) (lf 68727060930605) (lf 15436914790) (lf 66524279021593)))) (node (node (node (lf 1597587) (lf 846779546229620890) (lf 1695919) (lf 138554706460786)) (node (lf 118207768879251) (lf 14564335817) (lf 3162411) (lf 118207768879251)) (node (lf 1466531) (lf 118761685926038) (lf 13825761358) (lf 1466531)) (node (lf 106114751783085) (lf 63229100089443) (lf 15436611686) (lf 106114751783085))) (node (node (lf 900812294115631238) (lf 139100906021021) (lf 134156727894226) (lf 900812294115631238)) (node (lf 7969822190145161576596) (lf 15906513101) (lf 13087408144) (lf 7969822190145161576596)) (node (lf 100616656707719) (lf 123709622509721) (lf 1573038) (lf 100616656707719)) (node (lf 133603213615283) (lf 15638257831) (lf 16241942642) (lf 133603213615283))) (node (node (lf 1171471) (lf 106115489988768) (lf 139104933028021) (lf 1171471)) (node (lf 103914654638221) (lf 123709085573325) (lf 13087473688) (lf 103914654638221)) (node (lf 12416524425) (lf 68725987057755) (lf 1573046) (lf 12416524425)) (node (lf 16443220149) (lf 59380809351242) (lf 15704342618) (lf 16443220149))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 1121530463204868280) (lf 7674638247921714299016)) (node (lf 53328528777233) (lf 1089987672217763986) (lf 13087506460) (lf 53328528777233)) (node (lf 4094009387) (lf 1135030266232406172) (lf 14362820694) (lf 4094009387)) (node (lf 106115288719529) (lf 139104127639725) (lf 16242221170) (lf 106115288719529)))) (node (node (node (lf 11208302727) (lf 102816283967642) (lf 16175177905) (lf 11208302727)) (node (lf 118209782145171) (lf 14564270217) (lf 3342661) (lf 118209782145171)) (node (lf 1417379) (lf 1777753) (lf 1876131) (lf 1417379)) (node (lf 106114751783057) (lf 893029) (lf 16644571256) (lf 106114751783057))) (node (node (lf 11476770955) (lf 139101174472877) (lf 133605831098546) (lf 11476770955)) (node (lf 1269787) (lf 1695823) (lf 126453501706256) (lf 1269787)) (node (lf 127005875298439) (lf 123709622493337) (lf 14362722390) (lf 127005875298439)) (node (lf 133603213598867) (lf 1908841) (lf 123159127523406) (lf 133603213598867))) (node (node (lf 96216999387271) (lf 1663171) (lf 9298262528114529304756) (lf 96216999387271)) (node (lf 8117414155484147122316) (lf 123709085556881) (lf 15369175064) (lf 8117414155484147122316)) (node (lf 1400875) (lf 68725718556701) (lf 1491034) (lf 1400875)) (node (lf 100617327796375) (lf 15906726115) (lf 16912449626) (lf 100617327796375))) (node (node (lf 10403111059) (lf 98531217821732469624815622) (lf 68727262117948) (lf 10403111059)) (node (lf 106113677893777) (lf 14832836821) (lf 15369207836) (lf 106113677893777)) (node (lf 12685025453) (lf 436899747296051232) (lf 15436562534) (lf 12685025453)) (node (lf 136901614297257) (lf 9298240007368016167116) (lf 131956831289446) (lf 136901614297257))))) (node (node (node (node (lf 1204359) (lf 136902151184553) (lf 1974479) (lf 133056611369066)) (node (lf 14161436819) (lf 127008023044231) (lf 139104597278908) (lf 14161436819)) (node (lf 123708011454617) (lf 48384350765126) (lf 138548935098396) (lf 123708011454617)) (node (lf 11879702699) (lf 123709890961569) (lf 16912957564) (lf 11879702699))) (node (node (lf 13355901063) (lf 106115557187757) (lf 63779392733266) (lf 13355901063)) (node (lf 48932092846089) (lf 58829174300683) (lf 83572547584016) (lf 48932092846089)) (node (lf 1482925) (lf 66526963769369) (lf 16241279011) (lf 1482925)) (node (lf 132504104607913) (lf 2007269) (lf 15033983072) (lf 132504104607913))) (node (node (lf 13624369291) (lf 106115557171377) (lf 68727597867093) (lf 13624369291)) (node (lf 85772310036618) (lf 936862535504150670) (lf 138548129792016) (lf 85772310036618)) (node (lf 11879653543) (lf 9150562459341049888920) (lf 15436464230) (lf 11879653543)) (node (lf 12416622771) (lf 136904835915945) (lf 136353267253326) (lf 12416622771))) (node (node (lf 927820697673220230) (lf 1679555) (lf 66528238829624) (lf 927820697673220230)) (node (lf 2214830105) (lf 8855446076609906933904) (lf 136349643374616) (lf 2214830105)) (node (lf 129205167038635) (lf 123709890863261) (lf 16107618416) (lf 129205167038635)) (node (lf 100617260679318) (lf 1941613) (lf 133055940280416) (lf 100617260679318)))) (node (node (node (lf 1335435) (lf 9150449853405299277976) (lf 1925295) (lf 136355548954736)) (node (lf 1677910035) (lf 14564270279) (lf 3178789) (lf 1677910035)) (node (lf 352291) (lf 119311441748119) (lf 1523875) (lf 352291)) (node (lf 1450033) (lf 123709823778976) (lf 1572954) (lf 1450033))) (node (node (lf 22541666230281) (lf 139100906021045) (lf 134706483716275) (lf 22541666230281)) (node (lf 119307817394325) (lf 14027432139) (lf 12214992912) (lf 119307817394325)) (node (lf 1368103) (lf 119311441764505) (lf 16912769148) (lf 1368103)) (node (lf 102816619602099) (lf 56631426072614) (lf 15705071722) (lf 102816619602099))) (node (node (lf 42333143965709) (lf 869298094524989600) (lf 139104664576213) (lf 42333143965709)) (node (lf 103914654638235) (lf 53331750412305) (lf 12215058456) (lf 103914654638235)) (node (lf 12416589993) (lf 50583642390554) (lf 16644423800) (lf 12416589993)) (node (lf 12685090997) (lf 8855486620552901755048) (lf 131955757547606) (lf 12685090997))) (node (node (lf 2951695242168969052172) (lf 1745101) (lf 136905574121656) (lf 2951695242168969052172)) (node (lf 6509830169) (lf 133605092925651) (lf 12215091228) (lf 6509830169)) (node (lf 8633859947400709554314) (lf 1135030266232471756) (lf 1573050) (lf 8633859947400709554314)) (node (lf 106115288719541) (lf 139104396091627) (lf 15704342629) (lf 106115288719541)))) (node (node (node (lf 873787397950750854) (lf 103366643826858) (lf 1080992568866095278) (lf 138555109113976)) (node (lf 100615582834823) (lf 15638077641) (lf 3178821) (lf 100615582834823)) (node (lf 1859747) (lf 972895731106496662) (lf 14362632278) (lf 1859747)) (node (lf 97318524526737) (lf 8634112179769926238370) (lf 15705047146) (lf 97318524526737))) (node (node (lf 900812294652502150) (lf 106115557138589) (lf 134156727894194) (lf 900812294652502150)) (node (lf 7969822186296669536392) (lf 15906611405) (lf 113259361976336) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 136903762043081) (lf 1425475) (lf 127005875314855)) (node (lf 102816619585683) (lf 15504007367) (lf 16644595832) (lf 102816619585683))) (node (node (lf 43431850270727) (lf 106115221553312) (lf 136905641074869) (lf 43431850270727)) (node (lf 121508719763613) (lf 123709085573321) (lf 113259898847256) (lf 121508719763613)) (node (lf 15637881001) (lf 53332555816989) (lf 1597622) (lf 15637881001)) (node (lf 101717107957927) (lf 59380809351210) (lf 16107044954) (lf 101717107957927))) (node (node (lf 7674638256168252833928) (lf 56630151028807) (lf 2072701) (lf 7674638256168252833928)) (node (lf 53328528744465) (lf 14564368595) (lf 113260167282716) (lf 53328528744465)) (node (lf 11879686315) (lf 1135028616360984732) (lf 1523802) (lf 11879686315)) (node (lf 106115288719513) (lf 139104396091565) (lf 16644874360) (lf 106115288719513)))) (node (node (node (lf 10134610055) (lf 1548349) (lf 16175145137) (lf 10134610055)) (node (lf 118209782145159) (lf 15638012041) (lf 3211591) (lf 118209782145159)) (node (lf 1482915) (lf 66526963769431) (lf 15436374118) (lf 1482915)) (node (lf 132504104607919) (lf 958565) (lf 16913006716) (lf 132504104607919))) (node (node (lf 10403045515) (lf 139101174472861) (lf 2007157) (lf 10403045515)) (node (lf 1946378259) (lf 43985767317518) (lf 128652524994576) (lf 1946378259)) (node (lf 6715398561535624495238) (lf 136903762026649) (lf 1425498) (lf 6715398561535624495238)) (node (lf 6863008549520194945170) (lf 66528037642343) (lf 15369617486) (lf 6863008549520194945170))) (node (node (lf 113811198713999) (lf 1728707) (lf 9298276040562678857908) (lf 113811198713999)) (node (lf 270363) (lf 132506252353737) (lf 126454038577176) (lf 270363)) (node (lf 1342096881098178570) (lf 68725718491165) (lf 15033876576) (lf 1342096881098178570)) (node (lf 828762948696850582) (lf 15906726059) (lf 15369764960) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 118211393167559) (lf 68726725247036) (lf 12013723795)) (node (lf 123705863938193) (lf 16443449557) (lf 128653330300956) (lf 123705863938193)) (node (lf 15906250925) (lf 53332488683552) (lf 15704997994) (lf 15906250925)) (node (lf 136901614297241) (lf 9298240007368016167084) (lf 133056342933606) (lf 136901614297241))))) (node (node (node (node (lf 1335431) (lf 136902151184537) (lf 1974447) (lf 136355146301546)) (node (lf 954862087250813074) (lf 7896134315035445444742) (lf 139104060407996) (lf 954862087250813074)) (node (lf 123708011454609) (lf 48384350765078) (lf 1425443) (lf 123708011454609)) (node (lf 11879702695) (lf 123709890896033) (lf 1597632) (lf 11879702695))) (node (node (lf 13356032135) (lf 106115557187741) (lf 63779392733234) (lf 13356032135)) (node (lf 101715094462613) (lf 927853687049044106) (lf 85771570872336) (lf 101715094462613)) (node (lf 1876141) (lf 66526426767385) (lf 16241680498) (lf 1876141)) (node (lf 132504104607889) (lf 57181517660230) (lf 1876163) (lf 132504104607889))) (node (node (lf 7453250302387237781643) (lf 106115557171361) (lf 139104933028083) (lf 7453250302387237781643)) (node (lf 102265051635858) (lf 1712209) (lf 85772107743256) (lf 102265051635858)) (node (lf 12416524455) (lf 9150593986187708924056) (lf 15704899690) (lf 12416524455)) (node (lf 12685058227) (lf 136905372803273) (lf 138552290541646) (lf 12685058227))) (node (node (lf 927837190414786698) (lf 1745091) (lf 66527433523256) (lf 927837190414786698)) (node (lf 2214830097) (lf 8855446076609772716176) (lf 138548666662936) (lf 2214830097)) (node (lf 102816082649227) (lf 139103322218653) (lf 16241836146) (lf 102816082649227)) (node (lf 1515577) (lf 68727060930667) (lf 136354475212896) (lf 1515577)))) (node (node (node (lf 1597579) (lf 103916399648939) (lf 1892559) (lf 138554572243056)) (node (lf 5838675991) (lf 15638012103) (lf 3309861) (lf 5838675991)) (node (lf 1368227) (lf 119311441649815) (lf 1573027) (lf 1368227)) (node (lf 62125695672337) (lf 123709555343520) (lf 15033958496) (lf 62125695672337))) (node (node (lf 40133852274697) (lf 103916399599773) (lf 134706483585203) (lf 40133852274697)) (node (lf 119309428007049) (lf 14832738507) (lf 12483428368) (lf 119309428007049)) (node (lf 100617059377319) (lf 123709622509769) (lf 1491118) (lf 100617059377319)) (node (lf 100617462112403) (lf 128108608643271) (lf 16107724912) (lf 100617462112403))) (node (node (lf 95117487743115) (lf 106115490054320) (lf 139104664576181) (lf 95117487743115)) (node (lf 121506840682651) (lf 62127843434513) (lf 12483493912) (lf 121506840682651)) (node (lf 11879653513) (lf 50033282596890) (lf 16912859260) (lf 11879653513)) (node (lf 16443187381) (lf 9150634525732254580904) (lf 136353804124246) (lf 16443187381))) (node (node (lf 2951695242168969052168) (lf 1876173) (lf 136905573990584) (lf 2951695242168969052168)) (node (lf 6509830161) (lf 133605092909203) (lf 12483526684) (lf 6509830161)) (node (lf 8633913990596238000266) (lf 1008927826794610844) (lf 1597626) (lf 8633913990596238000266)) (node (lf 101717107974297) (lf 132507057873101) (lf 15705350250) (lf 101717107974297)))) (node (node (node (lf 1105927) (lf 103366643826842) (lf 62129722695761) (lf 1105927)) (node (lf 118207768879239) (lf 14027399305) (lf 3195205) (lf 118207768879239)) (node (lf 10773348927599370633250) (lf 118761685827734) (lf 1335386) (lf 10773348927599370633250)) (node (lf 106114751783081) (lf 8929260084949279064226) (lf 16107700336) (lf 106114751783081))) (node (node (lf 900812294652559497) (lf 139101174472885) (lf 134156727763122) (lf 900812294652559497)) (node (lf 7969822190145161576584) (lf 14832738445) (lf 9664413712) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 119311441666201) (lf 1597614) (lf 100617059360903)) (node (lf 133603213631667) (lf 15504007335) (lf 16912449603) (lf 133603213631667))) (node (node (lf 5301739535) (lf 581699) (lf 9298276040563618513076) (lf 5301739535)) (node (lf 6936696433977169445004) (lf 132506252353743) (lf 117657945423896) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 68725718605853) (lf 13825917006) (lf 15637749897)) (node (lf 101717107957911) (lf 59380809154602) (lf 16241279066) (lf 101717107957911))) (node (node (lf 10134659219) (lf 56630687948871) (lf 68727262249052) (lf 10134659219)) (node (lf 106113677893785) (lf 14832804051) (lf 10469720092) (lf 106113677893785)) (node (lf 12684992683) (lf 1843297) (lf 15033909344) (lf 12684992683)) (node (lf 136902151184567) (lf 132507057627309) (lf 16913309820) (lf 136902151184567)))) (node (node (node (lf 11208351879) (lf 68723570810909) (lf 132507057856721) (lf 11208351879)) (node (lf 819738705199775878) (lf 8560262142083443769480) (lf 3318163) (lf 819738705199775878)) (node (lf 1417385) (lf 53332287348761) (lf 15704342563) (lf 1417385)) (node (lf 106114751766673) (lf 1876195) (lf 13826023502) (lf 106114751766673))) (node (node (lf 11476787339) (lf 9298023808194401697964) (lf 68727597867123) (lf 11476787339)) (node (lf 6107144219) (lf 43985767284750) (lf 131951059927056) (lf 6107144219)) (node (lf 8486285992611741450374) (lf 136904298930377) (lf 15033811040) (lf 8486285992611741450374)) (node (lf 8929043885775664726162) (lf 66528037642281) (lf 128656685744206) (lf 8929043885775664726162))) (node (node (lf 113811198697611) (lf 1859779) (lf 2039929) (lf 113811198697611)) (node (lf 221207) (lf 123709085524113) (lf 128653061865496) (lf 221207)) (node (lf 102816082665643) (lf 139103322218709) (lf 1876150) (lf 102816082665643)) (node (lf 101167352135846) (lf 130307900334251) (lf 126458870415456) (lf 101167352135846))) (node (node (lf 14161207443) (lf 127008023060679) (lf 139104664395965) (lf 14161207443)) (node (lf 123708011454621) (lf 14564368533) (lf 131951865233436) (lf 123708011454621)) (node (lf 15906218125) (lf 53332488618016) (lf 16107651184) (lf 15906218125)) (node (lf 106115288703129) (lf 8855504637150434525356) (lf 136354877866086) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138230bc29304e1 0x138630685e3064a 0x9c201fc03f00c5 0xef42304337866e) (w 0x17ec16884ba8c33 0x18760a381e08c37 0x187e0ef812d0751 0xe0230bc2ad0c2d)) (q (w 0xd5427f4621858e 0x3d41c044ff8baa 0x25c18b462385a2 0x44c0dd80148c4b) (w 0x18a60e7845c8c4f 0xa2e1458293062d 0x119a1d5c3bd0755 0x7140de462b877a))) (q (q (w 0x5dc0bc84828c5b 0x167411385848c5f 0x18ce0ff812a8c63 0x18c411e82330ad9) (w 0x168428a80148c63 0x81c1a084728b43 0x11ce1d083a50bea 0x5231ac1a504a9)) (q (w 0x30c28bc5a30a2e 0x522d1c5750182 0x5231bc52d0b72 0x52287c5870a1e) (w 0x522d2c5190b4a 0x902286c56f0a1a 0x18e6128825502f6 0x1244130848b0935)))) (q (q (q (w 0xd8c1af82708917 0x126e10186328923 0x31a196c32d066d 0x14ca063c0c90016) (w 0x9c2064c5890826 0x146c00a433785a6 0x155428580148a37 0x18ce0c982528aab)) (q (w 0xc742b4463b8476 0x4aa31ec55d0ab2 0x65c095463f8296 0x157c285852f0446) (w 0x126a320c17b0aa2 0x89411485f70a5a 0x19160c9812a8c87 0x191e2fb852d0a9e))) (q (q (w 0x157c28582250935 0x65c2a7450b8aa2 0x145409546478c8e 0x44c10a45158b96) (w 0xe9424145cb8222 0x172c24d86498746 0x17dc296812a8937 0x7fc101849b0a5b)) (q (w 0x172e11d82528937 0x1912325c44708dd 0x5d410a4645832e 0x18fa326c225049e) (w 0x11bc23883a50896 0xe9421a463f821e 0x14fc0b385a48c9f 0x43c08981e48ca3))))) (q (q (q (q (w 0x96412e83188ca7 0x195e0ce824e8cab 0xd2a32cc4470869 0x19142e5465b85d6) (w 0x17742f4853f0256 0x54409545198a32 0x5ec237847103a6 0x43c08981de8b97)) (q (w 0x117c1a084730b96 0x7d4082825104aa 0x11e063804688e7 0x31e28485370029) (w 0x172e32a86530029 0x144e2cf85130029 0x10ca2cfc1c90111 0x4fa322c39f074a))) (q (q (w 0x6b410a4653821e 0xe94236465d8446 0xc742a6465f8742 0xd5c2e846618a76) (w 0x82a331c4f90bd2 0xf52332c11f024a 0xf9c23b466787ce 0x7140e682168cd3)) (q (w 0x122625084888cd7 0x19b608b8001091a 0xca1d6c12d0759 0xf9c23e466f8536) (w 0x4541cf83968ce3 0x19ce1ac8476872f 0x10a233ac2fd08b1 0x7cc127467785d2)))) (q (q (q (w 0xe0e16883828cf3 0xe2233dc301090d 0xeec23342d785ae 0x19fe11484848cfb) (w 0x194a340c32108cd 0xef4231461d8c3a 0x1a1617d82708d07 0x9c2343c027062d)) (q (w 0x9c2344c329065e 0x10fc212468b867e 0x1a3e08f820c8d1b 0x11ac23881cf08b5) (w 0x1a4e0e282088d23 0x11ac23781550799 0x1a5e0a884708d2b 0x79216ac2d5066d))) (q (q (w 0x132400a43378c3a 0xb0418844c989a6 0x9540e6825289a7 0x48409281a90d33) (w 0x424484948d37 0x10341ca400184c2 0x74c22e44898822 0x46400a449588fe)) (q (w 0xb7616e82708233 0xe2a34ec1b703c9 0xd1434fc38f0562 0x86a350c26904da) (w 0x89410c46a3836e 0x122e24581168d4b 0x1a9e1c682930715 0xa1a1cac39f0729)))))) (q (q (q (q (q (w 0x9b41b94287851a 0xb441c0437186e2 0x5940a3812a86e7 0x86c0f081e5039a) (w 0x1892354c1b7042e 0xc04219432d865a 0xf2c19a846a8c4b 0x11ac0aa846e8d57)) (q (w 0x26c04e801482ab 0x1abe0db843a8d5b 0x11620d7c1af03c1 0x1182358c1cb085e) (w 0xf9c1e946b3887a 0x1ade07b82508d6b 0xb72345c3390d15 0x2fc1a642dd85b2))) (q (q (w 0xa8c1ec46b98546 0x72c0e9821487b3 0xef419284668d77 0x1af60db843488cf) (w 0x1afe02b82cd0579 0xdf2360c16b0d45 0xd4c1be46c3864a 0x1b1e16683808d8b)) (q (w 0x11e2364c1450ca5 0x9dc18446cb843a 0x1b3e1ac837c8d9b 0x1522368c6af0a61) (w 0xef41d346d38c32 0x11aa36ac5450a92 0xd4c1bc441f883e 0x10ca36cc54f0daf)))) (q (q (q (w 0x40c17046db87b6 0x40e20083890716 0xc4a369c6d30a89 0x1b4236ec311004a) (w 0x15c15f46d1885a 0x1b441ed843a8dbf 0x9dc29c46d18db6 0x14ba370c6d50db7)) (q (w 0x41412846d18da2 0x1b960d2824e8dc7 0x1b9e36e82890621 0xde2374c43d08ed) (w 0x1bae2a186950636 0xe22376c3310d29 0x6dc29846ef8662 0x8c32946f18a5e))) (q (q (w 0x1bd60ef81e10de7 0x4ac0fd83ad03bd 0x48437943ad8896 0xde2379c1df03c2) (w 0x10bc37546f78596 0xb2c37483db086a 0x1b441f2840b0a72 0xfc42a783530a92)) (q (w 0x1bae17c86948dd3 0x150c374827105ea 0xdfa374c6d10a6e 0x14e4165834b01ba) (w 0xfc42a783530816 0x152429f86d105d2 0x1be613b830481bb 0x198437c840b0a71))))) (q (q (q (q (w 0x37413882ed0a76 0xba429b85430dd2 0x100429f85450da2 0xacc1c440dd8a7a) (w 0xbb41988271056a 0xe2418d83048dd3 0x14ec17482b50566 0x9c434586ea8df7)) (q (w 0x102c36d86fa8dd7 0x37437486eb0a76 0x15142a185370da2 0xbdc20f83888db7) (w 0xfbc138868b05f2 0x1b4429b85430db6 0x10f430c43ef81ba 0x1bc421a441f8a9a))) (q (q (w 0x107e18d841f0db7 0xe22374c6f90a75 0xacc15a83db083e 0x15141f7854901ba) (w 0x9dc19083048567 0x102c08185390996 0xbd417b853b060b 0x150c159827105da)) (q (w 0x37436882e90a6e 0x10042a283ef0a9a 0x14c4354852e81bb 0x14c2159c5430a12) (w 0x77a1edc5330452 0x1fc0f043ef83e6 0x112c0d884348d53 0x37620480dc8da3)))) (q (q (q (w 0xd2a37dc3c108d5 0xd441bc46fd8176 0x1b5c2a784470902 0x14dc373831b01ba) (w 0x102c2a485390596 0x1bfe22384808daf 0x1b5c29e46d98db2 0x1c0620586e68daf)) (q (w 0x14dc36b853f0662 0x11a623481e08daf 0xe4421b864d0759 0x14cc35781b703ee) (w 0x52c1e643ad8a62 0x12aa382c4710e07 0xb1c167838d01fa 0x14bc28483ac858f))) (q (q (w 0x150c205853904ee 0xeb62a286d70a76 0x10dc356862903c1 0x1b5e29881b702d6) (w 0xc4418c8099068d 0x1c2616884aa8e0f 0x14f224cc49904c1 0x1c3637b870b86a6)) (q (w 0x19740db845d086d 0x14bc36b85310a66 0x11d429b85430a12 0x10ec0e5845c8daf) (w 0xeb436b470f8866 0xe9e13b83a68daf 0x15341de840b0a72 0x1c3c1c885450a92))))))) (q (q (q (q (q (q (w 0x14ec2a183ad08ea 0x1acc21946d78dae 0x15242a283bd0722 0x9cc383852e8d67) (w 0x1b9c18d86b30daa 0xeb42a685370816 0x1b9c18d84608e23 0x1244240843d0816)) (q (w 0x150c29b80dd0e22 0x15241d6854d077a 0x1c4636b854f0a8a 0x14e413b86b30da9) (w 0x15342a286610816 0xf6c24346b38a76 0x1c44359853f0922 0x14dc06e86d70a9e))) (q (q (w 0x1b9a1d6c3ad0a86 0x15c15e46b38662 0x1c461a9837e8daf 0x1b621d6c4010759) (w 0x1a54165831b05f6 0x102c20085390a92 0x14fc22480dd0a86 0x1a2c20086948db3)) (q (w 0x9b429b85430db2 0x1b6629e83ad0892 0x198430c84010a91 0x151429b840b0dce) (w 0xbf421e86d90a9a 0x14dc3804713875a 0xef419084608e03 0x40c2a484cb0e2b)))) (q (q (q (w 0x1c0429d840b0802 0x153413687130a7e 0xbf421e85450db2 0x1522081c3ad0602) (w 0x102c29c84010e1a 0x153c18d83290a7e 0x40c1d682fb0902 0x9dc36a43ad81ba)) (q (w 0x102c20086e08e03 0x14ec21983910a8a 0x40c36c854d075a 0x1b860828532875b) (w 0x152429d83bd074d 0x102c20085390dce 0x1b642a685450a6e 0xeb408184330722))) (q (q (w 0xeb624884808207 0x40a141c2830621 0x41c29941038812 0x1514380853a8db3) (w 0x1c0620585390802 0x14c2386c6fd0a79 0xd44174870d0436 0x1c4e081843107c2)) (q (w 0x14bc09581f303c1 0x14cc10a82250446 0x1c5e2a185090a62 0x33427583570e19) (w 0x14c429e82150436 0x10c438b40cd8716 0x334081830d07c2 0x153c380871305d2))))) (q (q (q (q (w 0x14dc06e842b075a 0xe4421883e10a86 0xc6c37440cd8206 0x3342a686950dda) (w 0x40c17485430856 0x100420585390a8a 0x1bac182854c819b 0x150c13682f505ee)) (q (w 0x100408182e90a6e 0x51c09f43058a8a 0x21429781e103ca 0xc14178800500fe) (w 0x14ec08185370a12 0x151420f8548827f 0xabc15686ef0712 0x33420080dd07c6))) (q (q (w 0x40c09f82ed04e2 0xd2a06ec5430a6e 0xc1627582ad817e 0x9c41b2835105d2) (w 0x4fc2a1853705da 0x153220fc1030a7a 0x10c618d83310da6 0x14bc06286ad0565)) (q (w 0x14dc284853301fe 0xafa159c53102d6 0xacc1c5450984e6 0x1bc421a843d0862) (w 0x4fc17780dd083e 0x33606684010206 0x11ba06ec0570955 0x97c1cb410383ee)))) (q (q (q (w 0x1e603c859e827f 0x702159c1150729 0x43c09e41c18226 0xbc612e82f0827b) (w 0x116a1cac3a508b1 0x4541cc4397874a 0x6fe08981be8733 0x5ba179c25d05e5)) (q (w 0x4440b6416f8222 0xa9e12d82a682db 0x115a144c2590511 0x44c0de441f874a) (w 0x10c61d28628837b 0xaa222bc3a508b9 0xe8c1ff42a984b6 0x96e12d861687ff))) (q (q (w 0xfea1e6c3a10799 0xe8c1fe43fb8746 0xf3e1d083ce87fb 0x19d222cc1130c59) (w 0x454244445b874a 0xa1e12c828688bb 0x1252244c3a50d61 0x95c13d44958602)) (q (w 0x576086815c84af 0x126a13dc1f50a15 0x123408b449b8c86 0x45e2478116891b) (w 0x124a130c49704c1 0x128c130448f8942 0x124e24f849884c3 0x52087c10f0029)))))) (q (q (q (q (q (w 0x45400a411d823a 0x4460888014822b 0x52089c1130029 0x147400a411b8236) (w 0x12662938014892f 0x5224fc5230029 0x14a400a44a189d2 0x13a629080148947)) (q (w 0x4aa00ac4a90029 0x340954007800e 0x46008812a801b 0x146a095c5110255) (w 0x97c15944a98b4e 0xe661cf83988a17 0x122222ec39f08b9 0xe9424a448985f2))) (q (q (w 0x45612f8114892b 0x125a095c5a70255 0x16cc24c44978b52 0x127e2d7849e8933) (w 0x128a250c4f30941 0x16b427444a38b6a 0x56259801489d3 0x10ea066c4090199)) (q (w 0x33429b82b30de2 0x12cc17c86da8967 0x150c13880cd0566 0xacc36d44f38a6e) (w 0x44a159c0cd0a6e 0xd22288c00d000e 0x147629c851b8546 0x148617880850869)))) (q (q (q (w 0xb4e16c82d30829 0x49416cc04302d9 0x125422b8217042a 0x1fc19b45238922) (w 0x10c0624337800a 0xd441b283048a4f 0xb4c174853d0712 0xc1606684f30966)) (q (w 0x150c29b85230a61 0xc06282168a47 0x834329824701fe 0x7840f281cf028e) (w 0x1b8419b8345061a 0x148c1c685310a5e 0x85c0bb816c868b 0x20c294c21b0a47))) (q (q (w 0xbc4298859f8016 0xb4c18283450662 0x10bc279826d019a 0xd3a159c2b30966) (w 0xbdc31242d38546 0x10d417c843a860b 0x152415186b4868b 0xd3e20784030a72)) (q (w 0x151a259c40f0a71 0xe442a7853d069e 0xb821a7c35f060a 0xe241c584f38db2) (w 0x1bc421b82fd0b4f 0x9c41a782bb0806 0x33429b82b30a86 0x13ca2d4c2b30966))))) (q (q (q (q (w 0xe2c1c482b30806 0x9c41a785a905ea 0x33415985370a86 0x1ae21a7c2b3081e) (w 0x16a627584f386ae 0xbc206ec0dd0579 0xb3c36b45ad80fe 0xb6c07e838c8b67)) (q (w 0xd9416380dd06ca 0xa8c2a484f309d6 0x12cc066834f0a8e 0x1c06340dd8566) (w 0x10da07ec00d0022 0x100c06e42c785d2 0xfe416c40dd8566 0xd8c2438217042a))) (q (q (w 0x33429886f107b6 0x3361a780dd0a9e 0x31a06ec229090d 0x77a159c09b013a) (w 0x148c351434f828a 0x33429e4363836e 0x148e1778318819b 0x16d621f83930849)) (q (w 0xafa30bc1f50995 0x1b5202ac05504f2 0x9cc20585470726 0x196c29d86e70622) (w 0xbdc17d8351017e 0x152c29e836109d6 0x14dc2a18271019a 0xbac15642798a8a)))) (q (q (q (w 0x14ec20286e6855b 0x152c17b80bf0cb6 0x14f41b084eb019a 0xbec2a6827906a2) (w 0x9e629b854304e2 0x10fc20486690a8d 0x152c2a683510a9e 0x9c41af8549019a)) (q (w 0x100c13c85370a86 0xbec34a427984f2 0x14dc2a182710602 0x14742a3435f84f2) (w 0x14761758409081e 0x147429d83b10621 0xbec1a8835f08d6 0x9c429e830105ee))) (q (q (w 0x3342a585370a86 0x1014359435f84f2 0x3342a582ad0a76 0x13ac29e82f706a2) (w 0xbec1af86fb06c2 0x14dc2a182710602 0x81407e427984f2 0xc1a1afc5430402)) (q (w 0x132c19083b1811e 0x169e13c85a68a3b 0x9e41c546258816 0xbac370851c8c53) (w 0x18b6066854b0a3b 0x153c1edc3db0909 0xba417c85b50c87 0x103c16085450622)))))))) (q (q (q (q (q (q (q (w 0xe24316853b0b4e 0x150c13880cd0a96 0x151c31482790a6e 0x14ea2d3c6250a9a) (w 0xcec265831b0762 0x9c4194853b05d6 0x3342a585370a86 0xc6c1d845a78b4e)) (q (w 0x3342a5853b05d6 0x18a4194833b0996 0xcee29b854304e2 0x13ac1d8c3570559) (w 0x153a2dac53301fe 0xba417c84810d1a 0x151c2a286e70726 0x14dc20084030832))) (q (q (w 0xe2416b80cd0a96 0x150c138851d0a76 0x3342a582790a6e 0x147617586f88833) (w 0x152c13c85b50c85 0xca429d82fd019a 0x14dc2a182710832 0xcee2a685a70676)) (q (w 0x38220cc43f0c31 0xcec29e45a780ae 0x16d61f384788677 0x122a312c0bf01c1) (w 0x6a21f4c3eb07d2 0xfae12a825102f6 0x18b60d0822504a5 0x9c419d83390c51)))) (q (q (q (w 0xb82314c5370a86 0xce413c83890802 0x1b6429b854304e2 0x190e205833b0c52) (w 0x14e429980ff0b51 0x14ec17584248b53 0x1a541888393087a 0x103c16085450dd6)) (q (w 0x152c2d482d70712 0x9c419c8279019a 0x18a419d85370a86 0xb0632185470a7a) (w 0xb042a7845107b5 0x14dc2a1827104f2 0x10f423742798676 0xb5e1ab834a8583))) (q (q (w 0x21419b4339817e 0xcee0fa86b6866f 0x14cc298852f044e 0x1096010831887b7) (w 0xdea07ec54301f9 0xdac138437b859a 0x1fc17945a986d2 0x10ca314c3170622)) (q (w 0x10d2226c44d05da 0x19d60d88643889e 0xc42346c2350019 0x10fc33446ad84fe) (w 0x1e603c80b48d63 0x86205ac2cb0701 0x10c437946b58452 0x30c10c46b788ae))))) (q (q (q (q (w 0x167a36ac16b0da7 0x59410c459f810a 0x6dc0ef46d7844a 0x2e403b80888db7) (w 0xa8c15e4077816e 0x2de1ac837e8113 0xc5a374c2cb06fd 0x7dc12746eb8502)) (q (w 0x78c0e281c08de7 0xcac13846f983ca 0xcf4138432b866a 0xe5c237433d8686) (w 0x51c0ec813c8687 0x4f618b83b90046 0x1bee22981f108d9 0x85410c8081037d))) (q (q (w 0x1c36204813e8e03 0x576246848f02b9 0xe5a246c1b503c9 0x7ec238448f83a6) (w 0x9e238bc3c50e27 0x1bf238cc26b04da 0x4841cb471b86a2 0x6d4063471d879a)) (q (w 0x11a623484348e3f 0x1c860db81650429 0xdba391c1b7042d 0x111c37f84830466) (w 0x1c961fa84828dff 0x93a290c5210865 0x6dc37a4727844a 0x1cae0a883cc8e53)))) (q (q (q (w 0x1cb61e483c10ca5 0x85a397c3f30905 0x9f4314473183a6 0x10fc23d427d84d6) (w 0x986130849c8e67 0x94224ec26b06dd 0x26c189473583ee 0x75c21c473785de)) (q (w 0x1cee0d280fc8e73 0xbca39ec1bb0435 0x9b41ff473f85ea 0x1d0e1b984aa8e83) (w 0x85a183c2eb060d 0x23c18347458c4e 0x14f41ab847a860f 0xe3419f84908e8f))) (q (q (w 0x113c2424749871e 0x1cee0d0873a8e97 0x120a3a6c20508e1 0x88c298474f82fa) (w 0x1d4e11385308ea3 0x1d4c3aac6cf09d5 0x1d6611180fc8eaf 0x1d5a3adc6f10a95)) (q (w 0xbf41cb475781c6 0x14ba3afc46d0ebb 0x3ec3a1476183ee 0x38c3aa874381c6) (w 0x1d8e110848a8eab 0xc6c2a4875504a1 0x12ac07983728ecb 0x5ec3a880fd0346)))))) (q (q (q (q (q (w 0x1d4c275853f0636 0x1d443ab82548ea3 0xc6c29f85490eca 0x3f40cf84aa8ea3) (w 0x14bc26581ed0c46 0x152418d814d07b6 0x3a41be43db84a6 0xf6c3abc4eb06b2)) (q (w 0x1d4c3ab43db8636 0x1d5c3aa83da8eaf 0x14fc2a785490ea2 0x185c29743db8636) (w 0xdfa3a8c0ed0c2f 0x3a43aac4ab05a2 0x89c07e84eb0346 0x9540bd85310446))) (q (q (w 0x1d5e2a482510e16 0x1d5c3b2c0e306f9 0x194a3b3c54f0a7e 0x7840ef809d081e) (w 0x3f418f81ad0a76 0x12ac080819f0996 0xdfc16582d10a72 0x14c4297847102a2)) (q (w 0x4043aa476981c6 0x1d562a683250996 0x1da6071824f0ed2 0x1da410e82c108f5) (w 0x38c2a487670eaa 0x153c29f83db0eae 0xb0629f854f0e16 0xd7a1edc75106f9)))) (q (q (q (w 0xf6a3a8c531044a 0x3d41bf43db8e16 0x67c26584ab05a2 0x14ba1afc35f040e) (w 0xc9430b475583ea 0x1c2c1af46178a9a 0xf6c30b875104a6 0xb043b2835f8a92)) (q (w 0x13aa1edc54f0a7e 0x15241ed83590e86 0x153c29f82c106be 0xc943b0854c86bf) (w 0xb043aa84cb06be 0x1fc08742c18a7e 0x59c10c435f8046 0x185e199831687b7))) (q (q (w 0x86a385c35506fd 0x10c088474382d2 0x1d5e1a9855a8ea3 0x9c23b0c31f0701) (w 0x15523b2c36506c2 0x1c2af8011001a 0xbf417a84328ecf 0x1dae17a82f08ed3)) (q (w 0x8522d6c2f50b59 0x157c3b3476d8366 0x8d40ff82508ecf 0x6cc22584348edf) (w 0x86404082148ee3 0xd36151834c8ee7 0x1dd60ff82030ecd 0xde0578153006d))))) (q (q (q (q (w 0x2be348871d0d29 0x44a348c73f062d 0xa34144471d80fa 0x1de618c83130eef) (w 0xdba3bdc13903c5 0x1df62428483056a 0x1c9a3bfc65f0be9 0xe4c1d447818342)) (q (w 0xa6414783168f07 0x1e1e23f848e8f0b 0xc6418980210eed 0x1e261a383128eef) (w 0x19b23c5c39708d9 0x109a024c0490096 0x111c35e404b8726 0xf8c10781bc884f))) (q (q (w 0x120424182af038e 0xcac290448187e2 0x10cc042848104ba 0x19b63b48447086a) (w 0x148437f83330411 0x1dfc0de84830452 0x19b409481230746 0x214240845f0ed2)) (q (w 0x6f622384350866 0x14441f982310905 0x11ac22c81c50742 0x2140de846f02aa) (w 0x111c21a843304ba 0xe3c0678374810b 0x11cc2c141bd8712 0x133c2a8856d0aee)))) (q (q (q (w 0x3400384988413 0xd4406e43338be6 0x65c0c9800688b3 0x65c0c985108903) (w 0x19b60bb816e8a43 0x15743ba81050c65 0x143213dc1f504f6 0x14362bc800d000e)) (q (w 0x159437483550ab5 0x13b420984070aae 0x94c07180f704f6 0x7fc0fa8767044a) (w 0x143213dc7550406 0x9ec2a8450d8022 0x64c3b3427b83ea 0x9ec10181ff03ea))) (q (q (w 0xbca0ffc1f50a5e 0xb3c044427b85ee 0x18ce008850e8113 0x16440af8167000e) (w 0x1dd620885928eab 0x7f42cd81e70d06 0x1e360ff85530a66 0x162a3c7c4110a65)) (q (w 0xe4c010832d074e 0x120c2ca850f07f2 0x62c064840d007a 0x1e3c2c983bd0e9e) (w 0x14442cc878d087a 0x1dcc10c81b703aa 0x166c2c38591042a 0x7bc0fc875503fa))))))) (q (q (q (q (q (q (w 0x7fc2b685330aa6 0x1c0068632874f 0x101c2cb46338b22 0x14cc2b68231074e) (w 0x154c0f781f90c66 0x2540f243a783fe 0xd14218478d826e 0x10342ca4431886a)) (q (w 0x10fc35e85988f23 0x164c2cb8683087a 0x1674208840708ba 0x161c2b6859b074e) (w 0x79c299855303fa 0xa8c2c641fd83fe 0x87e10f848a83ff 0x162a1d3c3570e65))) (q (q (w 0x852245c59304ee 0x8c43804793839a 0x19ee33d83948f2b 0x5b415a840707fd) (w 0x18be31784850906 0x1e4a3cbc43f0d05 0x51c0c54793838a 0x19ec20f4799829a)) (q (w 0xb3416885c0883f 0xd4c1aa8504859b 0x12bc1b9857e8cf7 0x1e7622e84348f37) (w 0x15ec2bb84670afd 0xda3cfc4cf0b06 0xa618b8029066a 0xde2bb835509dd)))) (q (q (q (w 0x1de2311c3250c45 0x4dc0f247a18822 0x9b417987888f47 0xd64361478984d2) (w 0x13dc1ac85da8f4b 0x10fc26044f78cf6 0x10fc2eb467b898a 0x1004201850a8baf)) (q (w 0x15341d3854a8f4f 0xdd23d4c4eb0a9e 0x120a3d5c38b0d3e 0xe4c2b047ad888e) (w 0xb2616482be8f5f 0xbe167802f00dd 0x1e4a3d8c22304a1 0xad41ff47b3830a))) (q (q (w 0x1214241816907ff 0x94432082548f6b 0x1ede0cb812a8c83 0xb1a388c2d10e21) (w 0xa8c1eb42c7887a 0x9a4135837487af 0x13de27b866286eb 0x156a331c20504a9)) (q (w 0xffc24247b986ae 0x19042a943ff8906 0x1ece3d9852e8c83 0xe2e1a8831b0715) (w 0x88c12987b30c81 0x1ee433846418aa6 0x13b410e840d0ac6 0x94c2038565044e))))) (q (q (q (q (w 0x94a3d9c52f0aa6 0x154c3d9856b0452 0x1eee0cb87668f67 0x14bc32087b30326) (w 0x1b7404f46418aa6 0xef41d447b38626 0x4c402d818a8f7b 0xb7c13841318332)) (q (w 0xa6438142db85b6 0x1c123dfc46d08de 0x1efc1cb82fd04d6 0x7a419383e88e0b) (w 0x9a417247c183d6 0x60c0ef42e385c6 0x4fe216813e85cb 0xf3a216c229049d))) (q (q (w 0x10b21e7c4210806 0x101c29947c3840a 0x71432b852e8f8b 0x1414441c5835a) (w 0x9c232bc2f30c52 0x104429747c78786 0x1f2e0fb87268f93 0xf323e6c1f703bd)) (q (w 0x14fa3e7c405081e 0xc8426746618cc2 0xc8426647d18b06 0x7dc23847d38ad2) (w 0xc7419084d88fab 0x139418f85e68faf 0xc9426b431f8fae 0x7cc12a44d78b92)))) (q (q (q (w 0xf323ecc1970faf 0xb823edc295080e 0x173a3eec26b04da 0x77a18fc31f09ae) (w 0x172c2d044d78396 0x1f7e09b80a08b97 0x1f860c9823b049d 0x78c0ef807d0381)) (q (w 0xa5e14b80328fc7 0x11c2371c2070dc5 0x942147c311051e 0x6a23f2c207044e) (w 0xe6216dc2dd05b6 0x97c22e439984be 0xd7e12e835e88bb 0x1e1a2d6c30d0b59))) (q (q (w 0x20c13d47878602 0x1c0e1d0870284f7 0x1f923b7c0f70edd 0x4428847e581ee) (w 0x1e8e04e87a28a23 0xcb2147c335051d 0x1914387432d8012 0x1efe32f87be8e1f)) (q (w 0xb221cdc39b07d1 0xc034427584ea 0x4ac288406780ce 0x9f619a827c80d3) (w 0x712164c4130f41 0x199439341c5838e 0xaa602282a8866b 0x10d21f4c5790a19)))))) (q (q (q (q (q (w 0x10921a2c34508ae 0x19b40c54425803a 0x7b411b824e88af 0x14460f6824e8a1b) (w 0x3f2336c68b0205 0x194a3d0c1f303da 0xc5a0e0c1c1000a 0x740f147e78512)) (q (w 0x1fae09c87be8fd3 0x1efa3f6c0830875 0xc3405047ef826a 0x1fc63f581e2861b) (w 0x17423f9c01d0141 0x177c2dd85e50a3a 0x1fde3d082508feb 0x11b23fcc3b70869))) (q (q (w 0x4424b47fb8782 0x65c0c98481001a 0x17ac2c981ed0ffb 0x3400884a28fff) (w 0x7dc400c5f5000e 0x200e0a6819303da 0xc4a402c32508c9 0xa7401a480785f2)) (q (w 0x202618e86ce853b 0x123a405c1a10f95 0x1bcc3ea846d05fa 0x1a40d287c30792) (w 0x7dc32f81c5036e 0x101c298852f1016 0x1abc2cf830c891f 0x2ac1cb87a70802)))) (q (q (q (w 0x9543ea846d05fa 0x1bcc11181f7085a 0x167e03d8216861b 0x694406c4030ca5) (w 0x77c011872d061a 0x14c40fb848f03c2 0x85a186c4070a5e 0x88c092865d05b2)) (q (w 0x77c011880c85b3 0x14c40e2812103c2 0x716203852f03da 0x1403d865303b9) (w 0x79c39d824e891f 0x153c192843f08ca 0x152c265854d0a7e 0x1cb60e2830d080e))) (q (q (w 0x19e21f6c3ed01b9 0x2640f04679834a 0x714203873a901b 0x203e15981e28e77) (w 0x14c412a862d0f41 0x204639d84070a5e 0x204e20387a10a5d 0x188240ac75b0429)) (q (w 0x1082310c81101c6 0xc9431081e70cfa 0x1cec29f81fd0996 0x188618684070a9a) (w 0xfd410a81b70e59 0x7f4297862102f2 0x14c44088813048e 0x196c29d4621880e))))) (q (q (q (q (w 0x6f43ad83570d12 0xfdc35282150a9e 0x1c6416e817907ea 0x14f405f81270a6e) (w 0xe241a886b887ef 0xfdc21083cf0532 0x3fc38c84eb05ba 0x14f420285390c42)) (q (w 0x101c29885370a8e 0x91c200873b061a 0x49e40981271022 0x3f21e7c1b70861) (w 0x101c29881270e4e 0x142a093c73b038a 0x1b6c1fbc345026a 0xe9c2a5875b0843))) (q (q (w 0x153429e854f09d6 0x6dc21043a783e6 0x8743a983a68843 0x49c0f9824f085a) (w 0x101c29785310802 0x49e39d81c5061a 0x7161fa841f0e49 0x151a186c6830a89)) (q (w 0x103c2048539069a 0xd5c05f830d069b 0x153c09385490a7a 0x151a1d3c0ff09d6) (w 0x56c0b283910cce 0x152c3ad82150862 0x10c61b2868882cb 0x9e414581d70429)))) (q (q (q (w 0xc8429d838f0d3e 0x94c0ba84650636 0x14c43d08225074e 0xc6c3d543a78a5e) (w 0x1ea429e46218e32 0x3f40a286db0cb7 0x8740bd8223044e 0x14c4333c25504a2)) (q (w 0x78233ec45f0a5e 0x203c15981330e3e 0x95c02682608567 0x1bc15f806d0056) (w 0x103c29c82cf00ae 0x150423183bd0a8a 0xa44018402b8a6a 0x118c1dd81590772))) (q (q (w 0x4d436d84090732 0x3f41598003061a 0x63412787270446 0xc9c191853b0056) (w 0x13ac25584650642 0x14c433e80ff020e 0x28c29781270a92 0x1b84333402b874e)) (q (w 0x1e82018c45f03fa 0x89c1288253033e 0x3ac07284ab09d6 0xc4265802b01c6) (w 0x14e2015c52f0a62 0x23c20780318b4e 0x9a419883cd0a76 0xe5c236866d0206))))))))) (q (q (q (q (q (q (q (q (w 0x193435281b70176 0x132c38c85370a86 0x38c08f812508e6 0x12ac0fb822504a2) (w 0x1e2a026c175033e 0x4840a281510db6 0x88c083825082b3 0x1340ac80fd0352)) (q (w 0x14f2026c1f70e32 0xcc429d82578762 0xe5c2a582618206 0x1d4c27582230e32) (w 0x33419f863e8523 0x1bcc3e582910db6 0x1512026c1f7009a 0x4b409a83910f7a))) (q (q (w 0x14c40db86db068a 0x1d1a159c54d0a5e 0x151a186c54f043a 0x13aa1c8c4090b6a) (w 0x79c1278753061a 0x153c026854d0056 0xc3609385310a5e 0x49c2a4821d0721)) (q (w 0xb3c02b85088723 0xe6429c83b9074f 0x54436d8409081e 0xeee2978531028a) (w 0x2ec29e83570699 0x3fc27585310d4a 0xeec0d4817504a2 0xe4412881070956)))) (q (q (q (w 0x18621a6c1270a92 0x94411380770636 0x186203bc7190dc2 0x151412482270c42) (w 0xac0f3830d069a 0x14bc2a7804d0a9a 0xe4609385490a62 0x1f04193876308f1)) (q (w 0x7a41ad835d0c32 0x186419187c0864f 0x13ac191c32708ee 0x132c1c8825101fe) (w 0x4840a0814f00ee 0x151429a85410a0e 0x79c186834d0a92 0x14bc026854d0056))) (q (q (w 0x1de2a781270a62 0x13ac26581eb0645 0x1dc1f580ff020a 0x151429a85410a0e) (w 0xac0f3830d069a 0x14bc2a7804d0a9a 0x1ac09385490a62 0x1ca40a286da80d7)) (q (w 0x67c3ac825080ef 0x1ac25581070346 0x153401581e7061a 0x49c2978531009a) (w 0x1e843d8402b8a9e 0x1360d1819f01fa 0x95412982250f41 0x136083804d00d7))))) (q (q (q (q (w 0x15340ba843f1029 0x53e0fb87a1048a 0x1b6c2a6843f0a95 0x53c1f5814502b2) (w 0x9842a6406b80d6 0x3fc275843d087e 0x53e38c804d00d6 0x85410b804306bd)) (q (w 0x1d6c36d843703c2 0x92c124814f0a96 0x1c64026806b087a 0x1b6c3f782b2829f) (w 0x5662a4852f0a62 0x152c148843f0a99 0x1c9c11180fd02b2 0xac0a7843d049e))) (q (q (w 0x49c298852f0a9e 0x153421f8164829f 0x53c0fb87a1048e 0x1c64015804d00d6) (w 0x14c429785490a9e 0x11741e7402b824e 0x10fc2fb404d83ee 0xcca035c5f50be6)) (q (w 0x442518637087e 0x53e0358007001a 0x173c0acc08f01c1 0xe4c21482e90eee) (w 0x17fc30380bb0356 0x1a94029801d042a 0x62c208840d0826 0x57c1128193026e)))) (q (q (q (w 0xfec028818082cb 0x7ae0af86a480a3 0x62c122c1d50429 0x1392130c03d048f) (w 0x7dc0fe843f02ca 0xa84152800082cb 0xb3c07082bd011a 0x170c271844504ea)) (q (w 0x18442fe84c10c0a 0x59430585b10a4a 0x10342098065002e 0xe740fe81270822) (w 0x8940af824700a6 0x7dc0f9814f0326 0x94c08380e303da 0x57c0f582610176))) (q (q (w 0x1340a78193044a 0xac0f681f703e6 0x644016806e8003 0x9d41558493022e) (w 0x1044206860100a2 0x110c20985c7059e 0x184c27384c50882 0x183c30a852b0b6e)) (q (w 0x98412380530002 0x38c07f810703d6 0x64c112815f04a6 0x49c1ce814f02e2) (w 0x7cc0fb81ed03fa 0x312000c02b009a 0x91c0328017800a 0x3fc0af81eb04c2)))))) (q (q (q (q (q (w 0xac0c98253020e 0xb60158413044a 0x17aa026c3bd0f05 0x1a0c24f40518d06) (w 0x3400884a3092e 0x4408a408d800e 0x5961cf8007001a 0x2342f880510be9)) (q (w 0x7cc000802d0822 0x49c0f381ed03ee 0x6b403440018056 0x34008810e8057) (w 0x64c393402d8256 0x23617c839680a3 0x5c6307843f0c15 0x7ae28183570bb1))) (q (q (w 0x1974130c183049d 0x5cc0ae42918446 0x38c3ab837e82bb 0x159425682d10c82) (w 0x3fc2ae80fb024e 0x1544320855309da 0x10fc2b441738f72 0x65c12742a18ace)) (q (w 0x11406242a5840a 0x2ba155c7730432 0x19a42b142b38602 0x5cc0938565081a) (w 0xb4621e85530a5e 0x13342ac805702b1 0x10342b14159895a 0x1f241e6430d87ce)))) (q (q (q (w 0x49c237846d067e 0x10f42a9852f054a 0x1594186817308ee 0x154c297821d024e) (w 0x1a9405d81588647 0xc8c100876702be 0x874152810501c6 0x154432081070a5e)) (q (w 0x6f435241598aa6 0x9a4135829502be 0x104410083cd0ece 0xcc4168846f08d6) (w 0x154423a855702b2 0x14bc10e82a5024e 0x57c38041598aa6 0x6f629785510ece))) (q (q (w 0x566297841302b1 0x10cc174851b0ab5 0x155c206845d0ac6 0x10f4150852f0826) (w 0xc3423b815902e6 0x154c09385650a5e 0x38c374415982e6 0x49c2b285510c82)) (q (w 0x5642ae81730aa6 0x5ce209855682b3 0x14ba0acc52f02b2 0xd5c33842a1881a) (w 0x564093856505a3 0x156c2a982a10ac6 0x15741a98670861b 0x156c18684ed01fe))))) (q (q (q (q (w 0x49c2b285510c82 0xa842b181590aa6 0xc361ac86e882b3 0xaa191c1270f89) (w 0xc9e10d8219045e 0xcfe11581ad0425 0xaa1a6c70d07c5 0x8521c8c19f0346)) (q (w 0x304109439d836e 0x782220c2270777 0x11160db86db0046 0x8c099802b03c1) (w 0x130618f837c8267 0x1212271c41f0905 0x1a1213dc48904f6 0xc4c18c8655051a))) (q (q (w 0x138c3a083948913 0x20c16444e787fe 0x14260e784e689db 0x1fa2292c40d07fd) (w 0xa4c238401f803e 0xd040504293852a 0x6b41cb452b8662 0x3c43674397836e)) (q (w 0xcfe061833e8a6f 0x7822d8c07b0435 0x16de0da821300f6 0x138a2e1c43f0b69) (w 0x14ca2e7c4e702fa 0x26c0f045f5881a 0x78c09a802a8bef 0x83c12745fd83c2)))) (q (q (q (w 0xd2c163847a8c03 0xd2e3af87d4858f 0x1d7423846118792 0x41412a461388da) (w 0x7ec0b246218406 0x8b410b463f83e2 0x199e39886bc8cab 0x136c00680110991)) (q (w 0x13a226dc4db000e 0x17bc008800d000e 0x1a160af87728cfb 0x1a2600880070221) (w 0x7dc0f981650689 0x3400385128d9f 0x1692386c5bd0022 0x1c386801506f6))) (q (q (w 0x114c18d8011001a 0x11c41a8838501c6 0x121c3bf825108da 0x68420e84050836) (w 0x117c372824f034e 0x69e20385308343 0x11b20d0c1a10452 0x101c07e437b888e)) (q (w 0x81410083f5080b 0x8a410a43f58342 0x107611484828837 0x68410282010809) (w 0x7dc10081bc880b 0x8ec3d681a1040a 0x16920d0c3f5080a 0xfd60068011000e))))))) (q (q (q (q (q (q (w 0x3c607980f10949 0x3ce267808f0ae5 0x1016266808f0ab1 0x133607580ed0971) (w 0x125a1fac5dd07e9 0x17ac0068011000e 0x1c9611b82508dcb 0xc1a199c0110665)) (q (w 0x6cc32143078642 0x24c04b81108e5b 0x1cc61e2874c8127 0xe861d283a108d5) (w 0x97c12e82670e1d 0x8940b1839c8e77 0x1d1e0db84368e83 0x5b23a6c07d0625))) (q (q (w 0x94a3a9c45d07c2 0x9dc15f4757833e 0x1a3e092868e857f 0x1aa60dc86a90875) (w 0x14521a0c34108dd 0x94c12a82390406 0x1452101c0f70ede 0x80c3b781970326)) (q (w 0x112c100846e8407 0x2c400d866e8eb3 0x6e0e681d10166 0x1a2a058c4470909) (w 0x2ce1c6838f06ca 0xe363df81cb0e09 0x192c1bd82990e55 0x2c414c85a88cdf)))) (q (q (q (w 0x11ba345c64b06f6 0x1bec22983cd0532 0x71c0e681de8df7 0x1ccc1c586188e57) (w 0x1d6e09787e28717 0x71c090801b03b9 0x140421f85048037 0x185436285d8838f)) (q (w 0x1b160af802a8a03 0xc9a369c1670da5 0x5dc121475f8186 0x1792121c2170436) (w 0x12fa3b1c1b70e66 0xb3616684b50596 0x11ba0acc1590ad5 0x3434444b58f0e))) (q (q (w 0xc741b944bf8256 0xcce2f983328ad7 0xdfa344c2cd0701 0x43c0ef4783859a) (w 0x1e2e003800d0f0f 0x1ea630783530ba9 0x1eb62628353096d 0x11c23dcc1350fc5)) (q (w 0xac37a43c18782 0x5e00180168f7b 0x1f06006802b0ca9 0x1e2a019c0330171) (w 0x44c3c3478b80d2 0x1f1611887208f0f 0x7be0f781b11019 0x1f2606180c10b49))))) (q (q (q (q (w 0x12823f4c39708dd 0x1fbe00680070022 0x340038011093d 0x20461188632901f) (w 0x1ae2409c44b08d9 0x5d425f435586aa 0x139c0d280688d73 0x16ca0d2c2290c92)) (q (w 0x3bc25345b38546 0x8dc1ff481581d2 0x443c54817824a 0x1e4406478b8256) (w 0x49c16040798132 0x39e07384f89033 0x134227cc2250ead 0x3a4263475781da))) (q (q (w 0x17c4407481b81da 0x135419285c4901f 0x207e1928582903b 0xac410c4bf0835) (w 0x3d425348238c92 0x133a078c0f1098e 0xd6428140f5903e 0x1eb41b987a8898f)) (q (w 0x131e26386148f53 0x1eb60d180fb0cc5 0x5140a886db0695 0x138240fc1f30242) (w 0xdf41bf881d0596 0x13dc260437f86ee 0x3bc07684a48983 0x12960f9863481df)))) (q (q (q (w 0x1182270c77f00d1 0xd8a20bc477082e 0x1ec39e86af07c2 0x4d4050800b066e) (w 0x6dc36d844503c2 0x18d6112872086c7 0x1de2390c3910de9 0x1cf60f18319004e)) (q (w 0x1b3a40ec30f0771 0xfba412c1ed00d2 0x1b3a1fbc12107ee 0xedc28546cf83da) (w 0x1a740fb83cf104f 0x452414c1b703c2 0x1a32415c09b013a 0x4843dc468d8472))) (q (q (w 0x197c40587bc8f73 0x6b416c47bd83ee 0x203c05a870c85b3 0x1e263c483fa905b) (w 0xf3413582990685 0x7dc37a81ad0696 0x53c30c85ea8687 0x6b440788010056)) (q (w 0x7cc0908610905f 0x20c606780168c23 0xffa419c5ad0865 0x20cc325474f8e9e) (w 0x8ec3974833888e 0xc6414683468e5f 0x514127428d8626 0x1cba41ac1df0dea)))))) (q (q (q (q (q (w 0x107e11d83f3083e 0xe5201bc0370ae9 0x4421cac45b100e 0x97419b81f3088a) (w 0xf8433a86af097e 0x10c32484150c6a 0x8a41ce81b7042e 0x94c4188110866f)) (q (w 0x1224242445b81ba 0x68c3904489872a 0x78c0a2802a8e43 0x8a4324842d03c2) (w 0xde620b8378900f 0x5d40bc808308b5 0x1d041ce86af042e 0x203a20bc229036e))) (q (q (w 0x1f3222dc76f0472 0x6a2418c011021e 0x1a34126483782fa 0xdcc261424d81ee) (w 0x2440d7468d8c1a 0x54412086f2835f 0x1c143f14839823e 0x9c329483b8cbe)) (q (w 0xbb40a48078907b 0x1e604c831303c6 0x52637a81c10fc5 0x182c30181710095) (w 0xb641db83448383 0xbb620481b70db6 0x149a27dc4fb0fdd 0xac20d8217091e)))) (q (q (q (w 0x123e11486490f02 0x9443ea80ab100d 0x20923f7c1f50452 0x7cc0fb873b0236) (w 0x53c402411b8952 0xaa2412c4db1002 0x55c14e42a9855e 0xa762f587fc82af)) (q (w 0x167a20fc125083d 0x6b4333459f80fa 0x18460d086108ccf 0x5720e2c1250389) (w 0x73400d410d821a 0x5760fb834a8037 0x10821a5c65f0e09 0x197c1c644218242))) (q (q (w 0xa460f68290871b 0x1c1639381750d49 0x53c27d83e70ce5 0x19ce33e880f0a5a) (w 0x70630681c10bf5 0x8621280210d21 0x542518623093d 0x5e425f44258992)) (q (w 0x1ff603488208d23 0x160c26780370d85 0xe4c24b403786ee 0x1b0e0ba816c892f) (w 0x1c923ebc1a30fad 0xf9c2f0472583da 0x20fe0f9842c9043 0x18d436783630e51))))) (q (q (q (q (w 0x20fa1b1c409036e 0x85c3488179034a 0x8a427186490d6a 0x105c41381e482f3) (w 0x5b4062801300f6 0x6dc1ce82170086 0x97421941a58452 0x1ec60f687b08e53)) (q (w 0x13ba413c7d10ae5 0x44a41fc57506ae 0x1a9410a87730186 0x11060da84409083) (w 0x2002421c1f307d1 0x2002422c2350472 0xcca423c2250446 0x20c2424c2250446))) (q (q (w 0x4ac2708007001a 0x197c22f8223103e 0x572095c17b03ee 0x106a0aec12102a2) (w 0x173c1f986910056 0x1b3a270c64909c6 0x207e0db839d02ea 0x1da15fc2cf057d)) (q (w 0x894367483185da 0x16cc2ba484b836e 0x94c0ba8822909b 0x213e3928229073a) (w 0x12c01283b90a89 0x1b840da81ab0142 0x151c21f81df03c6 0x152c29882c10a9a)))) (q (q (q (w 0x65c323814502a2 0x21461cc81f30242 0x1e0c2f387630bd1 0x7c050810109ee) (w 0x89c10784130316 0x1f8c0ef81e3036a 0x48407182c1025e 0x7cc428824f043a)) (q (w 0x151c2e1854e8ec7 0x214e2a585490a9a 0x1f40c5801f0141 0x4bc0ef81e3041e) (w 0x188407f824110a6 0x87408f81210ec6 0x1d8e0f98851049e 0x15122e4c7f50b91))) (q (q (w 0x1b8420484cb0e2a 0xb042a6853b087e 0x65c323854b0a92 0xb023fac7630242) (w 0x10fc38a4851881a 0x14ec2a284cb0e2b 0x152c2a4854d0a9e 0x2144310840d10a7)) (q (w 0x1d8c20487f50ec6 0xde01b85768c43 0x79c3b1c82507e9 0x17740c986728feb) (w 0x17760c9802b035a 0x17762ee82e50429 0x15d42b982ad0b01 0x92c27b85dd09de)))))))) (q (q (q (q (q (q (q (w 0x77c3ef81e0855b 0x12c2f545dd8b6e 0x6ac015806b0be6 0xb9617285dc80d7) (w 0x17942f184190bbd 0x20bc17245dd8bd2 0xc7c2ee879b063e 0x17cc34685e68be7)) (q (w 0x66c15680f7063e 0xab607181930496 0x91c02e837d0b91 0xdc27b80e302be) (w 0x4243fa831f01c6 0xe0c0b8403783ea 0x136a0b8c4650cf6 0x5c21c1c14f100a))) (q (q (w 0x179a0b8c5dd0f52 0xdc07d81710a02 0x93c0f381f5063e 0x188407182ad0a22) (w 0x1ac2f740378582 0x104401b406b8056 0xdcc2bb40378582 0x15da0b8c57f095e)) (q (w 0x5c4156c573063a 0xb04206803682e3 0x31403d81dc806f 0x85410b818302ce) (w 0x14403582e486e7 0x18844298001049e 0x15ea172c037020a 0x16142c0857f0e2a)))) (q (q (q (w 0x1062232c4cf0ae6 0x16042bf857b0fa2 0x160a280c5730b0a 0x41417285ef88ca) (w 0x102c01842e5806e 0x6a404786d70176 0x103429d84ab0996 0xb942f78001049e)) (q (w 0x41c082862101c6 0x95c2754031806e 0x14ec2a5854f04af 0xdc07f80310822) (w 0xd6418e83788063 0x14540a7852d101e 0x88c11283f509f6 0x20242774037844e))) (q (q (w 0xb962b985850aee 0x104c416435981c6 0x8d411c831f07ea 0x38c01b835901ee) (w 0x179c263847c806f 0x181c1f388450c2a 0x87401b86150c1a 0xc431082c1081a)) (q (w 0x14b42da880e806f 0x88c112867d029e 0xde62328359843a 0xde61bc88470b05) (w 0x88c112840d01f9 0x3f21bcc3790bde 0x11962988223044a 0xdc08283790822))))) (q (q (q (q (w 0x71a018c6210062 0x175c23e847906ae 0x49c018403788f2 0x71e1c183f48063) (w 0x9440f381ed1006 0xd621bcc193032e 0x65c1bc8359881a 0x79c0f9876286f3)) (q (w 0x1a641298255044a 0xc7430c437986f2 0x103433983f4863b 0x94402881970446) (w 0xb041bc81f504aa 0xc7c315880e86f3 0x53440181930ffe 0x94c19d81e703da))) (q (q (w 0x10441bc822704a2 0xfa21bcc2c10062 0xe0e0c9819703da 0x5c440a80e70971) (w 0x1302073c19b0b06 0x160c18f85dd1036 0x39c12a81f50822 0x53c30c829c81cf)) (q (w 0x94411a880f1002 0x65c073831f0706 0xa720b8c4110326 0xfd4400814f063a) (w 0xcec101876f08b6 0x65c0c9841102e2 0x8e4421417181ce 0x5c434c825304aa)))) (q (q (q (w 0xc4160837901ce 0x1454190862a81cf 0x200c3ff84db101e 0x65c12881e703da) (w 0x214c0cb83590326 0xd4435841718062 0x15342a782790d4e 0x10442a3854b0a92)) (q (w 0xc435081710812 0x87432d417181ce 0x80e01881f504a2 0x87420685b50cf9) (w 0x5ec1118197101e 0x80c0cb8279829e 0x9440bd82230c8e 0x5c6018817103ea))) (q (q (w 0x5c4113800104a1 0x1e820b8c0e70062 0x95411281f306b2 0x5c6018817104a6) (w 0x5c429884110a01 0x15fa101c1710b06 0xc762c285810832 0x2e61c782970171)) (q (w 0x2e418d831d0af5 0x9040e8801b012a 0x9440c9819b032e 0xe2c199401b83ea) (w 0x116c323829d029e 0x65c073801b046a 0x5c429884110326 0x80c0fa8251043a)))))) (q (q (q (q (q (w 0x80c05182090062 0x6e0b880e706ee 0x9540fa81710bdd 0x14c420880310036) (w 0x11943fb401b82e2 0x69a05cc4a5080e 0xc400d80b90c5a 0x108417686f48037)) (q (w 0x6dc37083630002 0x94440f82528063 0x212c41882548173 0xc616080310172) (w 0x2e61a282910db5 0x6dc018845d079e 0x39e20985708063 0x9dc073414f816a))) (q (q (w 0x15ec41380f30612 0x6c01885310ae6 0x414172858282e3 0x6c018817101ee) (w 0xc4298841101c6 0x9ac01942038036 0x1e3421c82f10ed6 0x74c0d881d1035e)) (q (w 0x9540cd819704a2 0x65c0c983e903ea 0x142c0b881f504aa 0x14c420682030822) (w 0x1bd2018c01b0062 0x6dc1e7840707ee 0xc40d384010a16 0x6e01884030036)))) (q (q (q (w 0xe4c02581ab0c3d 0x432018c3bd087e 0x118c0a180390386 0xea41e983d508f2) (w 0xef41f38393087e 0x153c2a2854b0a8e 0xce2a485410a9a 0x178c2f485c30bc1)) (q (w 0x29423040398bca 0x1be167806f08c6 0x11da052c35b0e65 0x45c1cd849306ba) (w 0x4340f48462821b 0x93c10e80a5021b 0x1bc0c6818f0322 0x13ac255805704ea))) (q (q (w 0x150407180ff020e 0x10fc1de85350a0e 0x12ac02b806e822f 0x119427587d701ca) (w 0x954128818d044e 0x15241de82c1022e 0x42a7854b087e 0x153426585450a72)) (q (w 0x45e019840b0582 0x6dc28582d90689 0x5c61ab82c68287 0x2ec275853d0a9e) (w 0x93c36080c3043a 0x1b6c41885f7021e 0x50c31a86cf088a 0x6c08b81b70e76))))) (q (q (q (q (w 0x9641338706822f 0x61403582148287 0xd4c35841a7832e 0x13a431b8499093e) (w 0x84c3e480c30b46 0x1e8c2fb81df0306 0x16cc2ec41af80d6 0x183430385c50986)) (q (w 0x66c1248109035e 0x6be2098051032e 0x128431b87a50991 0x4bc0c5813100b2) (w 0x4c60da806b041e 0x14b426d87a509f5 0xe409881df025e 0xe61138223043a))) (q (q (w 0x183430384c70ce1 0x42401c85e70c2a 0x6bc127821d044e 0x38c08b80510036) (w 0x14412481a68073 0xf9c01b4131822e 0x10fc1de806e806f 0x17e426f85bf097a)) (q (w 0x62c02980370c0a 0x874035820f025e 0x19f42e1833280d7 0x6be0ef81a7825e) (w 0x2940c781910219 0x12f421f83bd04ea 0x17e426f85bf09fa 0x181428f85ab0bda)))) (q (q (q (w 0x69c0c58053006e 0x104c0d7820f00d6 0x2f40244037843a 0x110c070806d00aa) (w 0x12602b82cf00de 0x15c02ac6250bb5 0x78c209808b0b8e 0x1414262852d025e)) (q (w 0x6ac0e04037806e 0xdc407812f03be 0x15c31285d8806f 0x78c209808b0b8a) (w 0x211c2618503025e 0x4c41278223006e 0x38c01c810701fe 0x191a01bc11700a2))) (q (q (w 0x954111819704f2 0x45c028803704a2 0x136c23383f4806f 0x64c3ff8803101e) (w 0xe60f981ed03ce 0x32c0eb87890301 0x42422086a5042a 0x18a2035c15f04a6)) (q (w 0x9a41368289068e 0x1c402d818107f6 0x57c123806b00ba 0x7b40f382530ec6) (w 0x1b6000803903e6 0x79c0368225038d 0x1b600081f303da 0x3ec02e81eb06fd))))))) (q (q (q (q (q (q (w 0x94c0af806b048e 0x1394423880101da 0xe403685e70c2a 0xdc0f681f30002) (w 0x2e201bc1170036 0x142c01b83cf036e 0xca01bc117081a 0xdc0fa880d036e)) (q (w 0x1342f540338036 0x19f4199880f0056 0xcc028812f1002 0x2640f1812d035a) (w 0xdc0fa880d036e 0x185c16040338036 0x78c0a28653004e 0xb02013c1f50132))) (q (q (w 0x10340138255020a 0x6c01b81f50066 0x64c0cb83e8804f 0x15f4018857a8067) (w 0x9c2c285810afe 0x15ea018c0270b06 0x16142c0857f0f2e 0x160c01881e7004e)) (q (w 0x2d42b84031804e 0x15dc07a814e806f 0x38c08f824101fe 0x13641f847c8073) (w 0xe41f4805d8472 0xcc12a824f043a 0x14c42c2857d07ce 0x8d40264039804e)))) (q (q (q (w 0x77c0c3824f043a 0xf9c01880390362 0x9c29885850afa 0x93410e804c8073) (w 0x4dc0978113049e 0x7bc0f181b90066 0x14c401c8099101a 0x16142b7857d07ce)) (q (w 0xc4013801b0af2 0x12ec31185de8073 0x3dc07d80ff09ba 0x9c01c857e809b) (w 0x9c01985308073 0xc4a019c03903da 0x15d419c82e90e72 0x18ac18d8463087a))) (q (q (w 0x3fc27783bd03ce 0x1ae0fa81e70f3e 0x1ac129821d00b9 0xcc018850b0036) (w 0x7cc0f683e907ce 0x9c2be80270072 0x9c2bd80270b0a 0x9c2c180270afe)) (q (w 0xce170838e8063 0x9c01cc40d0a61 0x4843ad40278062 0x8e40c9824e8063) (w 0xd74110821e80bb 0xbc358847906b6 0x93a017c43f07ce 0x504017818d0d96))))) (q (q (q (q (w 0xba035c43f07ce 0x93c0c6806f077e 0x12ac02b806b08ca 0x1b84083843f0996) (w 0x150428385350a72 0x151c16084eb0a96 0x9c204840f01c6 0x4160402f8a9e)) (q (w 0x10442a4802f0003 0x1ee2017c531004e 0x1044017406b83e6 0x1d0408d402f804e) (w 0x27404d834502ca 0x20a41fb82d905da 0x1b620481b70822 0x15f4257884d0ae1))) (q (q (w 0x1b6036853080df 0x104400d8027005e 0x1a7c019402f804e 0x17f41dc827f061e) (w 0xfac091813502a2 0x68c128825502f6 0x95412882c108ca 0x9c2048399081e)) (q (w 0x4298802f0036 0x9c00d806d0a62 0xb0200dc0270822 0x4128402f81fe) (w 0x600d8227005e 0x14c200dc6ad04e1 0x153401384110002 0x609380270822)))) (q (q (q (w 0x132a013c1f30061 0x1c9c0f381f50d02 0x8a416c84e70b9e 0xbe2a68549077a) (w 0xc629d86610d99 0x12ac0d481410091 0x41408384eb0996 0x201c045803101fe)) (q (w 0x1504071840b0a72 0xef42a585350a0e 0x93c0c6854d0a92 0x14ec017841f0f42) (w 0xbe2a280010452 0x106c0eb827b0911 0x47c39383f90d22 0x5e427384e30b9e))) (q (q (w 0xc6114864905b2 0x42436a84250b49 0x12ac1de80488067 0x152c265853909d6) (w 0x150428385350a8a 0x3fc0a085490a9a 0x26c39080330352 0x201c0458099013a)) (q (w 0x8a4324818d0496 0xc4205841f01c6 0x208a019c001005e 0xcc216851103e6) (w 0x8a40178031083e 0x7cc270402f8002 0xbc12987b104a2 0x105a017c0010452)))))) (q (q (q (w 0x5b4357803384ba 0x85c021840b0a16 0xbc0db839d066e 0x123a017c0010452) (w 0xb640f683ed019e 0x208c01587250caa 0x8a433c8649038a 0x10c019816c8093)) (q (w 0xe7428582170876 0xbc0248401036e 0x1972017c0010452 0xce11485cf030a) (w 0x17342e0851d0ba9 0x17641eb85c48093 0x182a036c6190c0e 0x17ea024c06d0092))) (w 0x104c02485ff009a 0x424067848707ca 0x1d3c21e819b063e 0x498452))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138555109679287),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,10470252679),(13,571997214891525551191091675330),(15,101167351849095),(16,8929192488068478787719),(19,8929093428670369226921),(20,5050852365374812762992500056113287),(21,8412557571359201657000),(22,8412526040113757872262),(23,9150620994589655752878),(24,42041866003515193292193574532721074350),(25,42041866003515193292094492042115555503),(27,7600896290027943428128),(28,1925306),(31,783720353071489158),(35,61057616845031901366419595),(36,12706374329107004833659573222080637198540611196956413399334954),(37,522480785875066930),(40,869297544769167533),(42,9297717477097540337678),(46,869295894897729693),(51,113261375783055),(52,1026919683100868776),(53,8929264569304701395113),(55,1053955574985785457),(59,73450729886136926427553966),(60,601704149019882718219608490137),(66,9335174031210683580598),(68,4169446095851568111630),(70,1135041812513841332),(73,7932973744041330139274),(87,5111783787408652626005325860470984),(88,1139547611231649980),(89,75264044999732556069077149),(90,508960090113040416),(91,563003285104230429),(99,95667310641286),(100,1572942),(102,133605763907758),(110,1139540462862344379),(115,12483682382),(119,83572548182049),(120,702645114417979425),(121,117660227665943),(126,98967724851368),(129,1121530462130938039),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(140,873791246241448070),(142,873797843311214726),(147,1974465),(149,76171513983568989845381297),(153,68915671629080378624761991),(158,574474002033400409435051335854),(159,134705611301043),(161,74961665925841412739850423),(164,599232499111769452597506064552),(170,136905573990569),(171,128103306305670),(172,2064566),(174,76171514204247570341306537),(178,124806650757288),(182,1053937981860438154),(183,1053944578930204810),(184,73448811145478948190920730),(185,12215246926),(188,5132063721132004198084110382956698),(208,139104932995265),(210,626471110755889531862092464284),(222,1089974476131958952),(223,1089971177462849682),(254,1515673),(255,105560297562187),(289,76169411027718040785748122),(290,6936818046562217574567),(291,465521978879489530049099808910),(299,783712105458982999),(301,1026940026280878283),(304,7121289990348647784615),(317,76473708765672976156090523),(318,1121529362552316105),(321,1040450275608510671),(323,977398780709625990),(325,118211527385238),(326,74961665925842512922214550),(327,1121514518809747640),(328,7121285486199667286183),(329,136903225057464),(336,1925302),(338,1121502422705234089),(339,113263389532298),(340,128657693171867),(341,914334090999971996),(342,1008923976758403161),(345,41875732793879927379801613684080050376),(351,4169428079254035374094),(352,1135039062526664878),(356,968389380350853254),(358,1080977169931051089),(360,4612194984015260254237),(361,481935193411280922),(362,8412728724089973891266),(363,562999986703540250),(364,8633945524040772264110),(365,4624946526731039330177480918401192),(366,8892357587952331268290),(369,1080987069898670224),(376,117661972979858),(377,133055135768722),(386,133605831188693),(387,544998782938046489),(390,4612194978516896579613),(399,1117015867252736089),(401,241),(403,68915671624569631903293594),(405,9187505488733838868674),(406,8412683683694915035271),(410,74960522101592658407694488),(412,68725584314397),(414,9187505488733100589209),(415,6899906541816393212043),(416,1121530462734844057),(417,41875732786451682312077987517155360936),(418,9298276039463032750258),(421,623997044361407791257462669479),(422,1090000867967975594),(423,828762948696940713),(426,481938492550144029),(431,116009685147786),(440,138553499295900),(441,465521978842596043001326592156),(442,138553297805468),(445,1139547611231748280),(447,74962256181087482048905248),(454,623997044361407791257462661287),(456,68915893003520062491336849),(458,9150688575523980214422),(459,9298262511619103187123),(460,16242262243),(462,1094478076094898346),(464,16711983320),(467,109408990912529),(469,544997684231585830),(470,76473561164708137047490754),(472,563013181447528477),(477,6936818042713054355603),(480,1121528813870317752),(486,1080992019110232232),(487,76171477315281164759933111),(492,481939042305957930),(493,846779546028163211),(500,102266662387880),(503,869295345343209638),(510,1135039063399415980),(511,9335151511563211866284),(514,117659959230487),(525,1139516821147631786),(526,1139544861982597307),(531,9335174031210079281335),(534,1139516821147680944),(536,68917073748281861346967709),(546,1094477526137757831),(550,1139544311555875029),(555,579413066993516285054074077322),(556,1139540461050355805),(558,1859759),(564,75264598406563314047271062),(569,1121520015226888345),(576,8412584591307564245127),(581,1035945574924935239),(582,842273746773524627),(584,9335079445721964413122),(586,136355885326525),(587,69518621698681124309262435),(588,1089951383434608754),(589,7121285487298574753916),(590,1008927826257715356),(591,1080944184179867760),(592,702641815480746012),(593,1116972981198831736),(596,125903880405126),(601,15503573070),(602,9187568541327712297144),(607,1026919682631098536),(612,684627416971264024),(614,123154966257689),(617,972895731106586831),(619,1103483076057931942),(621,810742502202212376),(625,9335169527061367193780),(627,626472622208523650349258932396),(628,1053922586415644778),(630,7932888166852115718278),(633,563008783400951837),(635,138553498763357),(636,869297544030847121),(639,1080949679992873053),(644,5132063722038993922395282962063532),(645,15705358563),(646,1139516820879220912),(647,105562915291270),(648,869298094457921712),(649,927821796849270862),(651,80273610948698),(652,67706967152371988312326240),(653,481935743771099215),(656,564559297937638673671957897362),(657,1094492920239800467),(658,9335151511560124752044),(659,94018714427538),(660,8633918497494601515146),(661,9187491977930661314694),(662,1135006073687965820),(667,563003285641076761),(682,100065357152390),(693,4464621025927757037585),(719,103366643605651),(720,963850593868234838),(722,1008886590141939808),(723,355801964493324305),(724,9335079443521531822237),(726,14564352151),(728,842270998262898835),(729,508965587872505873),(731,6936818046012461760659),(737,4612231017211802509372),(740,73148498597882949563842648),(741,6752183951195412414550),(743,626472622208523650349258932401),(762,1925312),(763,968375087236792467),(766,69823878640316744065187990),(768,7121285486749288890539),(776,9187568552321285021865),(777,9298280542513306992820),(780,544999334170386520),(781,8855473062466563088465),(782,69519986937908557633470598),(786,409845160223096846),(787,8965991420966902775942),(791,9335151508261589835914),(792,12684861564),(793,105565197271208),(795,1134987379708313724),(796,76169447916704787734986908),(797,1139516820342284448),(798,1117015867252981849),(799,1121521114201645228),(800,12550848672),(801,1139544311555596466),(802,16309330130),(804,16980418748),(805,1139547611231617208),(806,869297544769192109),(807,133606032556210),(808,8264983612170240573536),(810,1139513522210095258),(811,599232500218713724553526886600),(812,1139547611231699122),(814,869297544702107818),(815,16711983288),(816,1117015867252916313),(817,1121502421899878560),(818,1116994424628682904),(819,8966135536155247419546),(820,563013732679901276),(821,102816753819802),(822,616567892451844588970341572791),(823,76473745663680668939780273),(826,1139544311555612853),(827,116006195052594),(830,1053941280395296874),(831,1139544860908855483),(833,544999334170386488),(834,846779546028318867),(835,972895728220422279),(836,8855364976075170578464),(837,626472924476817976968210743453),(839,1116998273120706712),(840,1067478468093370536),(841,7084382990303103352984),(842,75264635363109006095352008),(843,1121515066820534441),(845,8855306449626147848336),(846,1094477526070509718),(849,1094477526070542490),(850,869297544030929050),(852,1094498966614499475),(853,1121530462063894697),(855,1094498968359362743),(857,616563661100750440629039333570),(858,1139516821147566234),(859,623996742240588306150480822446),(860,1026919682966642856),(861,134702725243050),(862,1099011914909311159),(863,53331616153617),(864,8966176068551893532811),(865,1053939631262097546),(866,68915671624574580175495336),(867,436897547668422673),(868,1035925232752582790),(870,463919145969901590),(872,1121529913046130869),(873,846779546028187787),(874,1058449279075721355),(876,123706736386193),(877,1094477526137757862),(878,118761685926023),(879,43985767284753),(881,1121520015226929305),(882,1035926881885814886),(883,69521204589670402503540930),(884,508960090381475872),(885,972895730502123655),(886,616567892894588977933727752392),(887,1121520017039089872),(888,16308920494),(889,1121502422705299632),(890,8486331036855090659496),(891,508960090381549647),(892,8929061901822569136274),(893,626472924366146514227314466984),(894,85218325913682),(895,626472924476854022259514900667),(896,8929070911221921120426),(897,1080992019110232231),(898,869297544769151130),(900,783705507583762513),(901,436899197002973213),(902,927840490828922958),(903,9298276039463033012434),(904,4612194978517701885969),(905,1121523865061089449),(907,1121523315305275561),(908,15101239470),(909,121506437488722),(910,873796744135131270),(911,6899906540717149864070),(913,1094478076094898330),(914,1139516820879220896),(915,869297544769175725),(916,134156727894211),(917,103916131229862),(918,1139544311555645621),(919,1139544861915488429),(920,1121523315305357481),(922,1121502422705299616),(923,1094493471136735379),(925,138555110088899),(926,69521167673662056447795350),(927,133055471313042),(929,1058448728716075162),(930,73449401725068866288173190),(931,1099011913835569335),(932,76473745596118426715701408),(933,1139544311153000629),(934,972895731106341011),(935,9335151511563211866289),(936,873792346357121158),(937,124806113878154),(938,7084391996402578055336),(939,105563317608481),(940,1121529912375124149),(942,1135041812513890484),(943,68915671624569631903293579),(944,436896997979717657),(946,8412728729037172129949),(947,100067639132328),(948,133605831155925),(950,1094478076094881962),(952,1121529913046163637),(953,103366643761299),(954,12886335590),(955,8486470663288824971407),(956,8486470663288824971398),(957,1040432681274695830),(958,9335151502765642449052),(959,15369437304),(960,1085473625619234989),(961,8855364976075170611232),(962,128107534688406),(963,7158165463545855164550),(965,8412544060560386654376),(967,1892544),(968,12886335594),(969,102816753819818),(970,76473487157030168680571050),(972,833262149740863630),(974,1099011912761753775),(977,968374537145409671),(979,1974499),(981,9298172441827256565916),(982,1121502421430018193),(983,1035927977571737699),(984,869297544702107808),(985,7969961829223346929810),(986,626471413208682846405227020459),(987,7195099482442733838508),(989,7121262966551994556588),(990,616566985831122729758635704488),(991,9187577558973266985127),(992,626466575550026989830371754123),(993,9335174003719671251113),(994,9335147005211651268781),(995,75264229494205887253414082),(997,9187347846252058771629),(998,1121502422369714342),(999,128106997809320),(1001,1116992773347287127),(1002,1121523865061171383),(1004,869295345141883040),(1005,1049465171041706152),(1006,1080981022584717456),(1008,1139516820946280621),(1009,8929061902373466046630),(1010,1121502422637977753),(1011,69521204589668203077222534),(1012,623997043402050974995499638963),(1013,75264635363083714307678375),(1014,1094498966211616915),(1015,626472924070831977511016300697),(1016,75264635363083714307678358),(1017,963853893275631759),(1020,1099011915244781735),(1021,1121530463808970936),(1022,76472970675220451356410024),(1024,1116991675178483832),(1026,544999333096259609),(1027,76471679376112044857458838),(1029,9187564022332975931565),(1030,968375087236792473),(1031,1080962878159519856),(1032,9334917296341887910056),(1033,1121529913448792245),(1035,9335151511563211907253),(1036,138553499066542),(1038,70126220951343373172916375),(1040,8634085101539662078048),(1041,626455997486016870419141066920),(1045,1022435325195247754),(1049,9335174031210079256727),(1050,69520355917831526730317998),(1051,8855504605810728960144),(1052,5111783784686835339746356487331996),(1053,5111783787408652625982233968566452),(1054,1035937327380496551),(1056,480379072850341992482815058054),(1059,9150454359204419666040),(1060,8929093430319905046642),(1063,76473524077542662844252320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c251856b0029 0x12404a85a10ca2 0x59c0ad819b01c6 0xa440ee807b0cba) (w 0xac2e786550496 0x192401781970326 0xdca00ac0010452 0x65c015801501fe)) (q (w 0x8a4324824b0326 0x144a00ac001005e 0x12624f85a5016a 0x12402d86890b91) (w 0xf434280e3063e 0x12407f80c48093 0x1a14123803d0826 0x138c41181790d22))) (q (q (w 0x10b428881f503e6 0x41148649002a 0x9ec3bb4015805e 0x1a4420d824703ae) (w 0x14440f984e302f2 0x19242098033085a 0x173a019c40d0452 0xcc00a82530f62)) (q (w 0x4017840d0452 0x57c1f78822802b 0xe7428586430312 0x101c00a840d036e) (w 0x560008229005e 0x10d2017c34f0de9 0x120c0b283a300d2 0x5429840338e5e)))) (q (q (q (w 0x40436384ae8093 0x15dc2b886cd01e6 0x13607185730af6 0x13602682ad0b05) (w 0x12bc13b82cf0dbd 0x15fc2b9857b0ae2 0x124209804d020e 0x541f4404d802a)) (q (w 0x1c94024863b0fb2 0x15da026c001009a 0x1240718413006e 0x3ec27f4037802a) (w 0x178c1be8381059a 0x1240718413006e 0x18ec3ec83e8806f 0x5401b805b8e4a))) (q (q (w 0x19da01bc0010092 0x7d440683130356 0x15f426783930132 0xeaa036c5810af6) (w 0xc5c0f18273025a 0x1b2038c09903ea 0x103401b831b064a 0x15dc00a8049009a)) (q (w 0x1b600a8583002a 0x3dc03c87e107d1 0xc6c19284cf03ea 0x130a03cc5770002) (w 0x140c15e80fb00ae 0x176416582a30e16 0x1e430385e70b8a 0x19d4206841301c6))))) (q (q (q (q (w 0x1034285801500da 0xdc0008049009a 0xc9403884da80db 0x1f6428c86e51002) (w 0x15fc03687250c76 0x5423a80370636 0xde0008049009a 0x103400a841300dd)) (q (w 0x16c01b81070092 0x15fc0008049002a 0x101c0244015802a 0x2d429c4015802a) (w 0xc42a486610a7e 0x54000840f0812 0x14fc40284ca806f 0x10f40f381f50a9a))) (q (q (w 0x10c0b6862f0c9a 0xdc0db839d042e 0x400a84090452 0x213a01bc53101c6) (w 0x94c12885cf03e6 0x12629887250452 0x400a8409006e 0x132c183853c806f)) (q (w 0xc429d854d0a96 0x400a8409034a 0x14c401b810501fe 0x400a84090092) (w 0x5420180150822 0xde0da85f68063 0x50a024c15f097d 0xa32026c26304ba)))) (q (q (q (w 0x6e404d843705fa 0x84a02dc2ef0e6e 0x62435d406d845e 0x1e741e783450db6) (w 0x1be39d81b708ba 0x1b0428586670689 0x187434e4071836e 0x2642e54079836e)) (q (w 0x4541e78786814b 0x8c43e040b58e76 0x19543aa40b98432 0x1b3406440bd8436) (w 0x2e40b187c08197 0x85c0da81108173 0x26c24640e18432 0x29605284c88137))) (q (q (w 0x3ce0b481b50435 0x46408e80a30419 0xc0c02680a50f0e 0x16341698588809b) (w 0x103428540a38b2a 0x9ac17a87e6814b 0x38207ac77905e6 0x1c405a40e187b6)) (q (w 0x13602685a080e3 0x1112040c0810fd9 0x1401040b5879e 0x9a41f883ac8043) (w 0x45e1e58712821b 0x10ea08cc4490dd9 0x148a08dc1b905de 0x4761cc81151056)))))) (q (q (q (q (q (w 0xdd2091c2b30d29 0x3e607c80a90c96 0x11bc0aa86930869 0x4c60b58110825b) (w 0x13620a0c5b30989 0x1342077c0ef099a 0xdb2072c4f101ca 0x6a0a1c26904d6)) (q (w 0xb7c1c7401b8c8a 0x4a41cf8344829f 0x1354076837e8253 0x1f1c23540ed8b76) (w 0x58e1b083650742 0x4f623884110279 0x10ca0bcc3a10d29 0x2ca0c0c46b075e))) (q (q (w 0x11ac1ba829501fe 0x198a0c6c3a10dda 0xc420c7c2050d2e 0x64617b83010302) (w 0xcb20d1c8210bc5 0x9a424e41a58502 0x6a604e86ea834f 0x3e421a81d70259)) (q (w 0xa543c2850b0e92 0xe8432584910786 0xc5207cc44708d6 0x41c0a741818302) (w 0x6be1978490829f 0x6e635e81b70d6d 0xdc41ba84070199 0x70e20880cc8383)))) (q (q (q (w 0x6e20e2c37106ea 0x714285855300de 0xed4373406f8ada 0xbdc18283290622) (w 0x1be1b8837500de 0x71e34e868700f1 0x1bc066c40d0199 0x562037c37506e2)) (q (w 0x90a037c06f0002 0xce427a41d18dfa 0xa8c19c84fc83bb 0x15b20eec34903ba) (w 0x112c35982e903a2 0x1acc1988179085e 0xdd41a881c50b1a 0x7160e0837100de))) (q (q (w 0xcc41d081910231 0x18240a0860e8233 0x17520a0c1dd0b8e 0x5042ed85d30cd2) (w 0x5e4359843d05d2 0x1eac0e281070386 0xdd41a881c10232 0x3341b8806f0662)) (q (w 0x1a2037c37506e2 0x1eca066c1b302be 0x1b4c3a241198e9a 0x86406682168283) (w 0x4ec04e869c819b 0x10c06081108277 0x11a20c8c39d0e46 0xb741c741c18b5a))))) (q (q (q (q (w 0x4520e1c33101fe 0x9fc09e41c58182 0xe8421587650786 0xd9419881630036) (w 0x44410a401b86c2 0x1b4c0a086270182 0x4f606181c48183 0x77a0a0c00b0a51)) (q (w 0x58e0db863f026a 0x7060db81c10d5d 0xc420886410a61 0x64429741c581fe) (w 0x1e3c2088531044e 0x25c1a341d180de 0x25e36e831905f6 0xa1404b82e90e35))) (q (q (w 0x3dc10540978286 0x47c0ba82530e0a 0x86410b816d0366 0x4ec0018227012e) (w 0x1bc0e284110a62 0x14f204bc1d10f1e 0xb0204bc0970822 0x1e3c04b801b0822)) (q (w 0x15f204bc32300de 0x6ce1a885710a36 0x6cc06080b50aa5 0x142c182870f05d2) (w 0x19020e2c06f012e 0x142c06a84950d7a 0x7440e2853283a3 0xc1438782e90366)))) (q (q (q (w 0x71603780970a16 0x142c06080b502b1 0x6e40ac40b5844e 0x1bc0d981c5016a) (w 0x142c182870f05d2 0x1af42ad40b5812e 0x17541f38477087a 0x2d42ed85750ba6)) (q (w 0x25c285832306a2 0xa9406a87d8816b 0x1b44298805d07d2 0x142c2b6855103ee) (w 0x7160b381108367 0x64420a80d10d46 0x154c28581a90236 0x6cc19883a10eca))) (q (q (w 0x1bc1918097016a 0x105424080c083a3 0x74411380ff04a6 0x6cc3b883310742) (w 0x142c05a806f0646 0x71410d41d1812e 0x6dc3d1819101a2 0x154c285811b082a)) (q (w 0x1bc19180b50366 0x33c12941c5812e 0xa9424080cd03bb 0x71416082270182) (w 0x1dc40e8836d04de 0xc14191806f0366 0x25e05a80970a16 0x30629880b5881a))))))) (q (q (q (q (q (q (w 0x2102066c401012d 0xa2c16d81a50126 0xe3c34d814d0416 0x53c12986d504a2) (w 0x1d942a9822701fe 0x2d406080970862 0x334037836506c2 0x4f403840938abe)) (q (w 0x10c43b287370352 0x6dc20481290372 0x25c03783610126 0x1b9a038c0b50182) (w 0xd12049c2f705f6 0x85c10d822b07c2 0x4a605a852e819b 0x3341f080d10739))) (q (q (w 0x50c03780930372 0x3360db80970812 0x4f617b83010e8d 0x2d403880cd0251) (w 0x4fc10a40718182 0xa9c0be817507c6 0x94c059818d05b6 0x3fc0e1818f0daa)) (q (w 0x154405a8553044e 0x6c1b28361012e 0x1c419883a100de 0x1a8c36081108037) (w 0x6a4060819101a2 0xe843b2801b0e6e 0x1c404b806f0662 0x1b9c21581788037)))) (q (q (q (w 0x27409883e28167 0x2ce0e380b30e6e 0xf841ce80d10d45 0x50c03780b30382) (w 0x100420682af056a 0x1024094813d06da 0xe404b80710036 0xd542b8401b812e)) (q (w 0x1c608c843a80df 0x85c0b380170221 0x8a4177842f0836 0xffc3a78334812f) (w 0x25c03840b38452 0x65c03440718166 0x19240d78070812f 0x2ce22e84070452))) (q (q (w 0x2cc0d3834700e1 0x1544203845d089a 0x1c6297801b0aa6 0x10b43f0872d0f75) (w 0x2ce29781fd08ba 0x154c05982a100e1 0x1afa038c5510036 0x158c25680b38546)) (q (w 0x155c2ae86b502d2 0x33c07d855b0a5e 0x154c320807106ce 0x3e2038c5510036) (w 0x53433740b58662 0x178c2d984b88183 0x1e0a066c5d10bc2 0x1d603a80cd01e2))))) (q (q (q (q (w 0x124400b809f0f09 0x60400b809e819b 0x69c3be817905ee 0x1a4435a8773019a) (w 0x11ac0aa8201040e 0x192415a832b0c96 0x154c0d08229083a 0x6c03884470aa2)) (q (w 0x44c06180d6813f 0x1e140d280a70152 0x5fc32c812d0376 0xf1c34583ff0a16) (w 0x1924195846b0786 0x592053c4470466 0x2141f983df0f26 0xdac34586ab014e))) (q (q (w 0x8cc32485a9088e 0x1d3c0ee86b4810b 0x21410080330d22 0x1a2c355846b078e) (w 0x1bfc32485a90656 0xdac1b483670466 0x15440388447013e 0x6a43a840338036)) (q (w 0x12440d78723073a 0x46c35e83a5092a 0x1c422e853280e3 0x1c62b680330036) (w 0x125439185270739 0x2163d3811b0d7a 0x27e39180430739 0x7e4085807501d9)))) (q (q (q (w 0x3436d814d02a6 0x11fc11682310ff2 0xc0c09d804d013e 0x9bc0db801b06a2) (w 0x4f41b782b70562 0xcc2b68071010a 0x125404f804c801b 0x142c20a86bd0f46)) (q (w 0x2140db8303001a 0x36019856d00e2 0x46c08e83b50ef1 0x2c02d82ef0122) (w 0xcc038800d000a 0x5b40d2868e801b 0x27c3d1844504e2 0x8cc0c8839d0c92))) (q (q (w 0x6dc09e800d06d6 0x17d4019801b0ada 0x15d2006c0330062 0x15f42bb84ef00de) (w 0x13600d800d016a 0x1e1428581d70cb1 0xcac325846b0786 0xcc026836b0b52)) (q (w 0x15e400d800d088e 0x58c0b240398072 0x45404f822d0462 0x1d1c17784270276) (w 0x16b40f0404d888e 0x142c3e2863f0c96 0x109c0db8747009a 0x294419404d888e)))))) (q (q (q (q (q (w 0x68429887f10822 0x111c026803903ee 0x3600d8033001a 0x3c00986af0aa9) (w 0x15bc12f825d0012 0x24c32b400d801a 0x1ca2009c00d0dce 0x11240aa401b84be)) (q (w 0xe625a83888067 0x28400882230b3d 0xac0f087cd0266 0x7dc40586110cbe) (w 0x8a410087008023 0x1924024404d885a 0x8a43e1804d0402 0x135c2374049885a))) (q (q (w 0x8a4095404d83e2 0x1be17c82f280b7 0xf1438b82870771 0x62c0fd86c480e3) (w 0x4dc3d181e30df2 0xeea03ac005013a 0x2c0504085836a 0x1f5401840918006)) (q (w 0x72405680868127 0xec06d80d905fe 0x30c0058219042e 0xd614d80348077) (w 0xd32000c4730001 0x37c05140878556 0xf44051c30b0576 0x32c2c940a584ee)))) (q (q (q (w 0x29e0fe84d1011e 0x12c405d80eb0b4d 0x62c0bd81950432 0x7ec31987550192) (w 0x29c190859b03e2 0x154c299856d011e 0x86a047c1fd09a2 0x1d540da83130106)) (q (w 0x4dc087803703e2 0x14cc097856d0b0e 0x62410940a78aa6 0x8340e683130106) (w 0x6d4097831b014e 0x4dc087803703fa 0x15b42a985870a66 0x29c335820c8153))) (q (q (w 0x4dc087803703fa 0x154c097856d0b0e 0x19ac2b640a78a66 0x8bc29b84f0815b) (w 0x1d5419882130b1e 0x29c0568633041a 0x6d409780bd0b3a 0x43c01b81fd09a2)) (q (w 0x154c2c38533026e 0x43c27680a90ada 0x154c2c38533026e 0x2a60da85b0814f) (w 0x28a056c4110915 0x162c17580ad081a 0x14cc09786db0b32 0x1634064856d0aa6))))) (q (q (q (q (w 0xb3c0ff82bc8147 0x2b205ac4b1015b 0x16240cc84b100ae 0x14cc20385970826) (w 0x14c02c80b4815b 0x17d42ca80ad0316 0x104c20385890b2e 0x78c04e850f02ce)) (q (w 0x15b409780a3006e 0x165a051c5530a66 0x13c410e840705a2 0x2e419380e10b3a) (w 0xc2a985870b22 0x2b6299856d02ce 0x167405ac22d1021 0x189205ec56d09e6))) (q (q (w 0x62c0ca84b100ae 0x2f410a81db0056 0xf406184f101ca 0x59c2a98591015a) (w 0x2b604585330ada 0x28c2a980990b1a 0xbac05287748133 0x2642c5858d017b)) (q (w 0x18ca04cc5990a66 0x15b419f80c300da 0x15b405a821480db 0x14cc04c8790816b) (w 0xbac39e858a8133 0x16541c9842905d2 0x164c15d858d081a 0x2640f081ab0ef6)))) (q (q (q (w 0x2662a985330b32 0x13c42ce81710b19 0x87403680b50176 0x26404f81b70436) (w 0x154c299856d02ce 0x3cc285406d8146 0x4e41af807b0d5e 0x26622286db0a1e)) (q (w 0x165404fc2eb0149 0x164c01b840d0b16 0x15b409b81390a1e 0x166403685530a66) (w 0xdc04e850e8147 0x2f42ca40378ada 0x162c2cc8533081a 0x14cc2b68099006e))) (q (q (w 0x154a01bc06d0aa6 0x162a036c03703c2 0x28c0f14099813e 0x15b401b806d036e) (w 0xde064858d0aa6 0x832036c1890a65 0x7f42b6845f0f26 0x8bc042409f806e)) (q (w 0x166422e843a810b 0x20c2c6833905d6 0x18cc04284f10436 0x167404f859b03e2) (w 0x43c2c5806d016a 0x79409b812f014e 0x154c299856d0b0e 0xec42cc406d806e)))))))) (q (q (q (q (q (q (q (w 0x13c42b68553036e 0xbac0528790810b 0x18404fc58d0b12 0x7542998593011e) (w 0x6d42c38113006e 0x15b42a981b70b32 0x186299806d0822 0x83c317843f0b39)) (q (w 0x8341de879908c6 0x162c0f3859b072a 0x1034203859700c2 0x7f40d684110b26) (w 0x6dc2cc8533006e 0x28e2b6855300da 0x65425883a70051 0x7ec03a8597000e))) (q (q (w 0x44c05184070192 0x6b40ea81b50b0e 0x154c01b806d036e 0x162c2c8856d0a66) (w 0x1842c5802100c2 0x1b40db81b50226 0x1e2a9856d0b0e 0x164c2c680f50131)) (q (w 0x162400580030822 0x1664003853300be 0x59c35185330f22 0x1c01e85530a66) (w 0x2142c540218ada 0x86c19380f50b3a 0xc2c886a30172 0x1e642a984110016)))) (q (q (q (w 0x1c0b380370042 0x163429984130ada 0x3d4047858a8053 0xc01b81b703aa) (w 0x154c01084110016 0x14cc209856d000e 0x167410e82d080bf 0x13c402f80b5042a)) (q (w 0x165c2c680290186 0xdc0108799080e 0x14cc2b6800702ce 0x143a003c5330f22) (w 0x15b4054821b007a 0xdc2a9800703ae 0xc0c3f9808e8043 0x154c00381d903fa))) (q (q (w 0xa62998411006e 0x59c05680210f31 0x8604e850f0b1a 0x1abc03f80290b16) (w 0x154c00381fd0ada 0x1654064845d006e 0x82014c533081a 0x7640fe856d0136)) (q (w 0x32401b8553000e 0x1e299840d0b2a 0x1664003809f0b15 0x104c20885930052) (w 0x4d403840078a66 0xb1420582a88043 0xa9a01bc3870053 0x1e4c380405f855e))))) (q (q (q (q (w 0x1b63ab858e80c3 0x204a038c11704e1 0x1da401940758402 0x20e04182f08067) (w 0x21624d810109f1 0xe24242845105a9 0x1fec3ae83c0811f 0x20e17b80828133)) (q (w 0xe1c2488385053d 0x1bbc19880128137 0xbac16485cc8027 0x180c1c9842905d2) (w 0x6ac305840d0baa 0x4e42fd8215073a 0x1434003409f826e 0x27c0af8183097e))) (q (q (w 0x203a04fc12f0be2 0x4bc04f822d0462 0x203c0e681e0813f 0x28e09785f10056) (w 0x28e05182250b2d 0x28c09b85af01c1 0x29e13085b6814b 0x29c0f68685101d)) (q (w 0xe340f040ad825e 0x10c1ce82450062 0x29400380ad093e 0x4e409b809f0146) (w 0x7dc018404383c6 0x10e0218007013f 0x28e40781f3000d 0x28e05181ed0b2d)))) (q (q (q (w 0x57c10a8225000d 0x28e02181d70146 0x562088015000d 0xf40c585210b2d) (w 0x86410a85f10b5e 0xd7c28586ae814b 0x59c0b486db0272 0x29c0e9880e815b)) (q (w 0x127c0ef812f0fd6 0x14402185af0e3a 0x62a053c0a3002a 0xac29082a5041e) (w 0x8c00e81df035a 0x16bc02880a7000a 0x5405180430be2 0x12c30140a7800e))) (q (q (w 0x6ac30585fb081a 0x28c36d843d03be 0x24437681088097 0x165c11386630156) (w 0xa640a8818b00b2 0x1044025846f08da 0x29c0b380430be2 0x165a021c0a3002a)) (q (w 0x17c4021802b00a2 0x292021c0a303be 0x29c02181670016 0x10e05181df035a) (w 0x1443f586bb101d 0x59c021812f000e 0x560518015014e 0x7dc39a812b04a9)))))) (q (q (q (q (q (w 0x12e14c83cc8087 0x1b0c0b687cb037d 0x82051c219042e 0x1cc40a88135103a) (w 0x5d435c80030bfa 0x902010c1f70d86 0x1f6409780f70db6 0x1ca052c1f50a5a)) (q (w 0x1c2053c1570fb6 0x28402082b90656 0x1941fe803305c6 0x103422e8413003a) (w 0x34c07f80d50316 0x1eb43ec8521014a 0x101c120823f0fc6 0x1a409781e300fa))) (q (q (w 0x152019c5b90cbe 0x18c43ec850501c6 0x62c04580530b3a 0xcc0db861302a2) (w 0x197c034812f03c6 0xcc41a080a08067 0x144c37b85a48083 0x104084805909ee)) (q (w 0x1c3ec82270156 0xf2400a831b0eba 0x184c0a581e3003a 0xe2427b847a80a7) (w 0x87402c84130fba 0xb0c3774055844e 0x41408380a100ce 0xca038c2c1003a)))) (q (q (q (w 0x99c38e807100aa 0x93c09180af041e 0x63c0a883cb085a 0x6dc08f86110e2e) (w 0x197c00e81ad036a 0x40c21e87d503ae 0x28437182c08067 0x1ad404683430506)) (q (w 0xe440318067007a 0x144112878102ea 0x40c01980690e4e 0x740d681b5036e) (w 0x1a92019c1d70cbe 0x5d41c88063007a 0x6b4034872700a2 0x1560eb865f003a))) (q (q (w 0xfc031803d0d69 0xb0201ec7c30722 0x6b401e875d0082 0x15430881d70cbe) (w 0x6dc0da801d0066 0x10b42098052803b 0x15400e8197054a 0x6b40da81b70066)) (q (w 0xce003801d83ae 0xf3413582990fd1 0xf60d681b70c26 0x1034208849709d1) (w 0x56c1ec8516807f 0x143c028809680a7 0x144c01f80530316 0x1c7c206841309d2))))) (q (q (q (q (w 0x12640ed81d7035a 0xcc0da84a9036e 0x14e30887bc807f 0x3bc036839104a9) (w 0x54441b405581c6 0xe44384876080c7 0x19e160842d0a92 0x1b629086010315)) (q (w 0x14fc26580670a75 0x4432f805500da 0x6b40da81b7000e 0x75c00f800903b6) (w 0x4601f809d012a 0x1ae424381510135 0x15635a80a307ba 0x2fc02a82d70a9d))) (q (q (w 0x6429e80c505d6 0x14ec0db854b004a 0x1cd407f84eb013a 0x4432f806d00b6) (w 0x76c01f8009003e 0x460da81ad03ae 0x93c2a7822704ad 0x152c29d8011085a)) (q (w 0x197c036809d036e 0x76c01f8009003e 0x1c0da81ad03ae 0x460d080068013) (w 0x66195833d0141 0x101c04c8053000d 0x6b40eb81b70022 0x6d403680068023)))) (q (q (q (w 0x197c00781db035a 0x96019800903ae 0xce1cb87190581 0x30c02b862509d5) (w 0xe4407186b50956 0x8a421687350042 0x197c004808b035a 0xe64299853903ae)) (q (w 0xcc42374021836e 0x440eb82c10066 0x8429e40338a66 0x2400180a10066) (w 0x862048025036a 0xcc41a6806308e1 0x1b5435a8109008a 0x1054216822902d6))) (q (q (w 0x10b439a83910042 0x9429980330452 0xc0da81b70142 0x75c32f80110012) (w 0x1ba441b84588043 0xe44055847102a2 0x8a421680e90e6a 0xb0427585490a72)) (q (w 0x11cc3f2806d0a7e 0x76c0d681b5003a 0x197c0088009001e 0x86003802103ae) (w 0x21a012c36b0075 0x1bc237403382d6 0x104237403b8e7e 0x23426980a0807f))))))) (q (q (q (q (q (q (w 0xfc29584730072 0x8400880030582 0x3c32f801d00da 0x6dc0da81db0012) (w 0xf201cc1ad03ae 0xe41278151081e 0x8400881b70c26 0x11c201cc1ad03ae)) (q (w 0x121c05581a70f9e 0x1ae43af88370212 0x8a4128842d0cbe 0x6401281088083) (w 0x47c0a887d50fde 0x197c00780030082 0x661148251085a 0x23c050827d0921))) (q (q (w 0xe4400c852b08e6 0x1b401c8229085a 0x6b40da81b7003a 0x24007800303b6) (w 0x75c32f80210022 0xf243094009800e 0x17f41c6401183f6 0x1a40fd801103c6)) (q (w 0x4600481ad036e 0x117c0fb877f0f15 0x51406087e28033 0x51c33584be803b) (w 0x1cd411480428043 0x144148870c804b 0xe60038539025e 0x24a020c65d000d)))) (q (q (q (w 0x2440a580310662 0xb0406380fd0002 0x60118007024e 0x10410a82250826) (w 0xe4003841b00f6 0x76c10d81db03b2 0x420581408073 0x84411481db0a72)) (q (w 0x1c1118039044a 0x19f42e188468003 0x2b41a5852d1092 0x5409c812f0e86) (w 0x84411282230002 0x1c093821d0452 0x601c81d903b6 0x93c0c184b30d91))) (q (q (w 0x8c0ec80390002 0x1f340184001800e 0x240184023800e 0x40114039800e) (w 0x39c29840018072 0x14ba000c0010047 0x6000803982e6 0x784028812f0055)) (q (w 0x16f404f802b83c6 0x1c01c80010826 0x1c01880388083 0xac414982e68087) (w 0x20f406e801f0052 0x5141c8817d0d92 0x10b4403840f0e0a 0x7840f185431032))))) (q (q (q (q (w 0x7c01b402983ee 0xd0c364883d01ba 0x47c012840f0d4a 0x20dc35c81f70e4e) (w 0xde0fb811f0e4e 0x1b6401b88070021 0x78437881ad0052 0x10c0fb802503c6)) (q (w 0x49c02085390a86 0x8c00380390002 0x3fc11e87348003 0x8ec0cf86f28047) (w 0xde22988168053 0x1d43e682990e05 0x94201cc1b10eb2 0xba020c1ed0e56))) (q (q (w 0x6b40f682d90812 0x57401e402f8a1a 0x7dc379883500ee 0x28414780ae807b) (w 0x60c2db852b0076 0x144401c845308aa 0x4dc09c802d0446 0x240ef812f0fd6)) (q (w 0x197c23980510056 0x240f1402b83ee 0xb60fb87cd0013 0xee05481770b3d) (w 0x5dc01081650c9d 0x7340a381b70d46 0xec3a986ae8043 0xee00580a900fe)))) (q (q (q (w 0x7840f280210e45 0xedc03c4021836e 0x794010808108ba 0x160db80050076) (w 0x77a010c1250f29 0xc8c2b240098012 0x10e22384328077 0x2022c26f0219)) (q (w 0x1b3400040538112 0x16e1d080ae80ab 0x112019c6d50065 0x7c437d404584ca) (w 0x19e11b874a80c7 0x1a611486490ff9 0x48401881f70039 0xf141bd806a803b))) (q (q (w 0xc2035c03103ee 0x1ac00e40198032 0x5e00b86c8803b 0x1140b7818b0829) (w 0xfc3368003003e 0x1f8c03e84470036 0x415d87cd03c6 0x1ac0fb845f0efe)) (q (w 0x1bcc11d850d0032 0x20cc0f1401b8062 0x1162088062807f 0x142c013812f007d) (w 0x1f8420684110032 0x11201fc03103ee 0xfc022c0310242 0xc4012853080db)))))) (q (q (q (q (q (w 0x6402081d30fd6 0x1cd40fb825502f6 0x1f64298406f8062 0x1be018802500de) (w 0x16c1e680391071 0x415d87dd052a 0x16e01881f708e2 0x4e37783750025)) (q (w 0x12bc02b82bf0af5 0x1c60378001020e 0x15cc198805b0025 0x41c018856f00e2) (w 0x415d806f01fe 0x104429840138afe 0x13cc25b40138026 0x10242628001097a))) (q (q (w 0x1bc07f8107094e 0x1bcc111801880b7 0x14f2038c0310f96 0x15242a3805700a6) (w 0x409c805b0812 0xc40fb80130012 0xc4015803c80a7 0x14aa015c0530026)) (q (w 0x52c38981e1000a 0x1c409980110696 0xac12482250446 0x1bc009800900a6) (w 0xc40fb845f0efe 0x640978530800b 0x1434216823b0036 0xc400281f70de6)))) (q (q (q (w 0x643f081488023 0x7dc337801d00c6 0x5c35a40138062 0x114c00c86b90fc2) (w 0x4c00487bf028a 0x7dc22f877f0022 0x4601880050046 0x121c1c283b308e1)) (q (w 0x51409c8107106e 0x7dc00480250452 0x4e00880050062 0x11400c40178a62) (w 0x4c00e80170fc2 0x4e002803103ee 0x10b411d806b0031 0x4400986f30a1a))) (q (q (w 0x1601881f7000a 0xc40fb842d0a61 0x7dc286842d007e 0x1b429840118062) (w 0x151c059853c8027 0xa4000853f0956 0x61c01780190812 0x7dc0048145000a)) (q (w 0x5e00980310022 0x10541a6803300bd 0xe740be80dd002e 0x61c01786b90032) (w 0x4c0048229028a 0x1dfc00082bb0022 0x4601881f708be 0x4e00880050581))))) (q (q (q (q (w 0x12c2364017881a 0x20ec01381cb009a 0x4c208801103ee 0x6e018802d0f9a) (w 0x120400ec4570de5 0x117c3bf801f002e 0x6c01c802d03ee 0x5e01880130822)) (q (w 0x76018802d0039 0x128200fc1930f6d 0x38c05b806501f6 0xb2c00f8255003a) (w 0x1e1c2d28637093e 0x6c01c8017081a 0xaec3e681e300fa 0x4401881f70002))) (q (q (w 0x5e00980050822 0x6e01881f70d51 0x18dc24f830d0941 0x18e4071801b0b4a) (w 0xe400c805d00a2 0x4401881f70002 0x142c00b8137025e 0x6e00980050822)) (q (w 0x1efc0e98187049d 0x4c208801b0696 0xc40fb8011002e 0x15da00bc013081a) (w 0x1c442ba401b800a 0x12bc00885850afe 0x68c23b401b8036 0xcfc27b86e90bd2)))) (q (q (q (w 0x144206812f0032 0x440098167002a 0x10f40028001002e 0x7dc00d80090f7e) (w 0x66c03840158062 0x7dc0048013025e 0x11a004c0150062 0x1f5401a807304b6)) (q (w 0x11240c4804f014e 0x4bc0e9883b0032 0x4422f877f0f7e 0x5c02c80090006) (w 0x95408080fb0de6 0x5401881f70336 0x62c0b082408033 0x95407d80190e56))) (q (q (w 0x7dc0cd80590de6 0x5400b80110062 0x4400282c10012 0xc0c386c88013) (w 0x10429082c08007 0x38c12a80030f9a 0x7dc22f877f0012 0x3c00880050062)) (q (w 0x4a001c0170016 0xe19180030822 0xc2a8867f02b1 0xc0ac4005800e) (w 0xc2a84009800e 0x3e0ad83d88017 0x1a008c0030a5d 0x1ebc2b140138006))))))))) (q (q (q (q (w 0x5e31e8380802b 0x15942b4863d0c31 0x5e2ae80170c36 0x159a00cc2230ed9) (w 0xffa00dc0070006 0x1f4c02a401d8a12 0xc20285590ac2 0xffc22384750936)) (q (w 0x101c2068229049e 0x20c021401f8822 0x10bc33f40238162 0x10f400b40258106) (w 0x41404280250866 0x1a9410a80230cca 0x101c22e801f02be 0x93c23a80030822))) (q (q (w 0x5e114825301c6 0x1a400c844f0f69 0x5c0ce81970326 0x8a429240178452) (w 0x61435d4019833a 0x660cb80690032 0x1840b484070039 0x6412780030092)) (q (w 0x8200cc229002e 0xc00b801902be 0x15a200bc0030a5e 0x6f200cc0070006) (w 0x108c273401f8846 0x8e058801a8043 0x182006c00d0035 0x19c00d40258846)))) (q (q (q (w 0x76211801c8037 0x1c11482a5003d 0x1a013c52f003f 0x5e2a88159002e) (w 0xea014c0030ac1 0x73c00f40138026 0x940af83ff003a 0x2411483230006)) (q (w 0xc01b8026803b 0x24206800b0646 0x1aea00fc0030a5e 0x14401083ff001e) (w 0x103400e8563002a 0x2411483230002 0x2c00880030ab6 0x3e0088411003e))) (q (q (w 0x47c3f081fd0415 0x79c34140118006 0x643b38197085a 0x8c00d843d0022) (w 0x10440068029000a 0x2400980170452 0x3c00180010576 0x1c00580030a5e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h31 h79 h95 h109 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1433,(R u127 (R u119 Z2834 119) 127),Z4157⟩,⟨(R u65 Z449 65),Z1781,(R (R Z3224 u125 125) u128 128),(R u65 Z449 65)⟩,⟨Z820,(R u98 Z2160 98),Z3958,Z820⟩,⟨Z1126,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4062 u29 29),Z1126⟩⟩,⟨⟨(R u65 Z127 65),Z1520,(R Z2911 u128 128),(R u65 Z127 65)⟩,⟨(R Z560 u79 79),Z1855,Z3866,(R Z560 u79 79)⟩,⟨(R u82 Z907 82),Z2233,Z4008,(R u82 Z907 82)⟩,⟨Z1223,(R u98 (R u82 Z2583 82) 98),Z4082,Z1223⟩⟩,⟨⟨(R u65 Z233 65),Z1551,Z2968,(R u65 Z233 65)⟩,⟨Z650,(R u119 Z1990 119),Z3915,Z650⟩,⟨Z970,Z2268,(R Z4026 u23 23),Z970⟩,⟨Z1286,Z2678,Z4110,Z1286⟩⟩,⟨⟨Z345,(R u34 (R Z1729 u2 2) 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z345⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),Z2060,Z3936,(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨Z1052,Z2368,(R Z4044 u27 27),Z1052⟩,⟨(R (R Z1390 u95 95) u123 123),(R u119 Z2739 119),Z4136,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1441,(R u127 (R u119 Z2843 119) 127),Z4161⟩,⟨(R Z510 u66 66),Z1795,Z3317,(R Z510 u66 66)⟩,⟨(R Z825 u79 79),(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3982 u23 23),(R Z825 u79 79)⟩,⟨(R u119 Z1168 119),(R (R Z2482 u111 111) u128 128),(R Z4067 u32 32),(R u119 Z1168 119)⟩⟩,⟨⟨Z139,Z1530,(R (R (R Z2938 u59 59) u61 61) u185 185),Z139⟩,⟨Z597,(R Z1903 u109 109),Z3899,Z597⟩,⟨(R u82 Z914 82),Z2250,Z4014,(R u82 Z914 82)⟩,⟨Z1231,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4092,Z1231⟩⟩,⟨⟨Z249,Z1646,Z2994,Z249⟩,⟨(R (R Z668 u79 79) u109 109),Z2018,Z3921,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z999 82),(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z4030 u23 23),(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),Z2691,Z4115,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1735 98),Z3113,(R Z351 u79 79)⟩,⟨(R u15 Z781 15),Z2064,Z3942,(R u15 Z781 15)⟩,⟨Z1064,Z2374,(R Z4048 u27 27),Z1064⟩,⟨Z1410,Z2767,Z4140,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1481,(R u127 (R u119 Z2850 119) 127),Z4165⟩,⟨Z541,(R u98 Z1829 98),Z3496,Z541⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2217 u111 111) u123 123),Z3992,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1201,Z2488,(R Z4072 u32 32),Z1201⟩⟩,⟨⟨(R Z189 u66 66),Z1535,Z2958,(R Z189 u66 66)⟩,⟨Z612,(R u98 Z1942 98),(R Z3903 u32 32),Z612⟩,⟨Z949,Z2255,(R (R Z4018 u23 23) u29 29),Z949⟩,⟨Z1265,(R u119 Z2626 119),Z4097,Z1265⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1655 u95 95) u128 128),Z3003,(R Z295 u66 66)⟩,⟨Z707,Z2031,(R Z3925 u32 32),Z707⟩,⟨(R u82 Z1009 82),Z2329,(R (R Z4034 u27 27) u29 29),(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2700,(R Z4124 u109 109),(R u82 Z1331 82)⟩⟩,⟨⟨Z381,(R u98 (R Z1745 u66 66) 98),(R (R Z3122 u123 123) u128 128),Z381⟩,⟨Z790,(R Z2112 u109 109),(R Z3946 u32 32),Z790⟩,⟨Z1076,(R Z2378 u109 109),(R Z4053 u29 29),Z1076⟩,⟨Z1424,Z2787,Z4146,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1497 u95 95) u125 125),(R u119 Z2888 119),(R u65 Z116 65)⟩,⟨Z548,(R u98 Z1839 98),Z3639,Z548⟩,⟨(R u82 Z901 82),(R (R Z2222 u111 111) u123 123),Z4000,(R u82 Z901 82)⟩,⟨Z1214,Z2539,(R Z4076 u32 32),Z1214⟩⟩,⟨⟨(R u1 Z213 1),Z1540,(R Z2962 u123 123),(R u1 Z213 1)⟩,⟨Z617,Z1955,Z3909,Z617⟩,⟨Z961,Z2261,(R Z4022 u23 23),Z961⟩,⟨Z1277,(R Z2644 u123 123),Z4102,Z1277⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1689 65) 98),Z3015,Z329⟩,⟨Z721,Z2051,Z3931,Z721⟩,⟨Z1021,Z2345,(R Z4039 u27 27),Z1021⟩,⟨Z1375,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4131 u109 109),Z1375⟩⟩,⟨⟨(R u65 Z440 65),Z1765,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u65 Z440 65)⟩,⟨Z816,(R u98 Z2151 98),Z3952,Z816⟩,⟨(R u82 Z1109 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4058 u29 29),(R u82 Z1109 82)⟩,⟨Z1428,Z2799,Z4153,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1437,(R u127 (R u119 Z2837 119) 127),Z4158⟩,⟨(R u65 Z450 65),Z1789,(R (R Z3225 u125 125) u128 128),(R u65 Z450 65)⟩,⟨Z821,Z2170,Z3959,Z821⟩,⟨Z1156,(R (R Z2461 u64 64) u176 176),(R Z4063 u29 29),Z1156⟩⟩,⟨⟨(R u65 Z128 65),Z1527,Z2912,(R u65 Z128 65)⟩,⟨Z565,Z1866,Z3868,Z565⟩,⟨(R u82 Z909 82),Z2239,Z4010,(R u82 Z909 82)⟩,⟨Z1225,(R u98 (R u82 Z2586 82) 98),(R Z4084 u109 109),Z1225⟩⟩,⟨⟨(R u65 Z237 65),Z1552,Z2969,(R u65 Z237 65)⟩,⟨Z652,(R u119 Z1994 119),Z3916,Z652⟩,⟨(R u18 Z972 18),Z2269,(R Z4027 u23 23),(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),Z2681,Z4111,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1730 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z347 u79 79)⟩,⟨Z777,Z2061,Z3937,Z777⟩,⟨Z1057,Z2369,(R Z4045 u27 27),Z1057⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2751 u125 125),Z4137,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1444,(R u127 (R u119 Z2846 119) 127),Z4162⟩,⟨Z512,(R u98 Z1826 98),Z3328,Z512⟩,⟨(R Z826 u79 79),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3984 u27 27),(R Z826 u79 79)⟩,⟨(R Z1176 u95 95),(R (R Z2484 u111 111) u128 128),(R Z4068 u32 32),(R Z1176 u95 95)⟩⟩,⟨⟨Z146,Z1532,Z2946,Z146⟩,⟨Z598,Z1905,(R Z3900 u23 23),Z598⟩,⟨(R u82 (R Z916 u66 66) 82),Z2252,Z4015,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4093,Z1235⟩⟩,⟨⟨Z261,Z1649,Z2995,Z261⟩,⟨Z699,Z2019,(R Z3922 u23 23),Z699⟩,⟨(R u82 Z1000 82),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z4031 u23 23),(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z2693,Z4117,(R u82 Z1323 82)⟩⟩,⟨⟨Z353,(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),Z353⟩,⟨(R u15 Z782 15),Z2076,(R Z3943 u23 23),(R u15 Z782 15)⟩,⟨Z1069,Z2375,(R Z4049 u27 27),Z1069⟩,⟨Z1414,Z2768,Z4142,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1494 u95 95),(R u127 (R u119 Z2852 119) 127),Z4166⟩,⟨Z542,(R u98 Z1836 98),Z3517,Z542⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2219 u111 111) u123 123),Z3994,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1210,Z2499,(R Z4073 u32 32),Z1210⟩⟩,⟨⟨(R Z190 u66 66),Z1536,(R (R Z2959 u123 123) u125 125),(R Z190 u66 66)⟩,⟨Z614,(R u98 Z1943 98),Z3905,Z614⟩,⟨Z951,Z2256,(R (R Z4019 u23 23) u32 32),Z951⟩,⟨Z1268,(R u119 Z2627 119),Z4098,Z1268⟩⟩,⟨⟨Z300,(R (R Z1656 u95 95) u128 128),Z3004,Z300⟩,⟨Z711,Z2039,Z3927,Z711⟩,⟨(R u82 Z1010 82),Z2332,(R (R Z4035 u27 27) u32 32),(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4128 u109 109),(R u82 Z1332 82)⟩⟩,⟨⟨Z402,Z1746,(R Z3123 u128 128),Z402⟩,⟨Z792,(R Z2115 u109 109),Z3948,Z792⟩,⟨(R u18 Z1081 18),(R Z2379 u109 109),(R Z4054 u29 29),(R u18 Z1081 18)⟩,⟨Z1425,Z2788,Z4148,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1499 u95 95) u125 125),(R u119 Z2889 119),(R u65 Z117 65)⟩,⟨Z554,(R u98 Z1840 98),Z3641,Z554⟩,⟨(R u82 Z902 82),Z2223,Z4004,(R u82 Z902 82)⟩,⟨Z1216,(R u34 (R u18 Z2560 18) 34),(R Z4077 u32 32),Z1216⟩⟩,⟨⟨(R u65 Z226 65),Z1541,(R (R Z2964 u123 123) u125 125),(R u65 Z226 65)⟩,⟨Z618,Z1958,Z3912,Z618⟩,⟨Z963,Z2262,(R Z4023 u23 23),Z963⟩,⟨Z1280,Z2647,Z4105,Z1280⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1692 65) 98),Z3016,Z332⟩,⟨Z722,Z2052,Z3933,Z722⟩,⟨Z1023,Z2348,(R (R Z4040 u27 27) u109 109),Z1023⟩,⟨Z1381,(R u119 Z2727 119),(R Z4132 u109 109),Z1381⟩⟩,⟨⟨(R u65 Z443 65),Z1770,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u65 Z443 65)⟩,⟨Z817,(R u98 Z2154 98),Z3954,Z817⟩,⟨(R u82 Z1113 82),(R (R Z2457 u47 47) u176 176),(R Z4059 u29 29),(R u82 Z1113 82)⟩,⟨Z1429,Z2800,Z4154,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1438,(R u127 (R u119 Z2840 119) 127),Z4159⟩,⟨(R u65 Z452 65),Z1792,(R (R Z3226 u125 125) u128 128),(R u65 Z452 65)⟩,⟨Z822,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3960,Z822⟩,⟨(R u119 Z1159 119),Z2474,(R Z4064 u29 29),(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z129 65),Z1528,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u65 Z129 65)⟩,⟨Z585,Z1868,Z3895,Z585⟩,⟨(R u82 Z910 82),Z2242,Z4011,(R u82 Z910 82)⟩,⟨Z1226,(R u98 (R u82 Z2587 82) 98),Z4086,Z1226⟩⟩,⟨⟨(R u65 Z238 65),Z1643,Z2977,(R u65 Z238 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2006 u111 111),Z3917,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z997 82),Z2273,(R Z4028 u23 23),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z2682,Z4112,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1731 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z348 u79 79)⟩,⟨(R u15 Z778 15),Z2062,Z3938,(R u15 Z778 15)⟩,⟨Z1058,Z2370,(R Z4046 u27 27),Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),Z2753,Z4138,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1446,(R u127 (R u119 Z2847 119) 127),Z4163⟩,⟨(R u15 Z513 15),(R u98 Z1827 98),Z3488,(R u15 Z513 15)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2200,(R Z3986 u29 29),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R (R Z2485 u111 111) u128 128),(R (R Z4069 u32 32) u109 109),Z1182⟩⟩,⟨⟨Z158,Z1533,Z2947,Z158⟩,⟨Z604,(R u98 Z1932 98),(R Z3901 u27 27),Z604⟩,⟨Z917,Z2253,Z4016,Z917⟩,⟨Z1262,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4094,Z1262⟩⟩,⟨⟨Z262,(R Z1653 u95 95),Z2997,Z262⟩,⟨Z700,Z2020,(R Z3923 u27 27),Z700⟩,⟨(R u82 Z1007 82),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z4032 u23 23),(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),Z2696,Z4120,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z377 u136 136),(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),(R Z377 u136 136)⟩,⟨(R u15 Z784 15),Z2093,(R Z3944 u27 27),(R u15 Z784 15)⟩,⟨Z1072,(R Z2376 u109 109),(R (R Z4050 u29 29) u32 32),Z1072⟩,⟨Z1421,Z2781,Z4143,Z1421⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1495 u95 95) u125 125),(R u119 Z2855 119),Z4167⟩,⟨Z546,(R u98 Z1837 98),Z3632,Z546⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2220 u123 123),Z3996,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1211,Z2537,(R Z4074 u32 32),Z1211⟩⟩,⟨⟨(R Z191 u66 66),Z1538,(R (R Z2960 u123 123) u125 125),(R Z191 u66 66)⟩,⟨Z615,(R u98 Z1948 98),Z3906,Z615⟩,⟨Z952,Z2257,(R Z4020 u23 23),Z952⟩,⟨Z1273,(R u119 Z2632 119),Z4100,Z1273⟩⟩,⟨⟨Z307,(R (R Z1657 u95 95) u128 128),Z3007,Z307⟩,⟨Z713,Z2042,Z3928,Z713⟩,⟨(R u82 Z1011 82),Z2333,(R Z4037 u27 27),(R u82 Z1011 82)⟩,⟨Z1369,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4129 u109 109),Z1369⟩⟩,⟨⟨Z405,Z1752,Z3177,Z405⟩,⟨Z795,(R u98 Z2145 98),Z3949,Z795⟩,⟨(R u82 Z1103 82),(R Z2380 u109 109),(R (R Z4055 u29 29) u109 109),(R u82 Z1103 82)⟩,⟨Z1426,Z2794,Z4150,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1500,(R u119 Z2892 119),(R u65 Z125 65)⟩,⟨Z558,(R u98 Z1841 98),Z3644,Z558⟩,⟨(R u82 Z903 82),Z2229,Z4006,(R u82 Z903 82)⟩,⟨Z1217,(R u34 (R u18 Z2561 18) 34),(R Z4078 u32 32),Z1217⟩⟩,⟨⟨(R u65 Z231 65),Z1542,Z2965,(R u65 Z231 65)⟩,⟨(R u15 Z619 15),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3913,(R u15 Z619 15)⟩,⟨Z964,Z2265,(R (R Z4024 u23 23) u109 109),Z964⟩,⟨Z1282,Z2652,Z4107,Z1282⟩⟩,⟨⟨Z336,(R u98 (R u65 Z1694 65) 98),Z3017,Z336⟩,⟨(R u31 (R u15 Z727 15) 31),Z2054,Z3934,(R u31 (R u15 Z727 15) 31)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2349,(R Z4041 u27 27),(R (R Z1044 u23 23) u29 29)⟩,⟨(R Z1388 u95 95),(R u119 Z2730 119),Z4134,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1777,(R (R (R Z3201 u61 61) u64 64) u190 190),(R u65 Z446 65)⟩,⟨Z818,(R u98 Z2157 98),Z3956,Z818⟩,⟨(R u82 Z1115 82),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z4060 u29 29),(R u82 Z1115 82)⟩,⟨Z1430,Z2801,Z4155,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1439,(R u127 (R u119 Z2841 119) 127),Z4160⟩,⟨(R Z509 u66 66),Z1794,(R (R Z3227 u125 125) u128 128),(R Z509 u66 66)⟩,⟨Z823,(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z3981 u23 23),Z823⟩,⟨(R u119 Z1162 119),Z2476,(R Z4066 u32 32),(R u119 Z1162 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1529,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z130 65)⟩,⟨Z594,(R Z1900 u109 109),Z3896,Z594⟩,⟨(R u82 Z912 82),Z2243,Z4012,(R u82 Z912 82)⟩,⟨Z1228,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4090,Z1228⟩⟩,⟨⟨Z244,Z1644,Z2992,Z244⟩,⟨(R (R Z667 u79 79) u109 109),Z2011,Z3918,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z998 82),Z2275,(R Z4029 u23 23),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2690,Z4113,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1732 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z350 u79 79)⟩,⟨(R u15 Z779 15),Z2063,Z3939,(R u15 Z779 15)⟩,⟨Z1063,Z2371,(R Z4047 u27 27),Z1063⟩,⟨Z1394,Z2755,Z4139,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1478,(R u127 (R u119 Z2849 119) 127),Z4164⟩,⟨(R u15 Z519 15),(R u98 Z1828 98),Z3495,(R u15 Z519 15)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2205,(R Z3988 u32 32),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1198,(R (R Z2486 u111 111) u128 128),(R Z4070 u32 32),Z1198⟩⟩,⟨⟨Z159,Z1534,Z2948,Z159⟩,⟨Z611,(R u98 Z1936 98),(R Z3902 u29 29),Z611⟩,⟨Z948,Z2254,(R (R Z4017 u23 23) u27 27),Z948⟩,⟨Z1264,Z2623,Z4096,Z1264⟩⟩,⟨⟨Z276,(R (R Z1654 u95 95) u128 128),Z2998,Z276⟩,⟨Z701,Z2021,(R Z3924 u29 29),Z701⟩,⟨(R u82 Z1008 82),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z4033 u23 23),(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),Z2697,Z4122,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z378 u136 136),(R u98 Z1740 98),(R (R Z3120 u123 123) u128 128),(R Z378 u136 136)⟩,⟨(R u15 Z786 15),Z2106,(R Z3945 u29 29),(R u15 Z786 15)⟩,⟨Z1074,(R Z2377 u109 109),(R Z4052 u29 29),Z1074⟩,⟨Z1423,Z2782,Z4144,Z1423⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1496 u95 95) u125 125),Z2871,Z88⟩,⟨Z547,(R u98 Z1838 98),Z3633,Z547⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2221 u111 111) u123 123),(R Z3998 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1213,Z2538,(R Z4075 u32 32),Z1213⟩⟩,⟨⟨(R Z193 u66 66),Z1539,(R (R Z2961 u123 123) u125 125),(R Z193 u66 66)⟩,⟨Z616,(R u98 Z1949 98),(R Z3908 u109 109),Z616⟩,⟨Z960,Z2258,(R Z4021 u23 23),Z960⟩,⟨Z1274,(R u119 Z2633 119),Z4101,Z1274⟩⟩,⟨⟨(R u15 Z309 15),(R u34 (R u1 Z1663 1) 34),Z3013,(R u15 Z309 15)⟩,⟨Z718,Z2045,Z3929,Z718⟩,⟨(R u82 Z1012 82),Z2339,(R Z4038 u27 27),(R u82 Z1012 82)⟩,⟨Z1370,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4130 u109 109),Z1370⟩⟩,⟨⟨(R u65 Z434 65),Z1763,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u65 Z434 65)⟩,⟨Z815,(R u98 Z2148 98),(R Z3951 u109 109),Z815⟩,⟨(R u82 Z1107 82),Z2435,(R Z4056 u29 29),(R u82 Z1107 82)⟩,⟨Z1427,Z2795,Z4152,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1519,Z2897,(R u65 Z126 65)⟩,⟨(R Z559 u79 79),Z1850,Z3756,(R Z559 u79 79)⟩,⟨(R u82 Z906 82),Z2230,Z4007,(R u82 Z906 82)⟩,⟨Z1222,(R u98 (R u82 Z2577 82) 98),Z4080,Z1222⟩⟩,⟨⟨(R u65 Z232 65),Z1548,Z2966,(R u65 Z232 65)⟩,⟨(R u15 Z622 15),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3914,(R u15 Z622 15)⟩,⟨Z966,Z2266,(R Z4025 u23 23),Z966⟩,⟨Z1285,Z2665,Z4109,Z1285⟩⟩,⟨⟨Z342,(R u98 (R u65 Z1695 65) 98),Z3071,Z342⟩,⟨(R u31 (R u15 Z736 15) 31),Z2055,Z3935,(R u31 (R u15 Z736 15) 31)⟩,⟨Z1051,Z2367,(R Z4043 u27 27),Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),Z2733,Z4135,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1780,Z3222,(R u65 Z447 65)⟩,⟨Z819,(R u98 Z2158 98),Z3957,Z819⟩,⟨(R u82 Z1121 82),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4061 u29 29),(R u82 Z1121 82)⟩,⟨Z1432,Z2802,Z4156,Z1432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
