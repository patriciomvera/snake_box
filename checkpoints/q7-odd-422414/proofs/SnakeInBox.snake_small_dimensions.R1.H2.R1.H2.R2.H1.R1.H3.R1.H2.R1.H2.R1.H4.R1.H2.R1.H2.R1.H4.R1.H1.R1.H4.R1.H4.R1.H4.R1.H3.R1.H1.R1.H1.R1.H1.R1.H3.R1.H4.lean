import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 548871) (lf 7852171315) (lf 139103322218709) (lf 3424627)) (node (lf 1187857) (lf 614467) (lf 129758144512202) (lf 113260167282716)) (node (lf 120409073901723) (lf 8634058123378647646346) (lf 2040039) (lf 1425509)) (node (lf 12416524455) (lf 9003002018649834406036) (lf 3277107) (lf 133054732320846))) (node (node (lf 4765048839) (lf 100617327796375) (lf 15101305041) (lf 3416479)) (node (lf 14161207443) (lf 1026937276964864194) (lf 139104396091597) (lf 1523870)) (node (lf 87421577519247) (lf 1504246261309063238) (lf 16712114409) (lf 1876150)) (node (lf 129204361715851) (lf 66526963769369) (lf 3408207) (lf 126458467762266))) (node (node (lf 2885804043) (lf 136901614182553) (lf 1892455) (lf 126453501706256)) (node (lf 87421443301511) (lf 8486466154191170060422) (lf 132506990739664) (lf 1425571)) (node (lf 1466531) (lf 123709085573325) (lf 139104060407996) (lf 15704997994)) (node (lf 97318524510375) (lf 1558295504352788506) (lf 3539291) (lf 15705350250))) (node (node (lf 43431850270727) (lf 4094009373) (lf 66528037642281) (lf 119856968712216)) (node (lf 1269787) (lf 58829174317131) (lf 68727597867123) (lf 15435874339)) (node (lf 100616656707719) (lf 50033618214931) (lf 3326231) (lf 15704342595)) (node (lf 132503030849705) (lf 51133398294557) (lf 3309929) (lf 138554572243056)))) (node (node (node (lf 1204359) (lf 16443154611) (lf 139103053717661) (lf 3342709)) (node (lf 10035244958226898321416) (lf 1663171) (lf 1941613) (lf 10469810204)) (node (lf 8043618171440365453450) (lf 7315497035) (lf 1990871) (lf 16107552880)) (node (lf 15637815465) (lf 1540279456911376406) (lf 3408193) (lf 123159664394326))) (node (node (lf 11208351879) (lf 828762948696850582) (lf 63229100089443) (lf 83572547584016)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 8855504637150434525356) (lf 14362591318)) (node (lf 15100797085) (lf 114912858300559) (lf 1121530463204868280) (lf 16241836146)) (node (lf 8633859947400709554314) (lf 123709622509721) (lf 3539279) (lf 136354072559706))) (node (node (lf 11476787339) (lf 1116994424494424216) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 118208171532435) (lf 7047028745) (lf 1990771) (lf 1523875)) (node (lf 1417385) (lf 114912858284177) (lf 3260675) (lf 16912957564)) (node (lf 792729753094504590) (lf 120960977617098) (lf 3440993) (lf 16644874360))) (node (node (lf 96216999387271) (lf 103916399665309) (lf 132506789404873) (lf 131951596797976)) (node (lf 87421711769747) (lf 58829174300683) (lf 68727329415221) (lf 16107462768)) (node (lf 6715398561535624495238) (lf 133605361344659) (lf 3375389) (lf 16241942642)) (node (lf 1466419) (lf 53332555767837) (lf 3457387) (lf 1466419)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 9298167940976408625308) (lf 3449251)) (node (lf 14027202705) (lf 1646787) (lf 59930564993069) (lf 131951865233436)) (node (lf 10478164998020038606868) (lf 14027432139) (lf 1761463) (lf 1523894)) (node (lf 1400875) (lf 14564384919) (lf 3178821) (lf 128657222615126))) (node (node (lf 13356032135) (lf 8120639529) (lf 8929278099347788546210) (lf 12214992912)) (node (lf 46731190542357) (lf 118211393167559) (lf 1657386792527921232) (lf 1876126)) (node (lf 123155772539024) (lf 113813011087502) (lf 1711436585662906428) (lf 1597626)) (node (lf 7315234859) (lf 9150593986187843240136) (lf 3473751) (lf 128657893703776))) (node (node (lf 13624500363) (lf 102816351084699) (lf 15504007335) (lf 10939990040)) (node (lf 7896026202252887867526) (lf 14564335817) (lf 1666395641519685682) (lf 13825064995)) (node (lf 1876141) (lf 132506252353737) (lf 3449251) (lf 14630469699)) (node (lf 96218677297294) (lf 990912328639266970) (lf 3539297) (lf 133056342933606))) (node (node (lf 96217938911371) (lf 139100906021021) (lf 9150666052579048063144) (lf 10604478492)) (node (lf 102814874558611) (lf 129206509478091) (lf 139104664576181) (lf 1491118)) (node (lf 3825541159) (lf 5973385299) (lf 3309861) (lf 117661569302606)) (node (lf 133603213615283) (lf 123709890977997) (lf 3375473) (lf 133603213615283)))) (node (node (node (lf 873787397950750854) (lf 12416639155) (lf 193520556802128) (lf 3187075)) (node (lf 5570453523) (lf 1745097) (lf 132507057873101) (lf 1294371)) (node (lf 14832607389) (lf 15906513101) (lf 1693419988130267224) (lf 14362787926)) (node (lf 102815948431499) (lf 66526963769431) (lf 3342661) (lf 138552827412566))) (node (node (lf 22541666230281) (lf 101717107875993) (lf 1876195) (lf 113259361976336)) (node (lf 47830433718279) (lf 127007486173319) (lf 132507057856721) (lf 16241639538)) (node (lf 417827) (lf 62128917192783) (lf 139104127525053) (lf 15033909344)) (node (lf 15906218155) (lf 1794139) (lf 3391835) (lf 138553498501216))) (node (node (lf 774704907479523466) (lf 103366643761306) (lf 66528037642343) (lf 10201096216)) (node (lf 12416393367) (lf 14564270217) (lf 16309313715) (lf 14631067738)) (node (lf 1324080283297005574) (lf 50033618231379) (lf 3383707) (lf 1597541)) (node (lf 7583703057) (lf 53332555817037) (lf 3424615) (lf 133056611369066))) (node (node (lf 113810124955783) (lf 466993) (lf 1630362445917470762) (lf 12215091228)) (node (lf 102815008776339) (lf 129206509461643) (lf 9298276040563618513076) (lf 13825851470)) (node (lf 7046897705) (lf 14832836821) (lf 3522857) (lf 15369617486)) (node (lf 8929043885775664726162) (lf 121510733455517) (lf 3482023) (lf 8929043885775664726162))))) (node (node (node (node (lf 548883) (lf 4094107701) (lf 123709890928797) (lf 3473779)) (node (lf 44531361898505) (lf 680003) (lf 129758144512170) (lf 117658213859356)) (node (lf 120409073868947) (lf 8634058124478159274122) (lf 2040023) (lf 1876142)) (node (lf 15637749927) (lf 1761367) (lf 3309875) (lf 136353267253326))) (node (node (lf 9597689991) (lf 12282388647) (lf 15101272273) (lf 3441021)) (node (lf 12013756563) (lf 1630279) (lf 139104396091565) (lf 1294403)) (node (lf 87421510402190) (lf 1504246261309063182) (lf 16712114393) (lf 15436529766)) (node (lf 129205167022219) (lf 123709622509781) (lf 3440975) (lf 128657491050586))) (node (node (lf 5033287691) (lf 1116994424628740264) (lf 57731273482311) (lf 128652524994576)) (node (lf 100615985504407) (lf 8486466157489704943750) (lf 132506990739632) (lf 1490979)) (node (lf 1859747) (lf 132505178595533) (lf 3162371) (lf 16107651184)) (node (lf 97318524510351) (lf 121510733439179) (lf 3318163) (lf 16108003440))) (node (node (lf 1215980696489771014) (lf 8389107741) (lf 108807456308923179341512744) (lf 123155503644696)) (node (lf 50029725442067) (lf 58829979623499) (lf 66528306159701) (lf 15436374118)) (node (lf 100617059360903) (lf 63227757748243) (lf 3375385) (lf 15705071722)) (node (lf 132503030849681) (lf 68725718605901) (lf 3359083) (lf 136355683172466)))) (node (node (node (lf 1335431) (lf 12685090997) (lf 139103053652125) (lf 3252619)) (node (lf 10035389073414974177288) (lf 1728707) (lf 68727060930667) (lf 15369207836)) (node (lf 1286173) (lf 6241787981) (lf 1990839) (lf 16241770610)) (node (lf 12416524425) (lf 1540278906820018198) (lf 3506497) (lf 14362124374))) (node (node (lf 13355835527) (lf 1515577) (lf 106993846205060452603936802) (lf 10604380176)) (node (lf 1220629) (lf 56630687948871) (lf 9298226494919463764140) (lf 14631026778)) (node (lf 10671562897) (lf 114363102478534) (lf 2072701) (lf 16644489336)) (node (lf 8633913990596238000266) (lf 119311441666201) (lf 3359063) (lf 138553095848026))) (node (node (lf 13624270987) (lf 103916399648939) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 100615985488007) (lf 14027399367) (lf 64329148555347) (lf 1597475)) (node (lf 1482921) (lf 132506252353743) (lf 3293443) (lf 13826023502)) (node (lf 96768768688294) (lf 990912328639266970) (lf 3473761) (lf 16913309820))) (node (node (lf 96217938927759) (lf 139100906021045) (lf 136905372803273) (lf 133051108442136)) (node (lf 87421711769739) (lf 58829979607051) (lf 112434676543674628493180980) (lf 16241680498)) (node (lf 8486285992611741450374) (lf 8929206034056162730178) (lf 3522845) (lf 16643981379)) (node (lf 1378130076700524562) (lf 53332555702301) (lf 3506539) (lf 1378130076700524562)))) (node (node (node (lf 1597579) (lf 9002857885867424759956) (lf 1843297) (lf 3473785)) (node (lf 7674638247921714299016) (lf 1679555) (lf 68727060930637) (lf 133051376877596)) (node (lf 10478164998020038606860) (lf 14832738507) (lf 1117025763931635894) (lf 1491011)) (node (lf 1342096881098178570) (lf 972895731106496662) (lf 3195205) (lf 131955757547606))) (node (node (lf 7305658333200028598407) (lf 8120639513) (lf 827491) (lf 12483428368)) (node (lf 954862087519273109) (lf 127007486189767) (lf 1657386792527921200) (lf 15436333158)) (node (lf 1335331) (lf 1712209) (lf 1711436585126035516) (lf 13825949774)) (node (lf 4094042157) (lf 9150593986187843240088) (lf 3490135) (lf 131956428636256))) (node (node (lf 15944059559947) (lf 846779546229620890) (lf 15503777959) (lf 11678187544)) (node (lf 1253401) (lf 15638077641) (lf 1666395090623021106) (lf 13825761358)) (node (lf 1876149) (lf 8855378520966094717072) (lf 3482023) (lf 14631329882)) (node (lf 1450033) (lf 120410617757850) (lf 3342691) (lf 136354877866086))) (node (node (lf 113810124955787) (lf 851282596235411612) (lf 9150634525732254580904) (lf 10469269532)) (node (lf 120407060603027) (lf 129207314784459) (lf 139104933028053) (lf 1523886)) (node (lf 7046766631) (lf 14564368595) (lf 3326245) (lf 119860592590926)) (node (lf 102816619585683) (lf 139103322218715) (lf 3408241) (lf 102816619585683)))) (node (node (node (lf 1105927) (lf 101717107859607) (lf 193520556769360) (lf 3219847)) (node (lf 10403094675) (lf 1745101) (lf 132507057873069) (lf 1335454)) (node (lf 10671579287) (lf 15906611405) (lf 1693419988130267192) (lf 14631223386)) (node (lf 129205167038635) (lf 53332287348761) (lf 3342667) (lf 123159932829786))) (node (node (lf 40133852274697) (lf 136901614297257) (lf 1908965) (lf 117657408552976)) (node (lf 1252013892092182534) (lf 8486466157489772093634) (lf 132507057856689) (lf 16644292728)) (node (lf 811043) (lf 53331750412305) (lf 139104597410012) (lf 1523813)) (node (lf 12685025453) (lf 1558296054712647754) (lf 3440987) (lf 15435874405))) (node (node (lf 918828892453707914) (lf 102816283967642) (lf 66527500755017) (lf 13087473688)) (node (lf 14563877015) (lf 8560262142083443769480) (lf 16309182643) (lf 15033720928)) (node (lf 100617059377319) (lf 63227757764691) (lf 3244303) (lf 1876163)) (node (lf 97318524526737) (lf 68725987057755) (lf 3457383) (lf 136355146301546))) (node (node (lf 113811198697607) (lf 175925887434800) (lf 1630362445917274154) (lf 12483526684)) (node (lf 120407194820755) (lf 129207314768011) (lf 9150688575524852891828) (lf 14362722390)) (node (lf 7046766601) (lf 16443449557) (lf 3162411) (lf 126457662455886)) (node (lf 8929061900174174208146) (lf 139103053766861) (lf 3506545) (lf 8929061900174174208146))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416622771) (lf 139103322218701) (lf 3506547)) (node (lf 44533509398541) (lf 811075) (lf 129758144315562) (lf 119857237147676)) (node (lf 120409073868939) (lf 5436448843) (lf 2039991) (lf 15436464230)) (node (lf 12416589993) (lf 1540279456911474758) (lf 3350935) (lf 138552290541646))) (node (node (lf 11208302727) (lf 12282388631) (lf 123709823844560) (lf 3506557)) (node (lf 14161240211) (lf 47834058006599) (lf 139104127393965) (lf 1597598)) (node (lf 10671595673) (lf 1504246261309030414) (lf 16712114361) (lf 15704965226)) (node (lf 6862972516324592599178) (lf 119311441764505) (lf 3457359) (lf 131956025983066))) (node (node (lf 13624254603) (lf 1116994424628740248) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 100615582834823) (lf 1646665) (lf 132506990543024) (lf 1491107)) (node (lf 10773348927599370633250) (lf 123709085573321) (lf 3195139) (lf 16241868914)) (node (lf 97318524477583) (lf 121510733373595) (lf 3375457) (lf 16241279077))) (node (node (lf 96216999387275) (lf 68723570810909) (lf 108807751488355205353373736) (lf 126454038577176)) (node (lf 50029725442059) (lf 58829979639883) (lf 66528306159669) (lf 15704342563)) (node (lf 127005875364007) (lf 120410819158163) (lf 3522841) (lf 16107044931)) (node (lf 132503030800529) (lf 51133398229021) (lf 3391851) (lf 138554706460786)))) (node (node (node (lf 1597575) (lf 16443187381) (lf 8265136760400524181660) (lf 3375481)) (node (lf 11879456911) (lf 1859779) (lf 62129722712109) (lf 126454307012636)) (node (lf 51129237069845) (lf 7315529805) (lf 1892567) (lf 16644423800)) (node (lf 15637881001) (lf 14564384979) (lf 3522881) (lf 15369683030))) (node (node (lf 11208417415) (lf 8120639541) (lf 8634112179769926238370) (lf 10939924496)) (node (lf 15944596496403) (lf 47834057990151) (lf 9298240007367613317292) (lf 15033679968)) (node (lf 15100797081) (lf 114363102478478) (lf 1711436585663037532) (lf 16912924796)) (node (lf 8633913991695749628042) (lf 136904298930389) (lf 3408215) (lf 15369764960))) (node (node (lf 11476885643) (lf 103916399648923) (lf 15638257863) (lf 85772107743256)) (node (lf 118208171532423) (lf 14564270279) (lf 1666395641519816786) (lf 1335363)) (node (lf 1876137) (lf 132505178595473) (lf 3326211) (lf 14362001475)) (node (lf 96768768688270) (lf 120960977617050) (lf 3490145) (lf 128658296356966))) (node (node (lf 113810124972175) (lf 103916399599773) (lf 136905372803241) (lf 136349643374616)) (node (lf 102815008792731) (lf 99740291233316286277107722) (lf 139104933028083) (lf 16644333688)) (node (lf 8486322021408760414342) (lf 8043744303020015894674) (lf 3178789) (lf 16644595832)) (node (lf 102816619602099) (lf 68725987057693) (lf 3539307) (lf 102816619602099)))) (node (node (node (lf 1335443) (lf 101717107957927) (lf 1585320401323098192) (lf 3506553)) (node (lf 1204243) (lf 1745091) (lf 68727060930605) (lf 136349911810076)) (node (lf 12684861595) (lf 15906480331) (lf 2039929) (lf 1597622)) (node (lf 102816082665643) (lf 1777753) (lf 3260741) (lf 133055269191766))) (node (node (lf 1122313) (lf 101717107974297) (lf 860261) (lf 9664225296)) (node (lf 1237015) (lf 113812943986823) (lf 1657386792527724592) (lf 15704768618)) (node (lf 319523) (lf 44535523155985) (lf 139104664527069) (lf 14362820694)) (node (lf 11879686315) (lf 9150562459341049888920) (lf 3539287) (lf 133055940280416))) (node (node (lf 24740957888523) (lf 103366643826858) (lf 1044962122311188646) (lf 12215058456)) (node (lf 10330573028832560988180) (lf 14027399305) (lf 16443662547) (lf 14362632278)) (node (lf 1026919682631073954) (lf 8855446076609772716176) (lf 3514795) (lf 15033172035)) (node (lf 3288702993) (lf 1810525) (lf 3359079) (lf 138553901154406))) (node (node (lf 113811198697611) (lf 1135011022027194524) (lf 1925227) (lf 10940022812)) (node (lf 102814874558603) (lf 129207314800843) (lf 139104933028021) (lf 1425475)) (node (lf 3825606697) (lf 14832804051) (lf 3211559) (lf 123159127523406)) (node (lf 133603213631667) (lf 123709890977949) (lf 3441009) (lf 133603213631667)))) (node (node (node (lf 1543626759) (lf 12416639143) (lf 1585320401323098192) (lf 3375485)) (node (lf 10403111059) (lf 1876173) (lf 139104127639757) (lf 1425566)) (node (lf 10671579279) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 15033876576)) (node (lf 102816082649227) (lf 48934106505241) (lf 3440973) (lf 14630559834))) (node (node (lf 900812294652559497) (lf 136901614297241) (lf 1941733) (lf 119856431841296)) (node (lf 87421443301523) (lf 7896134315035445444742) (lf 132507057660081) (lf 16912728188)) (node (lf 1368227) (lf 62127843434513) (lf 139104597409980) (lf 1876154)) (node (lf 15906250925) (lf 1558296054712647706) (lf 3473755) (lf 15436914790))) (node (node (lf 1171471) (lf 1548349) (lf 66527500754985) (lf 113259898847256)) (node (lf 12416393365) (lf 1663051) (lf 1099011914909499570) (lf 1335397)) (node (lf 96218610196615) (lf 63227623530515) (lf 3522833) (lf 15435874371)) (node (lf 132503030849709) (lf 53332555816989) (lf 3506535) (lf 133057014022256))) (node (node (lf 113811198828687) (lf 1597507) (lf 1630361895557480490) (lf 10469531676)) (node (lf 102815008776331) (lf 8043708269824413548682) (lf 9298276040562678857908) (lf 14631157850)) (node (lf 89464347826477860678582280) (lf 14564368533) (lf 3162419) (lf 128656685744206)) (node (lf 1482805) (lf 121510733389981) (lf 3359091) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 139103322218653) (lf 3539315)) (node (lf 44533509398537) (lf 1630403) (lf 129207784521898) (lf 123155772080156)) (node (lf 8043492070650799079562) (lf 6241755211) (lf 1990887) (lf 15704899690)) (node (lf 11879653513) (lf 1540279456911474710) (lf 3375425) (lf 119861129461846))) (node (node (lf 10134610055) (lf 12282290327) (lf 1859683) (lf 3383707)) (node (lf 14161436819) (lf 56630151028807) (lf 9298240007368016167084) (lf 13825720398)) (node (lf 10671595665) (lf 1504245711217672206) (lf 16712016089) (lf 16107618416)) (node (lf 8633913991695816810658) (lf 123709622509769) (lf 3490127) (lf 133055537627226))) (node (node (lf 10403045515) (lf 1116994424628641944) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 100615985488019) (lf 5973352521) (lf 132506722107568) (lf 1523747)) (node (lf 1482915) (lf 132505178595529) (lf 3227907) (lf 16644522104)) (node (lf 96218744414351) (lf 120410684874907) (lf 3408225) (lf 16242221170))) (node (node (lf 87420906365063) (lf 68723570745373) (lf 136905372803303) (lf 128653061865496)) (node (lf 1270030489893355530) (lf 50033081278475) (lf 68727329415253) (lf 15704809578)) (node (lf 127005338427527) (lf 120410953375891) (lf 3244315) (lf 16107724912)) (node (lf 1080961228892078224) (lf 68725718605853) (lf 3441003) (lf 138555109113976)))) (node (node (node (lf 1204363) (lf 12685058197) (lf 9298154428528259072156) (lf 3424633)) (node (lf 14026940559) (lf 11953940565911115726914) (lf 68726792478765) (lf 128653330300956)) (node (lf 51129237069837) (lf 100344827939109294114947084) (lf 1892535) (lf 16912859260)) (node (lf 8560118009301034123400) (lf 14564384967) (lf 3547567) (lf 126458199326806))) (node (node (lf 13355901063) (lf 3825541145) (lf 8929260084949279064226) (lf 11678122000)) (node (lf 29139004497941) (lf 56630151012359) (lf 1974385) (lf 1294437)) (node (lf 15100797073) (lf 114363102445710) (lf 1711436585663037500) (lf 1523779)) (node (lf 4094009387) (lf 123709622493337) (lf 3424599) (lf 126458870415456))) (node (node (lf 13624369291) (lf 103916399583387) (lf 15638257831) (lf 10604445720)) (node (lf 118209782210711) (lf 15638012103) (lf 1666395641519816754) (lf 1597603)) (node (lf 1482925) (lf 132506252353741) (lf 3350935) (lf 14362894422)) (node (lf 96768768655502) (lf 120960977551514) (lf 3514795) (lf 131956831289446))) (node (node (lf 113811198713999) (lf 139100906021037) (lf 132506789159081) (lf 138548666662936)) (node (lf 120407194837147) (lf 120410416455883) (lf 139104664576213) (lf 16912769148)) (node (lf 1384489) (lf 8929188018558074372242) (lf 3195173) (lf 16913031292)) (node (lf 102816485367955) (lf 123709890978005) (lf 3285391) (lf 102816485367955)))) (node (node (node (lf 1597587) (lf 101717107957911) (lf 193520556802136) (lf 3539321)) (node (lf 3422740499) (lf 1679561) (lf 139104396091627) (lf 138548935098396)) (node (lf 14832345243) (lf 14832771277) (lf 66528306077785) (lf 13825917006)) (node (lf 129204361732267) (lf 53332287348809) (lf 3293509) (lf 136353804124246))) (node (node (lf 13745036271623) (lf 136901614297269) (lf 958565) (lf 13087408144)) (node (lf 47830433718291) (lf 118211393151111) (lf 1657386792259289136) (lf 16107421808)) (node (lf 352291) (lf 44535523123217) (lf 139104664395965) (lf 14631256154)) (node (lf 12684992683) (lf 9150593986187843141784) (lf 3359067) (lf 136354475212896))) (node (node (lf 24740957921293) (lf 103366643826842) (lf 1908841) (lf 12483493912)) (node (lf 10330573028832560988168) (lf 15638143177) (lf 16443662515) (lf 14630469667)) (node (lf 1368103) (lf 1728595) (lf 3547567) (lf 15033983072)) (node (lf 3288670225) (lf 53332555817045) (lf 3408231) (lf 131957099724906))) (node (node (lf 96217938911367) (lf 499769) (lf 1630362445917470794) (lf 11678220316)) (node (lf 120409073885339) (lf 120410416439435) (lf 139104664330421) (lf 1597614)) (node (lf 7046832169) (lf 16443416787) (lf 3309863) (lf 13825253454)) (node (lf 133603213598867) (lf 139103053766869) (lf 3457393) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 12416639127) (lf 15101305049) (lf 3391869)) (node (lf 12013723795) (lf 1876181) (lf 139104127639725) (lf 1491102)) (node (lf 10671546511) (lf 1695823) (lf 1693419987324829752) (lf 1491045)) (node (lf 129205167055019) (lf 66526426882073) (lf 3359055) (lf 15369715802))) (node (node (lf 1138699) (lf 136901614280857) (lf 2007269) (lf 15369109520)) (node (lf 100615582834835) (lf 8486430125394151096454) (lf 132506789224625) (lf 1425443)) (node (lf 1400995) (lf 62128917192721) (lf 139104597278908) (lf 15436562534)) (node (lf 15906349229) (lf 1558296054712582170) (lf 3490139) (lf 15704342629))) (node (node (lf 43431850270731) (lf 4094074909) (lf 66528037642313) (lf 117657945423896)) (node (lf 14564139161) (lf 50033081294923) (lf 2007157) (lf 1876131)) (node (lf 127005338443943) (lf 63228026216531) (lf 3277079) (lf 15436636262)) (node (lf 97318524493969) (lf 68725718605909) (lf 3211625) (lf 136355548954736))) (node (node (lf 7600842263877932630150) (lf 581699) (lf 130307900137643) (lf 13087506460)) (node (lf 120407194820747) (lf 8634004080183119200394) (lf 2040051) (lf 15033811040)) (node (lf 11879653543) (lf 16443482325) (lf 3195187) (lf 131955220676686)) (node (lf 3825639475) (lf 139103053766813) (lf 3391859) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11123f4c1d90c5d 0xa823f5c27f050a 0xccc19647ed85a2 0xcc4165832c8fdf) (w 0x1fce3f484b68fe3 0x161c2eac6270ba9 0x155e2ab858c8feb 0x17d22c6c6110c1d)) (q (w 0xa822fac60f0c22 0x18442e443ab8756 0x106c3fcc60f0fef 0x12da3fec51d0ff7) (w 0x116428c47ff83b2 0x200e2ea860c9003 0x5142cb85c30ae1 0x154c2ed4571851e))) (q (q (w 0xf22402c44b0bb7 0xa34240480785ea 0xc443f648098512 0x189c2f8480b865e) (w 0x15562aa8614901b 0x952407c19f03a1 0xcfc20d481183ea 0x202e40583309027)) (q (w 0x1a0a3f9c4590fe5 0x1e1c32f83dd024a 0x106c20c83990742 0x5040fb8018902b) (w 0x15f630c857c902f 0x12ca40cc0cf0245 0x122c22c851f0bea 0xafc1a182a09037)))) (q (q (q (w 0x6e429e481d8596 0x125c260481f836e 0x208e24b84809043 0x209630f86210b8d) (w 0x62326c12d0c99 0x1c5a413c74f0daa 0x62414c6f100fa 0x1bc438a86c500e2)) (q (w 0x20b62e785cc9057 0x169a2d2c5f90b49 0x189c2db45a78b9e 0x62418c5c5105f) (w 0x187236cc7530db2 0x1dbc00c4833905e 0x1d5c00c476f8dde 0x1b2400c46db8db6))) (q (q (w 0x100415046c98e62 0xe941d54757880a 0x1dd403e86fe874b 0x20d61a082a08757) (w 0xf2236fc6df0031 0x147241bc2890516 0x10fc29d45558aaa 0x18442d74839887a)) (q (w 0x20f631385aa9077 0x1b1400c483f8c1a 0x15542d946c58e2a 0x210641d85a28aab) (w 0x1caa1fdc3fb0541 0x210e38e87190732 0xe24422c83d0b89 0x188430f48478832))))) (q (q (q (q (w 0x212e03e81229093 0x552426c07d0399 0x55236ac78d0daa 0x742377c7cb0dde) (w 0x153c2b9478d844e 0x167c192454f828a 0x1f2e05083cc8ae7 0x1be2427c1010245)) (q (w 0x1b62428c07300e2 0x214e08080fd01f2 0x48a42ac19f0395 0x216607e885780e2) (w 0x12122b9c5590ae5 0x15cc2e2485b833e 0x21761f983cc8ae7 0x171442fc6270b3d))) (q (q (w 0x218e1a8875690c3 0x16b42dcc6210b71 0x1ada433c3bd10cb 0x218e35886bd10c6) (w 0x742434c2870581 0xb04028886b82ca 0x21b603a832f065a 0x21be3e8835f0f41)) (q (w 0x1c3a438c19d03a1 0x62439c67704c6 0x62360c6c10dee 0x1ad2369c74b0da6) (w 0x1ec243ac6b90852 0x6740e648778852 0x131a43dc07510f3 0x4f40b5481d903a)))) (q (q (q (w 0x130c169847282d7 0x7b412a487d898a 0xb4416b84c690ff 0x154e2a985f69103) (w 0x220e37d83990e19 0x1a1c3dc83e70f35 0x10f418c84ac8d0f 0x221631385e28f73)) (q (w 0x916123814b0489 0x17f2123c6110c01 0xc6425545fd8c4e 0x5340c684c70986) (w 0x5240a782428c03 0x22260f98256910f 0x147a445c5fd0be1 0x1544311488d8c1a))) (q (q (w 0x12aa2a8c60f0a62 0x82c12b460f887a 0x6dc0d4488f840a 0x150a448c25704b6) (w 0x142b685438c32 0x138c28e4893828a 0x225e27086ba912b 0x183244cc6210bfd)) (q (w 0x2276267889b8bfa 0x17fe2ff86210bad 0x1e5244bc8970d79 0x1ca244fc7190a16) (w 0x227e44f85110a12 0x11ea450c2cb10d1 0x21242f945e38bc6 0x178e2ac85e28be7)))))) (q (q (q (q (q (w 0x48a451c02f065d 0xcb23e5c0fb0f96 0x6aa450c3311142 0x7440e788a5836a) (w 0x4f409f81d0914f 0xf32453c8a71153 0xd1c15048ab8202 0x22be2708530915b)) (q (w 0x48a458c2f50901 0x10e421748b3816a 0x13c24348b58286 0xbd419848b7809a) (w 0x12402584869173 0x10743fc851e9177 0x22f622c851e883b 0x167a45fc4970905))) (q (q (w 0x67c0e6480d901a 0x230e19f84b69183 0x1c62462c4970a75 0x10ba463c5050a06) (w 0x10ba464c50109fe 0xfea465c50b0a1e 0xd9c1e943fb87ee 0x233e08183cc919b)) (q (w 0x732468c5f90bd1 0x732469c1b9037a 0x150446ac1b70376 0x5fc0e648d391a6) (w 0x5fc016816c91af 0x74246cc1cd03a2 0x1b0246dc8a7009a 0x179246ec0191152)))) (q (q (q (w 0x137c29e45e58c42 0xddc1b748df8912 0x238e1a3832e91c3 0xfea472c4bd0951) (w 0x4c21a4c1310692 0x122423b48e780da 0x23ae1bf854091d3 0x23b6144828b07a5)) (q (w 0x107619f84590839 0x1092477c4e10f09 0x23ce1f988f18696 0x23d603c807d0d81) (w 0x1b2247bc1d3039d 0x4fc44848f981f6 0x122c299489184b6 0x1e4016812291f7))) (q (q (w 0x23fe1e3812291fb 0x1762480c48b0969 0x11c19645d98c22 0x240e1f882a08c23) (w 0xcb2482c4290895 0xc4c1e6490780fa 0x242e20f83cc9213 0x11ca486c0fb0245)) (q (w 0x243e26084c50312 0x24461d183a70541 0x1472489c2cd0541 0x24441c9489b9136) (w 0x245e0a48248922b 0x245618983c31229 0x245648a811d0799 0x1472481c3ef1205))))) (q (q (q (q (w 0x246e2708919873e 0x74248ec457031d 0xd1441a491f8342 0x248603e8330906b) (w 0x62491c34b0655 0x14ca328c65b0ca2 0x16422acc5590c3a 0x150e14780050a86)) (q (w 0x2b401bc03b006e 0xee06a80d70162 0x13f629b821109f9 0x96a1a8c3510541) (w 0xdec29d459183ea 0x10b621c842c8cb7 0x17ea15ec2cd0579 0xfcc29f45fb8b9e))) (q (q (w 0x242648483d2924b 0x10be284850d085d 0x249e16f82e70a85 0xf341e4804f05fd) (w 0x12ae18d84aa9253 0x16da495c10104ad 0x10522acc3bb0ab2 0x24b619185b790c2)) (q (w 0x131a497c48b08ed 0x211420d446788ce 0xd642a149318712 0xd3c1a8493386c2) (w 0x13040de84aa86a3 0x17e42de4935898e 0x11f41dd85e98bd2 0x95249cc2e5126f)))) (q (q (q (w 0x147a49dc2090422 0x1fee22c83a10ff6 0x184246bc8d703a1 0x20c420b4611809e) (w 0x181249fc3bd127b 0x25062df84cd0b9e 0xc822fdc5fb0b99 0x105a4a1c41b10c2)) (q (w 0x105a2d7c5af0fee 0x170c2bb47f78742 0x140b981590a96 0x105a2bbc44b088a) (w 0x187e30f86210b8e 0xf7438782710ced 0x1664147462187b6 0x25161ea84168b33))) (q (q (w 0x116422288030a3d 0x25260398122928f 0x1a722d9c5cf0b65 0x17d4258494b825a) (w 0x1c1438484591002 0xcb4015832a929b 0x10624a7c34b0057 0xac16049518672)) (q (w 0xcfc20c42c18656 0x2556418841892a7 0x17dc2fc85cb0831 0x17e622c84448bef) (w 0x255e2e4883b070d 0xeea4acc2dd090d 0xbc4160493d927a 0x18ba4adc2a1106a))))))) (q (q (q (q (q (q (w 0x165c147495d825e 0x257e11986528b2f 0x14624b0c0d30175 0x5cc23249638ff2) (w 0x1062232c4450896 0x249a4b2c32310c2 0x116c00f836106b2 0x11142258321070a)) (q (w 0x189c2ee859f0b56 0x211c2e685c50b9e 0x106a1b0c2ab082a 0x173c2df44158ae6) (w 0x167e08283d28ae7 0x120c240805105f9 0x1a7408086f28b57 0x13bc200853a8b7f))) (q (q (w 0x1736155832089df 0x22d22e7c4570a31 0x50c2164627851a 0x7ee0a081fa885b) (w 0xdb20b4c13d02d1 0x10fc27d436d8516 0x10c60a1843089f7 0xaea161c2870585)) (q (w 0x5040fc42bb850e 0x69609f81a483f3 0x6aa0d3c13f034d 0x4fc0d441ab827e) (w 0xbf614482fc8353 0xdba1b5c28b06d5 0x4f40b6436f8516 0xafe14382be82db)))) (q (q (q (w 0x6b227cc43f09f1 0xa2418041ad827e 0x12a621e84a88603 0xc0a17fc28905fd) (w 0x10ec23843038512 0x12b621e84ac88e3 0x11ca253c43d094d 0x1cc47a44738876)) (q (w 0x22d614588e0908f 0x2292464c1431191 0x50c46548a5827e 0xaf614382bc9197) (w 0x10ba27ec37f09f9 0x10d4231442f8286 0x13ae21b84ea88c7 0x7aa176c28105d9))) (q (q (w 0x4d40ac41398272 0x64e09b819282b3 0x23920f5c13b0855 0x1c448f442b887a) (w 0x218e352886291c3 0x21b2454c8a911b1 0xa04493486d8026 0x2396141893291b3)) (q (w 0xd8240ec2871039 0x152c00243618732 0x15362a680048a97 0x122a2c5450009) (w 0x152400245478a8e 0x15262b68144800b 0x5f20a2c56f0289 0x164c147417d8af2))))) (q (q (q (q (w 0xa3e2ca828e8adb 0x1572187c59d061d 0x163c2b2455d8b1e 0x15ae2c7856a8acb) (w 0x15ea0bec58f02f9 0x186c2bf456f8c32 0x151630d85448af3 0x15b20a2c61b0289)) (q (w 0x182c2a3456d8c36 0x162f780048a8f 0x152a147c5ef051d 0x170c2cb454b8b86) (w 0x15862c285608af7 0x622a6c5850a99 0x51c00c413d827a 0x50e0a18018828f))) (q (q (w 0x62099c1330031 0x50400c413f827e 0x15fe36680188283 0x622c2c6dd0031) (w 0x1b8c00c458f8d36 0x165637580188b27 0x622cbc6e90031 0x1bb400c459d8cea)) (q (w 0x17be37380188b87 0x55200cc62d0031 0x440aa400b8016 0x5600a81548023) (w 0x7aa0aac6cf02a9 0x1b7a0f5c433050a 0x10e4218460b8eb6 0x186614688c88863)))) (q (q (q (w 0x13f230dc28d1195 0xa3421744fd887e 0x50e1468142885f 0x15fa099c6cb0265) (w 0x1d642c2427d84fa 0x5563ad81548aff 0x163a215c3190855 0x1d7c2c945858d4a)) (q (w 0x164e3b485948b1f 0x16722cac7670b2d 0x1db42e145978cfe 0x170e3b185ee8b3b) (w 0x21b200cc6370031 0xa2448a45ef800e 0x173617285cc8c5b 0x131a31bc5b90b41))) (q (q (w 0x183c0de814908e6 0x50233fc90f0ceb 0x131234dc0110016 0xb1c2b846a58636) (w 0x116c22e8570858f 0x1b3602681a88d97 0xb02367c83f070d 0x163428f42ef85de)) (q (w 0x1b7e42083268dbb 0xf02371c50b0de1 0x12c18046e790ca 0x1a72374c32f0656) (w 0x6f430746eb825e 0x12a2376c4c1098e 0x95a3acc53f037e 0x31c0a1486d81da)))))) (q (q (q (q (q (w 0x2841b648c98196 0x23d602481a89197 0x245625a85f30a5d 0x247e12c8611102d) (w 0x4400a800b0d81 0x24ce0048108924f 0xc924b3c3570799 0xeea157c061055e)) (q (w 0x257c28d49698c6e 0x14c4311858d1296 0x116438784e110e6 0x1c2c20183d50e12) (w 0x1c0c15084010dc6 0xef2201c7050dee 0xe7c1c246239066 0x4b437c86530556))) (q (q (w 0xeec16e869d0582 0x1c2c37b86fb06be 0x1bc24afc7050dc6 0x20bc4af896b8a22) (w 0x1224296861d107a 0xfbc37e83d5121e 0x1c3c371870b09c2 0x1bdc38182a10802)) (q (w 0x100e38684210806 0x100e201850f0de1 0x100c4afc5050de1 0x122c17285588807) (w 0xeec2b985dc92db 0x25be17282ab088a 0x1c4b8c869065d 0x25d618089738096)))) (q (q (q (w 0x4a434e49778582 0x32c06386c092f3 0x25f61bb853e92f7 0x120424381b90959) (w 0x147c2fa87f292ff 0x116434e8233025e 0x194c38286fb073e 0x1bc44a5850f0a22)) (q (w 0x1c3420184250666 0x122c4a647f38e12 0xa409e498189c2 0x15462a8851c9307) (w 0x261627083e704c6 0x261e2ab825d04f5 0x147c38786170a7e 0x4bc22c89850fd2))) (q (q (w 0x143c34e87050466 0x194c4bc86770de2 0x1fcc1ca83af06f6 0x1bdc38182a10e12) (w 0x1b8c385870d0806 0x4a44c28676875f 0x194c1cf869d0466 0x21041c246179296)) (q (w 0x1c1c24b85aa8fe7 0xe142d885a50b9a 0x143c30d87050556 0x185c38784250666) (w 0x1bc44a58653073e 0x1be41dc87030dee 0x118a2d5c35f11e2 0x1bea231c1450bbe))))) (q (q (q (q (w 0x100c2d585df92d6 0x16c22d5c6e30e16 0xe1423b896b91a2 0xd7c17282ab0852) (w 0x1c03989709313 0x262437c82c10602 0x125c383850f0e0a 0x1c3c29d869d0912)) (q (w 0x1c2c20186f10c2e 0xdec1ca83b90dc6 0x16ac1d186fb0846 0xebc37b87030542) (w 0x260438443a38e1a 0xf34080869c875f 0x1c1c24488b08b57 0x143c30d83af129a))) (q (q (w 0xccc378870309c2 0xebe4a58653073e 0x40425482f5079d 0x249429d869d037e) (w 0x16ac1bb83af0e1e 0x10941a985110df6 0x1c2c37986f10dd6 0x1bdc38182a10dc6)) (q (w 0x16fc1e643af8806 0xa841d7861786e6 0x1c3420186f70e06 0xf3a1d7c3a30dfa) (w 0xb7434e86e38202 0xe142d885a50642 0xe7c15585ab06ae 0xccc32985110df6)))) (q (q (q (w 0x109437c86f31296 0x1bc4287870511e2 0x1c0c15083af0c2e 0x1bf438684030dee) (w 0xac36043a38746 0x1c3a1d7c3c70c22 0x124c2b843c789c2 0x257c1d14403892a)) (q (w 0x124e3ac853a8747 0x25fa24ac4f30a75 0xaac222457185ea 0x185e10885408b57) (w 0x16ea108c21109f5 0x25041dd4759848e 0x14ec10885409163 0x250618984808423))) (q (q (w 0x249a4a6c82d0835 0x102c15049278e06 0xde432d44098812 0x122c296440b8422) (w 0x25c6286890e8cb7 0x13024bfc2e50e0d 0x130a4c0c2cf0596 0xc82169c4c505a6)) (q (w 0xbfa183c30b060e 0xbcc240498b862a 0x10c17642f38932 0x106a176c3250642) (w 0x187c298498d8672 0x196e270865a931f 0x264608282fb079d 0x6a2104c20909f5)))))))) (q (q (q (q (q (q (q (w 0xbfa4c9c25b04de 0x255c20b499580a2 0x265e10381f892af 0xdba4ccc25b04b2) (w 0xe124cdc3cf014a 0x1284108499d8556 0x268617f83ce933f 0x24a41b7800f014a)) (q (w 0x268e19e87fe9253 0x96a4d2c26f124d 0x265608083cf132a 0xa82304c54f0c11) (w 0x1fb21fcc3fd07f2 0xf221fec379062e 0x9bc2a047ed9336 0x9ac29f499b893e))) (q (q (w 0x28c0fc49a789ea 0x64a4d4c25504b2 0xe8a0c9c5490ade 0xefa2b7c2990536) (w 0x131a418c4171062 0xd7c4ce49ab8666 0x26be0df853e935b 0x17aa4d8c4890a79)) (q (w 0x25342f549b3905a 0x26d618b82a0929b 0x14f24dbc10104b1 0x82c4d249b98946) (w 0xcac16682c0934b 0x26f618a853a9377 0x12561fd84950541 0x1276150849d0421)))) (q (q (q (w 0x201c1e780a5075d 0x20f41c243af85ea 0x1fe63fc8416900f 0xcb24dfc2dd0659) (w 0x40c1e949c185f2 0xc5426049c386d2 0xd0e1a188ac938b 0xa841a3846b0dd9)) (q (w 0xa5c14d83b0915b 0x19d618a8674938f 0x243a4e2c9c50dd9 0x7dc12d46758cea) (w 0x272e3fc851e9393 0xf324e6c5810271 0x258c20d49cf86ca 0x27462d9860492c7))) (q (q (w 0x5a24cfc29b133d 0xa6c254416982fe 0x204c2fd84b693a7 0xad419745fb867e) (w 0x275e1af838693ab 0xe2a4ecc35f0709 0x12724edc3bb10ca 0x137c492449d8eae)) (q (w 0xb944b485cc93bb 0x2786278853c93bf 0x17aa4f1c4b90a75 0x29c1b749e58b4e) (w 0x27a61f6898e93cf 0x1334267835d0271 0x15242e9857d03d6 0x15420f5c4030a9e))))) (q (q (q (q (w 0x117c0f5435d89c2 0x2004133826508c2 0x14c432d852d0a32 0x21242e285fd09c2) (w 0x7ae2e4858d0b8e 0x1bea132c50b0e15 0x9c433c42678736 0x100e1ed83dd0e5a)) (q (w 0x117e33c81270c61 0x1b12230c19d04b1 0x8cc395454f81d2 0x196e0cf825a8ba7) (w 0x96a2a7c0eb0a9d 0x49c33c48018346 0x1c624f5c63107ba 0x2f406486550736))) (q (q (w 0x27be08083d293db 0xe1438883570d3e 0x213c34f49f1907a 0x96a4fac71113e7) (w 0x27ca4fbc259040e 0x2a4f9c19f1152 0x96412d88d5040e 0x27e60e681d102fe)) (q (w 0x1c8400a80110d89 0x27f619d863093f7 0x5a601481c502d1 0x27ea0e2c3dd127d) (w 0x113c0e549ff8016 0x19e407983d0889f 0x3ce1ed83ed0e36 0x121a1e8c19f04b1)))) (q (q (q (w 0x1d41984a018c4e 0xdb61b9836c9407 0x281646b816d03a1 0x219e4ec835f10cd) (w 0x281e1e780a50791 0x28261bc83730799 0xc9a505c07d065d 0x27d44f8805d05ba)) (q (w 0xe541558389016a 0xbc43449f190be 0x282c4fa82cd141b 0x1a7c37887171052) (w 0xd5c4a283cc941f 0xe544f883850b8a 0xaac388869f0202 0xf3c20f871c93e3))) (q (q (w 0xc9431882dd0676 0x48c02e806b064e 0x1cac119803a9423 0x19e427f833500be) (w 0xc8419386550c62 0x36c097812906de 0xf341e780a105ba 0x1c7c3618713083e)) (q (w 0x16d42b28a09072a 0x16c42d28a11016a 0x1bc434f87110202 0x271c4f989949427) (w 0xc9c27f84db00ba 0xf3c05082dd06de 0x284418f8a09079a 0x16942e289450202)))))) (q (q (q (q (q (w 0x1c744f885b1107a 0x1a7c38886f1072a 0x251615583830882 0x284c1c283571215) (w 0x4041ca82ab128a 0x242e1c1869f0e22 0x27d440582d11419 0x242c38b8829141e)) (q (w 0x282439087150706 0x110434f87110202 0xbfc08c83d09217 0x1f403580710262) (w 0xf4c091862d074a 0xe441c78909079a 0x521c6c101071a 0x9ac0e381c3031e))) (q (q (w 0x29c12b825b04de 0xb741e783d30822 0x106c2e2885f0646 0xb5c16c812501be) (w 0xec44e383b30676 0x28241ca87210e3a 0x1ac318805d0202 0x29c32d82fe81bf)) (q (w 0xed41e683cf052e 0x20ac06f812d083e 0x1f4414807100ee 0x37e0808a090246) (w 0x24241e9819f05fd 0x20ac04f80a104b6 0x40403e807100ee 0xf343e5836e85b3)))) (q (q (q (w 0xb6406d83b3083e 0x1c8c283850101be 0x28241c687191216 0x1c4439087150202) (w 0x232a06fc69f0de2 0x9ac4fd42d986e6 0x261422a872d02be 0x1c5428387290862)) (q (w 0xe2426f8554871b 0x10b428982ab09ba 0x1c5c1c683a58e46 0xb5c16686791416) (w 0xed411981290846 0xe5438a872b0766 0x1c6438d869f0e22 0x195406f82d9016a))) (q (q (w 0x104637888d501b6 0x241c40582d110d1 0x11f416e82e50e2e 0x10a41c385b111a2) (w 0x1404394872306be 0x1c8438a841109fe 0x1c6c34f86f1072a 0x1c9405a871901be)) (q (w 0x100c49c87168823 0x1c741af84291242 0xeb4394872310d2 0xa6438c84ff0a02) (w 0x10b426e8512875b 0xd7c367851e8aab 0x141c1c6872908ae 0x19e419682bd0aaa))))) (q (q (q (q (w 0xedc11981290846 0xdec18083ad0e56 0x1c9420882990536 0x96c46a8191033e) (w 0x24007809f04ae 0x1bc438883950e2a 0xb6405a87190e36 0x1a7c06d865501be)) (q (w 0x104641e888c875b 0xd7c22a838708ae 0x1c5428387290862 0x7c40f0800a8c5b) (w 0x97422c82570e4e 0x155c306827b0a3e 0x1c4439085b5107a 0xc02367c1d30de2))) (q (q (w 0x282c198880b8622 0x26b44b5847c911b 0x140439487230852 0x232e172839509fe) (w 0x144c15586cf0711 0x1cac119862d0e46 0x1c9444687171196 0x73c0c88195033e)) (q (w 0x1c016802f13f2 0x36c32a83ad01a2 0x1bc438883950e42 0x1c6406f871b0d3e) (w 0x18b41d240db816a 0x1c5c465872b0466 0x9440cf8725111a 0xbc32a81d10322)))) (q (q (q (w 0x27436280c1005a 0xe5438a80db01fa 0x1c6c34f86f10e22 0x37c16c80b50e32) (w 0x1c9a06dc69f023e 0xb6624484570986 0x9ec23d851f03b2 0x155c2f2858d04ba)) (q (w 0x16a42d085a304ae 0xc9c318881701f2 0x1ac03b882b0386 0x1a7c1ca871500ba) (w 0x64406f871b05ca 0x8cc3788711033a 0xcd402f88e4874b 0x18c42e68327070a))) (q (q (w 0x4bc162885f107a 0x14741d983b50c1a 0x155400d84df06f6 0x3e4128836d0d8a) (w 0x195411983a50246 0xe5438f86c30e2a 0x67417280db0d3e 0x144c39586f10e22)) (q (w 0x1c6c39281911196 0x1c6439182ab01be 0xeb619d8942874b 0x4ac09686310e3a) (w 0xaac1d283b3872a 0xb9438c869f0e46 0xe9639280df0e36 0x1c7433c83dd1279))))))) (q (q (q (q (q (q (w 0x1472316c12d024a 0x1634396847b11be 0x16f42dd898511a2 0x3b412783c10cf2) (w 0x1a7c388839501c2 0x1b3e0c880df0e36 0x261440bc53f0e59 0x4a405486790496)) (q (w 0xde41be837b06e6 0x115416b83b5076e 0x1dc41581c7057a 0x195411986cf0246) (w 0x1ca4218835f0c5a 0x232c39583a50a0e 0x1c441ca87150322 0x36c38c869f0de2))) (q (q (w 0x37c38d871705ca 0x62422742d78e4a 0x1cb41378015071a 0x1cac2898233130a) (w 0x26b21b9c7290e42 0xd721bec2ab0dbe 0x464396871d01e6 0x8cc33c82710252)) (q (w 0x1c8c280872b06e6 0xd7c316865506fa 0x1ca405381ef04ba 0x3e44e4825b04b2) (w 0x1dc4158303057a 0x1c441ca805d00e2 0xb9438c869f0de2 0x1c9406f871b0e2e)))) (q (q (q (w 0x1b9c4d640f385ae 0x21941c242bd86be 0x7c412a43738782 0x1cb4469800b04d6) (w 0xe3639083d507ce 0x98422e860909d5 0x112428e826304be 0x155c2ed858d04f6)) (q (w 0xefc2e085bd0b76 0x8cc1b98359071a 0xaf439484ff0e56 0x1c8c15583b30caa) (w 0x5fc33c86c502ce 0x3b407c81d302ae 0x7340e880e101fa 0xb9416b80f30246))) (q (q (w 0xe5438f86c30e2e 0x1c6c34f86f10e22 0x1c9406d871901be 0xed409683b081e7) (w 0xb5e27f84dd06f6 0x148c1ea83e7102d 0xb5c394851310ce 0x10b40e88251049e)) (q (w 0xa8c16682b90062 0x223433c836d0d8a 0x38407e80ed01f2 0x1c54079807d0246) (w 0x1a7c3788711072a 0x36c38c80df0e36 0x24425e835481e7 0x120c16883110846))))) (q (q (q (q (w 0xc43138a0b0662 0x3f407c86c502ce 0x1f409188c103a2 0x256415e42d1833e) (w 0x3840b387230c4e 0x1c8403b89f903a2 0x1b1216bc4c9033e 0xdf21aac0fd01f2)) (q (w 0xe54391862712b2 0xc5417e43598992 0x1c721b6c4870906 0x1954409837b825a) (w 0x9ec0f082330e4e 0x6ec2ab882d13f6 0x72c303860503a6 0xdb4213845109a6))) (q (q (w 0x18c41ac85010e56 0x20ac0f481ef04ba 0x96402e806b00e2 0xb5c1aa812304b6) (w 0x13241af82d10e2e 0x37c38d869f072a 0x3cc0cf80db0e32 0x216a16bc7110de2)) (q (w 0x14cc1df848905ba 0x175c39685731092 0x112c1c6826b0bba 0x23540ab817f0016) (w 0x19e403b88c103a2 0x97407080ed06aa 0x109c26c825504b6 0x141c391819f0e42)))) (q (q (q (w 0x1c4027812286b3 0xd641d2c48706da 0x67c38d87170556 0x106a1acc5070e46) (w 0xefc38e882f0b8a 0xe34199842305ba 0xc433c8a0b0662 0x74446b80e101da)) (q (w 0xd6403e8a050246 0x67c16b87290a0e 0xe5438c80db01e6 0x1c6c34f86f10e22) (w 0xb441d240db81be 0xe9c4b840f3833e 0x122438e87270846 0x111c23b841708b2))) (q (q (w 0x20bc2ed88d10b8a 0xe5439083bf0b7a 0x227c21485030e56 0xb4628687230706) (w 0x2444097899f03cd 0xf74396871d11a6 0xb9416883d507ce 0x55c44686790e2e)) (q (w 0x38407e80ed02fe 0x1c5409181cd03a2 0x1c941c785030e36 0x1c84217839101e6) (w 0x1fd4223417f8a12 0x8cc22c81d904f6 0xea426386550e4e 0x10a4281872b0846)))))) (q (q (q (q (q (w 0x1c8421780f30e4a 0x1c8c1c1889f0a12 0x9741c8806b0c62 0x5a40ab835504b2) (w 0x5fc03b816d0306 0x1a7c378871101be 0x24b20b4c0db0a1a 0xb461ca833b0806)) (q (w 0x161c205888511d1 0x74c0dd827b04ea 0x5a432a81cb0466 0x1c741d4841f0252) (w 0x9640f7825d05a2 0xb94318835504b6 0x20a403580771056 0x1cac38d817f00ba))) (q (q (w 0x3cc39284290a06 0x1424390842f0722 0x1c44378869f01be 0x14343918383113e) (w 0x116436e416981b6 0x128423e87270bce 0x261418e82e50e5a 0x19e402c87170606)) (q (w 0x107c094812f1416 0xe3c38d83950846 0xe4407987250852 0x1a7c06f8509085e) (w 0x14343918383113e 0x5a40ca819d0322 0x1c5448887110de2 0xea432a82330e42)))) (q (q (q (w 0x16606d85030e56 0x18c423e833b1299 0xe54414806b05ca 0x11f42f483be82ff) (w 0x1c5c33c82e507ba 0x48c44680e101da 0x67402c871d02fe 0x1c9421481690322)) (q (w 0xe3c44f872301e6 0x1424286842f0722 0x37c38d80db0706 0x1c8438886f10d3e) (w 0x36e39089fe80b3 0x244a06fc1f704ad 0x3ce196832f0626 0x5a6280850d1085))) (q (q (w 0xe841cd88c70e55 0x1be03781ce82ff 0xb3c160850308e5 0x114c0b642d1889a) (w 0x147c401844885af 0x72a181c23308b2 0x28c12a415f82be 0x6ec262431d84b2)) (q (w 0x20a403589fc86b3 0x1864241438d8de2 0xe460db81bf110e 0xdde26a837709f5) (w 0xf321cac18b0079 0x122423c43a587f6 0x112c2ff84cc874f 0x5240ee887c8753))))) (q (q (q (q (w 0xece064890c8763 0xede0dd820704e9 0x744224c22104b5 0x135604f8140889f) (w 0xf4c1e783751369 0x202c19744eb8596 0x14ce0ce89988a47 0x17fe09f813d03a1)) (q (w 0x182614382891241 0xcb2316c2a30895 0x12b2275c33109d6 0x13143a146cf837e) (w 0x3ec05081228dbb 0x32c06388268dbf 0x200e4c982568dcf 0x167c1b78375079d))) (q (q (w 0x1c00780d08b3f 0x202e1ba836e81a3 0xcba40bc2b511c5 0x216e1a386ed059e) (w 0xa641fb897d0749 0xd1c43443f791da 0x13841d08550910f 0x129625285409197)) (q (w 0x21a246fc42908f1 0x122c29748e3859e 0x242e28287a891d3 0x224a486c2cd10d1) (w 0x442029c05300ae 0x130202bc0e3015a 0xc54243489388d6 0xaac19249118906)))) (q (q (q (w 0x24b619c86389227 0x103a4a2c33d096d 0x9624a6c425022e 0x1b3e48884830d9e) (w 0x25561ee8955077d 0x164a4acc2650de1 0x25c63e380110016 0x1cf4008800b0d91)) (q (w 0x264e262872692fb 0xc8a4cac333067a 0x26661df86378c6e 0x1b76199833d0db9) (w 0x2c09f813d0395 0x24fa4dac1550022 0xc742c249c78732 0x7340e58029008e))) (q (q (w 0x260a4f8c19504b2 0x260e0e681cb008e 0x25f24f9c35f127d 0x150439649f5802a) (w 0x260a4fcc3d507ce 0x544da49fb863a 0x27ee4fd8258936b 0x442c249fd832a)) (q (w 0x1ac400a86b10016 0x14f41bf84fa93ff 0x952506c5411413 0x6d40dd8a0f8432) (w 0x72a508c9ff0d42 0x27fc0ca8a11043a 0x227428d4a118d42 0x8d4508869c913b))))))))) (q (q (q (q (q (q (q (q (w 0x260a508c69f0472 0xc643074a1383ba 0x48a18cc4c3098e 0x255250ac0bd01f2) (w 0xea250bc2e50676 0x14721d4c2ab06be 0xb944b247f98ff2 0x186c1b649658676)) (q (w 0x14f427681f89433 0x82c12a44ed84aa 0x6140c081ca9437 0x127c504899a943b) (w 0xf742fb449f84de 0x271e1af89c69413 0x20a2402c8050b79 0xbfa4b2c05d12ca))) (q (q (w 0x287e1e9890900fa 0x14ea475c8eb09f5 0x65c45349af935e 0x1fcc1924a2183a2) (w 0x1ccc1cc82ab0676 0x1cd439f86330e72 0x10743e147f38e8e 0xe6441c84c307aa)) (q (w 0x1f2431f87ad0f7a 0x1b5413a843b087a 0x96c0ca81c3002a 0x144403e87f31112) (w 0x18fe091805d0a1e 0x249c44481b704b5 0x2a41ab863f0de6 0x494095812d01ba)))) (q (q (q (w 0x8d4508822b0432 0x201a06ec239047a 0x128c1d8463f8556 0x201e19d84148fe7) (w 0x962511c0770245 0x163a512c19511aa 0xc941558a278a1e 0xe6420d85c510be)) (q (w 0x4b441386db0676 0x1b4c2ce80190a22 0x1dc038806b108e 0x8f4508812300ba) (w 0xaac20a4a2981ba 0x1c1428886fb1106 0x1bfc19d805d0a1e 0x8f4095812d0c5e))) (q (q (w 0x37450888470df2 0x37650881231452 0x36c31381d302bd 0x9741c8836d04f6) (w 0x155c12c89c9111e 0x106439285d1033e 0x8ac1dc83dd12ca 0xe3403887210e22)) (q (w 0x1bc403b882b00fa 0x63422a415f9422 0xaac21880db0e46 0x1c640cf8195038e) (w 0x270c053836704b6 0xc8c15182dd07a6 0x223c02e8715064a 0x65412080da8723))))) (q (q (q (q (w 0x29c1b3825b1086 0x106420d83d5079a 0x223c1c8885f0b8a 0x18c4415815f0e36) (w 0x1dc414838d0cf2 0x104c09181250256 0x37438886f11422 0x36450880dd06f6)) (q (w 0x57e1028a1a81bb 0x15544218357127d 0x61406d820d047e 0xc415c82b7039e) (w 0x1c9450b8717111a 0x3840cf8251032a 0x18c403b80fd0e2a 0x4b438e83dd0256))) (q (q (w 0x3b433c83550de2 0x284438881010e36 0x57c388423f81ba 0x6040e44241847e) (w 0x13b4396437b830a 0x12d412e82630912 0x172c2ab855304f6 0x76419f84190ba2)) (q (w 0x36c1218a130e4e 0xf7411f824106f6 0x4ac09686310e3a 0x3b403b871b0cf2) (w 0x1c541aa810101f2 0x284411586f10e22 0x23ac27c423f81ba 0xcec19f877e8483)))) (q (q (q (w 0xf6c1ee86968487 0xe460b181d086f7 0x285c39b44ed847e 0x1d0439986330cf6) (w 0x38407e80ff09f3 0x3e407d84f88d2f 0x285c42944f981c2 0x170c36985970d92)) (q (w 0x38434b84f90032 0x3f407c86da89f3 0x17dc25b46978e72 0x1cdc22c833f07ba) (w 0x1d0c39f86330cf6 0x3e407480fb0e8e 0x19ec50487368bef 0xcfc07580ff096e))) (q (q (w 0x1cfc31986c908b2 0x9542fb87470e86 0x8540b2812d0d2e 0x23540e981dd03b6) (w 0x37427681cd03a2 0x474508823f047a 0x99225bca1101ba 0x1bf428886fb06be)) (q (w 0x13b606e823f0b7e 0x24fc2fbc5111105 0x4b437f83dd09da 0x1bcc37e80ed0cee) (w 0x37407084b70b7e 0x12de508823f047a 0x23ae07c873d0029 0x1e7c3e383dd138d)))))) (q (q (q (q (q (w 0x4b43e4868b0f5a 0xf02345c00b0a16 0x9ec1728587105e 0x74c369836d0b86) (w 0x26d41af825d00fa 0x142c2c9825503a2 0x5040a1813d10a6 0x144436a868b0c16)) (q (w 0x25f407e810101da 0x12dc0aa892711d6 0x8d406e80e10456 0x284411f8239047a) (w 0x404076868a896f 0x23ac36a813f12fa 0x182e02680e102aa 0x1bfc1ee8883127d))) (q (q (w 0x1bf4070812d09da 0x65407686770202 0x8f411c84b70c16 0x284406e823f046a) (w 0x58c03b88da89db 0x182c27686f3032e 0x8fc11a823d0472 0x13b625b8a1101ba)) (q (w 0x182c379821d1441 0x8fc11a823d0472 0x37450884b7009a 0x26641f387488d17) (w 0x142c12086dd103e 0x1f4319873305ca 0x1cdc345805d00d6 0x3a407d87410cf6)))) (q (q (q (w 0x38437986c9032e 0x6e40da81b7009a 0x8d411e82390c16 0x12dc50880dd047e) (w 0x654360419789da 0x182c276819701f2 0x8e411e82351422 0x37425b804d047e)) (q (w 0x106a06ec23f0a22 0x131a0cbc813125a 0xcfc3fd423586a2 0x1c1437f8709047b) (w 0x8fe38686530c5e 0x12de39c83dd0cf5 0xc82276c4970985 0xb94191460b85ca))) (q (q (w 0x1ac03880188d17 0x140c12246dd80ee 0x71c12d424581ba 0x24b64d9847c91d7) (w 0x25961e9890905fd 0xeca4bec0cd1445 0x25f409f8367143e 0x67c0ce810111da)) (q (w 0x25f628883548767 0xc9a122c5110489 0xfb43d5496992d2 0x1e021bdc37b0d0a) (w 0x138432348ef91de 0x16bc4eb49998c96 0x26ce18d84a88b5f 0x201a4e1c181039d))))) (q (q (q (q (w 0x67c1b64a098556 0x2846283855486db 0x103e14b8299081d 0x10b21bdc37b0d0d) (w 0xc7426e819f0a0e 0x10b600b80df014a 0x1a1e29e89b30a7d 0x67c18c49b3841a)) (q (w 0x1a40e44a138396 0x1ad250dc1df02ba 0xb40e74a1f890a 0x7744ff4a29804e) (w 0xfec2064a2b83c2 0xdfc20483170eae 0x6fc0de89f086ff 0x27c6358861a881b))) (q (q (w 0x5d4101830b058d 0x14bc29684b10366 0x61426141758966 0x80e22c84b28367) (w 0xb1e1c288410641 0x7fe0ff80970271 0xc2e24b86171189 0xdfe29e837f0a81)) (q (w 0x12c627a826b0a79 0x1a9a296c5050d3d 0xd44212452f9312 0x41c21681a886a3) (w 0x7c412a8257009a 0x142c43a86b2885b 0x171444284790a1e 0x1ad41ea839f082e)))) (q (q (q (w 0x1ba429786b28c2f 0x1ae443382a30a1e 0x218c20386ab085a 0x38430b86ad124a) (w 0x7b412a82570322 0x125c25086b50d3e 0x14fc29e83d50912 0x1aa41cf86a104d6)) (q (w 0x14b435d84af0a56 0xb941df44078c9e 0x101c288869e885b 0x14be07b83cc880f) (w 0xcb22a4c57d0a91 0xd7c4ed457d85ea 0x218e44186fe8c2f 0x220e3a3839f0cad))) (q (q (w 0x1444386839f0df5 0x28b637886530a0a 0x28be395839f0ca9 0xd4e03e806b06a5) (w 0x28c6328839f0b39 0x1dc06581630065 0xe641cf86629467 0x19b41cd87b68cc7)) (q (w 0xe8432f46638cc6 0x122c48a465f8f12 0x3ec07f813c8cdb 0x198c32f8796946b) (w 0x198e28888268cbf 0x27fa51bc0490395 0x28dc0e74a3982b6 0x275c4e884d2946f))))))) (q (q (q (q (q (q (w 0x60c0e749d186be 0x3e433141838312 0x216a51dc81901fa 0xc043f8485b852e) (w 0x23ac0914a3d852e 0x21e2475c0c703e6 0xaac498487980e2 0x10a440283c0947f)) (q (w 0xdb43b1480585ca 0x163c1af82ab100a 0xd5428581650ed2 0x50c41386090e96) (w 0x214c07c897d027a 0x55c070810101fa 0x182436941438246 0x67426a413d827a))) (q (q (w 0x84a4bec25704b2 0x3043624a4189be 0xa3421840bd817a 0x10c621c8618851b) (w 0x10ba30cc4390c35 0x6f4215442f8872 0x186e414869e8857 0x1b9a255c43d0955)) (q (w 0xc416b46e7819e 0x5a6287816885af 0x27b205ec0c30179 0x5434d49ed818e) (w 0x224e1a388928d37 0xb423f9c1510fe5 0x53c24f42d1850e 0x3ce1bc80f2893f)))) (q (q (q (w 0xbba1bcc29f07ed 0x10d436542ef852e 0x10d641b892887ef 0x1204241805105f9) (w 0x1a6e0aa869a8d97 0xec2079c3fd01e5 0x3c29943b182a2 0x14ce03e888c87fb)) (q (w 0x114622884d90c4d 0xc02104c4d70411 0x27d226bc04f078a 0xfcc50348378e7a) (w 0x24a61af81c4911b 0x18603082ad0649 0x24ca459c05d1165 0xa5c3074933800e))) (q (q (w 0x290e172837c93eb 0x24824e3c3db138d 0x130a443c907110e 0x1f52522c43b087a) (w 0x5aa523c7850556 0x1ab20b5c14b0a1e 0x56c43e46ad8836 0x27d42394a4982ca)) (q (w 0x292e05a893093eb 0x29362998a3d10d1 0x260a527c0511141 0x28243244a51809a) (w 0x116420883889413 0xce451f44118556 0x1f5422c87e694a7 0x295e27089e894ab))))) (q (q (q (q (w 0x120c24080510349 0x29662ba8158834b 0x1c3252dc079102d 0xf744184a5d8a0a) (w 0x31c06585fe9063 0x298617a88a694bf 0x1612531c35f06e5 0x228a532c07b00ea)) (q (w 0x143c35948a380f6 0x12b2534c2ab14cf 0x1f8a256c4831222 0x8a2535c7d108b2) (w 0x1672536c1630196 0x1f240058011002a 0x1c17c88a094df 0x29ce151893094e3))) (q (q (w 0x29d63ca84e10f31 0x1e3253bc2e508f9 0x29e652f878d80a2 0x248a53dc5111141) (w 0xc4433a42d185a2 0x164c4e3876e94fb 0x13141948480938f 0x1b36366825694ff)) (q (w 0x2a061af85110df5 0x218a541c35f0999 0x26e2542ca2d1296 0xc92120c4a30482) (w 0x67c24149b9901a 0x2a260f6869a950f 0x2a2e323833d0f01 0x2a363f084e10fb9)))) (q (q (q (w 0x1164267888b0965 0x6bc0c944b38852 0x1ca4270872a8327 0x222e44b86b8835f) (w 0x84c0ce809b020d 0x1c62083c25504ae 0x21d42d54213945e 0x7e22d5c6a90d66)) (q (w 0x28be12a831d09fe 0x26ee4dd82870655 0x14a547c4590a35 0x44c08880ad015e) (w 0x142c282888a80a7 0x23ec2f989008223 0x17ce0f181cc8227 0x222e13481ed04a5))) (q (q (w 0x8a40e781df1511 0x1a6062816300d2 0x1612548c1eb082d 0x27c42414a9382c6) (w 0x1036350819f081a 0x16124f8ca2b0d39 0x9c04e8a95808e 0x14fc28284fa952f)) (q (w 0x52c254829b0636 0x280254cc50b0292 0x17419182dd0a1e 0x217c54c819f101e) (w 0x74c19e84b50be2 0x1a8434f815b0a16 0x122434e81e10d6e 0x203c18e8a649403)))))) (q (q (q (q (q (w 0x1a9c54c86a1033e 0x78434f815b1402 0x18642564a018d3a 0x1a8450084a7033e) (w 0x1a740f0869f0292 0x13341b88174894f 0x17c430e85190a36 0x179c442858d048e)) (q (w 0x1a8c43a845908f2 0x1ad424586af0d32 0x141408886bb0d72 0x130c35b41758d7a) (w 0x11e428f848908b2 0x16c441e88d10c1a 0x101c35b43718d76 0x147428f889708b2))) (q (q (w 0x83435d80dd0456 0x1114154828e880f 0xd6c09c83f70b02 0x123c26684cf0132) (w 0xc2429e86bd112e 0x17f423e84790912 0x101c30685d5110a 0x27fc0fe820d0416)) (q (w 0x64435786990d46 0x21d435c86b5032a 0x1a840cf850f0d66 0x1aec1cf850b0d3a) (w 0x1aa406e864f0a0a 0x1ffa04cc69f0a22 0x1bc195862b0666 0xa8c30986a70aa6)))) (q (q (q (w 0x11644a3851f0b56 0xb7424484c30d6e 0x1754442847d08f2 0x1a8442a88750d6a) (w 0x248c356406f8d66 0x1aa41518a690d4e 0xa3e26383330a22 0x1a9c1e9810314c9)) (q (w 0x276419283570d56 0x1ae4350828f070a 0x17428886a90a16 0xa3e2638333039e) (w 0x169c147832905fd 0x128424484790bd6 0x116435b84c3098e 0x183428e851f0222))) (q (q (w 0x21d41b8806f0b8a 0x215451b81cf0d6a 0x1a840c681850d3a 0x143c359821d0456) (w 0x1444354839f0a16 0x26435d80dd0c9e 0x53c4d9406f8322 0x92450e869c8133)) (q (w 0x1a7c282806f02be 0x275a037c0dd0d42 0x9bc4ff415f873e 0x28344e984fa843b) (w 0x4c2c2428f8d0e 0x28ac0e5400d801a 0xc2607a888a8553 0xdc61f38623115d))))) (q (q (q (q (w 0xdc435e826b0439 0x1aa40ad86b906be 0x8a433886ab0a16 0x27407881030a22) (w 0xc7412d825d01c2 0x7cc29686bb00de 0xdc210ec6a10d3e 0x87434e431d86be)) (q (w 0xdc6549869c843b 0x3d634f86a101ea 0xc74355810506e1 0x97429686bb0d7a) (w 0x1aa428586b901c2 0x3d4338869f0a22 0x3d610e86a104b6 0x1a74135826f1471))) (q (q (w 0x3d634f86a101ea 0x1a721b8c0271529 0x3d4114837103a2 0x96c10e869f00de) (w 0x19431540f58d42 0x101e0e981d90392 0x2514155833d1371 0x77c22c86a70c56)) (q (w 0x1aa402e8a6503a6 0x14440e881cb0d66 0x56c15486b70a1e 0x1aec358826f1512) (w 0x1a7c0f6821d0a5a 0x287a247c6a101ea 0xcf448a84890916 0x101c02580650c56)))) (q (q (q (w 0x101e10e8a650d4e 0x76419e866d0d69 0x286c30c862b0d9e 0x93412e84070b0a) (w 0x1ae424788970d7a 0xaa435b852d03ea 0x1a8434f80f503da 0x101e10e8a650d4e)) (q (w 0x101c54481bb0395 0x1a8434f80f50d62 0x1ad424584b2880f 0x72440786b303a6) (w 0xaa435b840710d6 0x1af40f681e90d76 0x7d435c848f112e 0x14b4350869f01ea))) (q (q (w 0x11641d886b68553 0x133c30185db088e 0x1acc20681bf10ea 0x55c0ad81651512) (w 0x1ac424788970552 0x1ae40f4852d0d76 0x1a8434f80f503ea 0xaa6287869e81eb)) (q (w 0x27ea07ac0f50d39 0x3d400686a11456 0x1a82203c21d0d3a 0x101c07a869f10fe) (w 0x1aec22c86b7080f 0x3d412a448f8a5a 0x6f450645818d42 0x6f42414613851e)))))))) (q (q (q (q (q (q (q (w 0x129c31544ad895a 0x2a24241898303be 0x3434f86b1081a 0x3d43508259043a) (w 0x51452c440d8d3a 0x111c2fc848d0042 0x8b411885db0966 0x133c44e860304f2)) (q (w 0x7a420686b510ea 0x123c20386b70b02 0x1abc34c84410c4e 0x204435c852d0d76) (w 0x299c350869f01ea 0xd7c4b740218d3e 0x10343098982845b 0x12bc34e82a90c4e))) (q (q (w 0x7b412c821d001a 0x1ae4010889704aa 0x1a7c07a852d1022 0x260c34e40218d42) (w 0x7b401086b713e2 0x3407a825504b2 0x3634f86a1043a 0x8616e83d30d55)) (q (w 0x64435b828f02e9 0x34350819f032a 0x1a7c28786b30a0a 0x73c011818e81eb) (w 0x88c2c280f513e2 0x1ac40f681f31512 0x6740ca869f00de 0x8a2011c6a1001a)))) (q (q (q (w 0x56c0e7818f952e 0x1a7c03789ff13e2 0x876350800d032a 0x1a7c03781c7031d) (w 0xcc4353418f801a 0xe2423e82ab05ba 0x340c8883d110a 0x14740558a408463)) (q (w 0x8c42b1860d01aa 0x3143278233073e 0x58c11480b5005e 0x67c35a869f00de) (w 0x2ae00686a10d3a 0xea427b83430d4d 0x70426f8319098e 0x8a4355810702ae))) (q (q (w 0x5c04e80f10206 0x1ac410e80ab0b0a 0x6740ca869f00de 0x95c0c7800d033e) (w 0x1aaa10ec69d0d42 0x175c08188991506 0x55c0b184470b0a 0x1a84006819d0d3e)) (q (w 0x1474118860c84f3 0xbc3278233073e 0x2740f3858500d2 0x9e411481cf016a) (w 0x11640a5868709be 0x87435b80f502ea 0x1ac40118257031e 0x6740ca819100de))))) (q (q (q (q (w 0x141435d86b90d6a 0x1acc43a85110d52 0x1a740cf869f0a1e 0x9e2011c00d0d42) (w 0x40c114810709be 0x2ac2c2809d01e2 0x95c0c7818313fe 0x6740ca869f00de)) (q (w 0x1acc350800d0d3a 0x243a034c4570d76 0xc9423c83330912 0x17742eb85a70bca) (w 0x17435385ab0556 0x16140c1846f00f6 0x7b40f98a8901ea 0x21d4011845700d2))) (q (q (w 0x141428886b30d52 0x64434f86b10a1e 0x67c35a819d032a 0x1ae400686a10d3a) (w 0x8c42c3827a8047 0x193c43a8233073e 0x31435986bb03a6 0x2d45148027005e)) (q (w 0x8a4354850f0a0a 0x1a7c03781630a22 0x97434e819f0d6a 0x1a8400680230496) (w 0x161c151823080d3 0x27c435b827b128e 0x1a740cf86b504d6 0x74c12e800d0d42)))) (q (q (q (w 0x141435d839f0466 0x57c35540ab8d3e 0xf5430688cf107a 0x1af408885510a3a) (w 0x8cc1cf80ab018b 0x28405f81cf0c9e 0x97435c80b5044e 0x67403485850046)) (q (w 0x1a8434e819f10ea 0x1a7c28286bb001a 0x29244fa83188157 0x27fc13581750d6e) (w 0x644358815b0382 0x34350819f032a 0x3c634f85050882 0x1aec1cf80c50d41))) (q (q (w 0x11f2062c69f0a0a 0x20f4442815f0042 0x2472010c00d0322 0x183406b851f006a) (w 0x9ac4ff80210ac6 0x70c119839f018a 0x28405f80ab0c9e 0x1aec0788229016a)) (q (w 0x65434f806f0a0a 0x92c12e86b90d6a 0x1a42c28023049e 0x1a740cf8875033a) (w 0x1aa4533800d0d42 0x1a7c285869f0a22 0x124028832c801b 0x105c41288ae8043)))))) (q (q (q (q (q (w 0x1a613582568047 0x1be06380cb0ca1 0x2ae00a800b027d 0x1cd205fc4290459) (w 0x1d1439f87371486 0xb943cd40c58e82 0xf7436c40f18eea 0x1b6a07ac5970db6)) (q (w 0x41e00880150016 0x446392868b0e2d 0x41a0bac5e508f5 0x2c2c741078f5a) (w 0x63e3de8011002a 0x1f3210ec01512e1 0xc9419182ab05ca 0x8c603585f2845b))) (q (q (w 0x73a13cc14f122d 0xbec243428f82ba 0xea62a481388553 0x50a203c2f70659) (w 0xbd44a7440d838e 0x2d4070884a88df 0x123e0708122891b 0x14c2253c46b0469)) (q (w 0x13cc1a144b387b6 0x13de24b84c4899f 0x1526106820b0a79 0x26aa2a8c42909a5) (w 0xedc12c456383a6 0x9a413680da8b03 0x96c0db827484d3 0x6fc13a45ab84ae)))) (q (q (q (w 0x1ee03d81d0837f 0x90c31c83390c89 0xfb40f589528487 0x180e1ed85ae8baf) (w 0x184e0ca81db0399 0x73a2e9c5d30ca9 0x2aa311c1df02b6 0x41a055c1550022)) (q (w 0x9520aac26f04d6 0x1f1c10e462b8d9a 0x11fe23f898a843b 0xe0c431464f80a2) (w 0x1c2c4d687048cdb 0x1e92338c6fd0df2 0x18f234cc7e107b6 0x1662350c64b07b6))) (q (q (w 0x1a21f4c3eb07d2 0x39a1f5c0111512 0x1652073c5470ace 0x159e008800b002a) (w 0x1a8e26f825d0a79 0x2aa1adc35b0a85 0x1a9e0c48543836a 0x1cfc3a18a8f0e8d)) (q (w 0x4400586d88d53 0x1f0c2b346ab802a 0x1aae3cf86aa8acf 0x1e9a356c39b0cc9) (w 0x1eac36b87a503d6 0x7ae3a887a90d0a 0x1e643cb8a750a61 0x69624b81a48d5f))))) (q (q (q (q (w 0x1f843d286030fb9 0x95c1bc89e68d63 0x3de07b83ff0a5e 0xde628885050f2d) (w 0x1cfc3a1823d0c65 0x12dc39b43ff8e8e 0x19142458202896f 0x23a2101c64b0c86)) (q (w 0x1f543e887cd09c2 0x141450646458f9e 0x195c1cd87348c97 0xffe1ff86568d67) (w 0x164c37385af0db1 0x135a35ac0c7016a 0x4841b844d78626 0x1be061806e8243))) (q (q (w 0x2621b8c3831475 0xa4c17740998416 0xbbe522887c8527 0x64a120c14f0481) (w 0x3e44754193826e 0x129e14c84a68d73 0x3da35eca451039 0x1e740f540f784e2)) (q (w 0x48604e812083d7 0x1dba148c291094d 0x164c2cb859d14ae 0x1b3619d8322894f) (w 0x1e4a3a8c04b0b3d 0x31c09f46b18d62 0xa6c4d047bd8196 0x1ffe4b2836f06ea)))) (q (q (q (w 0x3d441389f30b25 0x3f4070841310a6 0x207622c85fa9023 0x1dd43cd80f106f9) (w 0x1dd6007875081e3 0x91c28c84430999 0xef443385bb0b1a 0x158c045444386be)) (q (w 0x10a44e840898112 0x158e0f482528a33 0x19ea412c8830e69 0x8a243ac73707ce) (w 0x1e820b5c20702d6 0xe244eb82078556 0x1e441cf866690fb 0x220e0ad885490ff))) (q (q (w 0x1f42445c1f30281 0x2a3420e87d509c2 0x29aa20ec7f91332 0x163428f8a5509c2) (w 0x204c19f85c90ffa 0x107435086991027 0x18cc40e8738883b 0x1ce234cc7430e7e)) (q (w 0x1a6440ec7350732 0x227600289cc912f 0x233e3c7839f0cc9 0x1c3c37f8a570ced) (w 0x1d453848e98e16 0x1d1c4e5873891d7 0x245e0e1832c922b 0x11641d0833f12c5))))))) (q (q (q (q (q (q (w 0x195c39c863309c2 0x28d219fc7450e7e 0xe6408343a182c6 0x1d1a083c6d514de) (w 0xfb4548481d903a 0x248e0ca80aa923b 0x80e22c88c30405 0x1d1c3a4833f0e85)) (q (w 0x230e0ad8a36867f 0x160607e81270b01 0x8fa4a3c2330ca1 0x8fe32984130466) (w 0x8fc093887311d1 0x104c32f869d0826 0x25be112825a91d3 0x79c110826d04a5))) (q (q (w 0x67443c88d703a2 0x48a136c0fd00e2 0x1c407e897192de 0x10744a38983833a) (w 0x107647484130cbe 0x154c42482030c89 0x7242e585c703a6 0xbec12e8221032e)) (q (w 0x26dc12d812305ee 0x4040ce80710b3e 0x251c4098018832f 0x23a4209865f032e) (w 0xbdc1214197883a 0x1654119859f0ffa 0x4040cb8a8d0cd2 0x65e209865f083a)))) (q (q (q (w 0x9dc33788af0cd5 0x275c53542038466 0x80c28e851f14ea 0x7ac41e88490b1a) (w 0x105c2e285c70b92 0x48c05a812706f6 0x204220ec4130cbe 0x2d435845cb81da)) (q (w 0x197c2e58123083a 0x16040e4441d8826 0x48c0ce825b0442 0x23b40918a5f00d6) (w 0x65c035841d0202 0x8a20cbc00d11d2 0x10760f980c70d72 0x1ff44cc88131519))) (q (q (w 0x48c425806b0486 0x107406380f90456 0x104c32f800d032e 0x49c33d419791d2) (w 0x1d1419f800d123a 0x1d0c39d872f0d8e 0x65c209865f0e92 0x1ee20cbc5110a16)) (q (w 0x734242832d037a 0x90e0d082f900ea 0x1bd438485d70e15 0x19dc38787010d7e) (w 0x1a7409581250c5e 0x2474092859685f3 0x15fc099827d0ede 0x30c20e88590b26))))) (q (q (q (q (w 0x9f617c800d01ba 0xcfe20e88590b29 0x121606e800d0186 0x9f60cb82f904fa) (w 0x30c20e88590cc5 0x9f41cc85f7001a 0x9f6285819701ba 0xbe61cc85110e69)) (q (w 0x18cc0ec8511112d 0x104c3a1800d0256 0xf6c30f84b28b03 0x65c13e85808967) (w 0x18cc0ec8698832f 0x259c37e427d8256 0x25ec0af838701fa 0x3e42e54581816a))) (q (q (w 0x1bec2c081230b7e 0x1fdc03683d506e2 0xce441e882d0df2 0x147c3fd860d0c2a) (w 0x1a743298233047e 0x8fe38284590e16 0xdc63f485fb0c5d 0x8fc1b8812b0d39)) (q (w 0x142c2fb870508b2 0x96413783ea847f 0x16061ee85ae86e3 0x17fa2dfc071089d) (w 0x1b7419c86d30c12 0x251c2c7823d0ff6 0x1ac09845d78ca2 0x95c09182710c3f)))) (q (q (q (w 0x7cc063864581f2 0x175e20989830bae 0x6422c81d90bf5 0x107442c812b0b1e) (w 0x342eb80dd0186 0x107442c88268033 0xe6432f80dd0186 0x642ebc5110826)) (q (w 0x660cb823f001a 0x212c2be80e9096d 0x14409f87bd0356 0x55c0e781d103b6) (w 0x282c48382a30606 0x1ac19983390e66 0x8cc1ff89150ff6 0x116439884130cae))) (q (q (w 0x104c13e800d0e7e 0x8fe00c800d0de6 0x8fc20985111039 0x77c0e440198032) (w 0xdc413882210262 0x3f4038897d04b6 0x31c2ca8013033a 0x7cc32241df8f86)) (q (w 0x12140ef88590b2a 0x643a18709001a 0xfaa00cc1970826 0x4fa0cbc3710332) (w 0x77e12c825703e6 0x8fe07c80ed0b2d 0x96a13ec1a10551 0x96a154c19f03e6)))))) (q (q (w 0x77a181c141027e 0x64386437184e2 0xffe28587e287d7 0x2d4061865f0b02) (w 0x1aec28888590f2e 0x12161f580190826 0x9b22fdca530f05 0x1a5435d8859024e)) (w 0x9b61f58019090a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(6,158),(8,1026919682631073931),(10,1026919682631073939),(12,74962256289190918019293281),(16,114363102224523),(17,37783396492990289057349692),(21,114363102478471),(27,16617053857904989653505839888341221385),(29,3122240455364105195389349438561857214248787978),(41,3166841946425577600608726120151796729356886022),(43,85837127803408787347546131),(44,1777846),(48,12322816898391328563207),(52,1139513522210095258),(55,824246153117777944),(61,932341341542989959),(68,82215848109282772222312456),(76,1139542662825058485),(85,1026919682631098536),(94,87421443301514),(95,284758551638698843234070356047),(98,4908922549543368172693783256358926),(104,963870386017198219),(109,100067639132328),(110,1515673),(111,1094478076094660755),(115,19948530528354027813552134),(120,37222805957337297256416767353769615374),(121,8412710712440109154446),(122,67707889381477186628796509),(123,9335142492817742848157),(131,74961665921321318558793817),(136,100953939941889617062133774),(137,37783101309053563100954672),(144,10403111055),(153,80273610948643),(156,168228769128466),(158,52896666536813259746492494),(159,873792345753075846),(160,873796743799586950),(161,56523739179598271273353350),(162,14499591230488700059682),(163,873797843311214726),(170,9335061411529963667552),(172,161630893957126),(175,103367622207080622914215958),(180,15503982681),(181,57128534202868602909147270),(182,1035927981128999046),(186,1878060425422651434),(190,130870057148278909912268808),(191,100062068416537),(193,128104850071694),(199,1035926881885814886),(201,3689623562909368254474),(203,76472970648196653763477643),(210,76473450479738993033724076),(211,1053944579064430763),(212,1053937981860438154),(213,1053944578930204810),(214,1053944579064422538),(215,1117025760709681269),(217,1085497268139139241),(223,1135037410910306460),(226,3579078226249758515226),(239,58639839069354975732777094),(245,58657297095320941465881648524662882392),(252,1089971177462849682),(253,1089973376486105234),(255,168229104672791),(257,114857251112357602039398457),(259,8486484108109022879815),(260,136355885252787),(264,9335169527061367455956),(265,1117010367547113561),(270,1089970077414260850),(278,827014676888993628745944915982),(280,1085463728873529489),(282,72846340947976033335263408),(286,36574175471427282584936465),(287,6899798441129537486876),(288,9335169527061702738093),(289,9298240006266692165771),(290,1761465),(291,3449203),(306,12282347634),(307,963865984279191577),(308,851283146125410461),(310,5030631862444605782030771676782683),(316,136351858401432),(318,1058470171944280203),(326,16242262243),(327,792729753027199111),(328,9187564041576979701936),(329,8486488679886492393677),(340,8670811988390866796691),(343,12322888955985366491143),(349,1035945575865450695),(350,284757342233196325944452268058),(351,1035941177416278150),(352,69521130771167260737863874),(353,1035945575865442438),(355,26599578134329822517215302),(360,72846377827944035687940264),(361,132506990485680),(363,109413622153383),(364,819751896721760361),(374,827043686533867342118183862342),(375,9150670557827942449320),(377,1085496717980950733),(380,837770144125821017),(382,981897982156300426),(383,1053955576194228362),(384,1053962173263995018),(385,7158178958401818673286),(387,1504253408134668358),(388,6899906541816393212043),(389,1139543212648267957),(391,126941195970631135958482956),(396,9298244509318241452204),(398,309521584070549423609386082330),(415,4868241350068433632791428345151600),(417,8892357580805304344770),(420,42041460310751535893438900090747191448),(424,72846193360509896266252482),(425,72543260834744847966658703),(426,842273196547989638),(428,1085497266528559277),(429,156546505898354161178027518096747805097990),(430,37783396492987540009615416),(432,1349335297463611990350640413746811213680492578),(437,1089990970954121427),(438,71032730812578761746538634),(439,1089988771796639890),(440,626456299680560257235109888134),(441,27506309415048039130251290),(443,136355885244596),(444,12281905238),(445,1135030266030686301),(446,284757342233196325944452268046),(447,76473265980763713637466300),(454,819742552953200721),(456,824254950485901447),(458,900821640501395593),(464,66195846784856496905904283),(465,123708749971630),(466,76472970792326687394119834),(467,1630433364417462314),(468,30225064181457168097361938),(469,1008893737302753358),(470,3579064710502537543697),(471,8670960626971994349742),(472,9150670557827942441133),(473,8080642281020750913695),(475,1135011021960126620),(483,1135002771730112627),(488,1058449279075868826),(500,123314123386407213708361757),(501,74962256289190920703754337),(507,2454431560583041301546289728946210),(508,8412710713539151020189),(509,9335079443522806939842),(510,8929066404873044705419),(511,136351723749490),(513,6973711533054597242971),(515,986402681496125579),(516,9335079443521531822237),(517,9335169527061367455961),(518,56523739197617068433391750),(519,1135028616763613340),(520,299615645461891783585207615510),(522,3579064711052628901902),(526,6899911046515867771027),(533,130307833077937),(534,12765628834750780792858),(535,1859799),(536,2040035),(538,599233709292125307270466224332),(545,2454458798891384087102366346305562),(548,6899906535768877908119),(551,56524034363538295227605134),(552,15235178663),(559,100066228666384),(560,846779546028163211),(561,2271889873848535090615370251567138),(562,7302553858654636807934968194465862),(563,1121528813870252208),(567,8892389113150192607367),(568,1117024664621465768),(569,1117020816129196200),(575,1067466375008968842),(582,932341340803653655),(583,87421241901083),(585,9335151511563212128460),(586,626472924218563573681246240962),(590,5132063721132041249219137427275970),(591,9335169527061300076717),(594,1139531665762648237),(595,41875712504016688118894924851694993468),(596,1080994218401956012),(597,1135037413930541228),(598,9298240006267967250602),(600,1139547610761617589),(601,4612208489316584456252),(603,1008926175781945437),(615,626472924550663518751311913154),(618,873796744135131270),(619,128657693171867),(629,68916852324294334302339214),(630,1139543212648366256),(631,1139544312227045589),(635,1139543212648169648),(636,579418203932035384258610643041),(637,1117027414004367540),(638,136355885326525),(652,284758551601751309691830812694),(657,70730204160228680669446282),(662,2039966),(663,990912328639144093),(665,70730204160225930347012234),(673,1026919682966642856),(674,14499438098204019736582),(675,14647012050793696149510),(676,139104060121269),(677,14942159955973048975366),(678,15089733908562725388294),(679,819742553893200006),(680,13651108587333000773682),(681,3481969),(682,5030641767175432444328564204421298),(683,3547457),(684,37782916774058281973399612),(686,3547409),(688,3350807),(689,846779545692618803),(690,3547417),(691,1080962878159519856),(693,3547421),(694,14499591248083033849922),(695,15101239470),(696,76171182131347190535807180),(697,3514715),(699,7261357683376656222094747609677830),(700,3219763),(701,14942313105852063088706),(702,1058466322915647630),(703,80273610948709),(704,34760196392146838866862102),(706,86871217619078),(710,3449209),(711,1035908187906162790),(712,1094477526070542490),(713,1089951383434608754),(714,1080944184179867760),(715,702641815480746012),(716,15052993570294320398402),(718,1116972981198831736),(719,599229175598864247485581377675),(722,3481935),(723,3514703),(725,9298001285247925452954),(727,34760196396652087829258262),(729,3514711),(731,1508759207657799760),(732,3416411),(735,463044889506105717253521727627),(737,1053922586415644778),(741,40213568967682161182465079300225507416),(742,100949254004974105169363023),(743,1693481561117065304),(745,136351656902713),(746,3383655),(747,5030500626595120321302829829202009),(748,3449191),(749,3481959),(751,1425494),(753,1860046026913169450),(754,3416427),(756,2974043),(759,64685206127272410331078795),(761,1085463728873414798),(762,3088753),(763,1116993324579561561),(764,13208413754460270772294),(765,5030547649273743858335804197363734),(766,3383667),(767,7158124910807975280774),(768,76171219020309195453202601),(769,37783175050993312446734358),(772,113812541137055),(773,12322906976431257542726),(775,1135037413930401964),(776,114363102093451),(777,842269349196734606),(779,34760011924705551143452694),(780,1859767),(781,12214984782),(783,8264929562378313597071),(784,6973711528656550731867),(785,824254950418817166),(787,16242229475),(789,8633923006042299809964),(790,1612398074918617126),(795,1562793056464879630),(799,15237474524030059561039),(805,9335142502161846821044),(806,1013397337801981976),(807,130305953980587),(808,684627416971264024),(813,1058448728716075162),(815,1117015867252736089),(817,824239005419749462),(822,1117015864567865431),(824,846824135369770964982606528599),(826,5111781311226121239412233716981960),(831,5111781311226121239412233716990152),(835,9335151511563211866284),(837,12322906976431257542670),(843,1008893738108371040),(845,1026919683100868776),(848,9298140877039728304144),(849,139104059564093),(850,1085489020191482032),(851,1049464069583937707),(852,113648177709826069249294392),(853,981883686357368922),(854,8486186877131357364311),(855,940910601334199779885021052988),(857,963872585040011353),(858,40213568890921415970809726879685902424),(862,72846340956976084891861126),(864,95667310641286),(866,100065357152390),(868,102264380407942),(869,8707921672962785788108),(870,12322861933837510909966),(871,76171182131347188388020378),(873,927821796849270862),(874,963869287847886934),(876,981864992377716826),(877,1008886590141939808),(879,986404327542382734),(881,990912328102273183),(883,824246153117778006),(884,8634058125577939419334),(885,15100919953),(886,9298244509318241714380),(887,1135006073687965820),(936,599229175598796675348692066443),(939,9335079445721964413122),(940,3039579),(951,1134987379708313724),(954,73148092724462484783751307),(966,7490202348875288789131),(990,7158160953350030549130),(997,990912325216264334),(1013,196819561537603),(1014,8929215044004330766538),(1015,113813010628689),(1016,113813011112078),(1017,9335169526511208620205),(1018,2941249),(1020,4464634536726975152184),(1021,36574175471427284195803161),(1022,4464634536726706651192),(1023,599233709255209296722970951818),(1024,1058448728715903115),(1025,76473192009122789901680778),(1026,2332742054721546701969483549163546),(1027,3579064710502268674062),(1028,15839617219),(1029,1089992620221554834),(1030,3023183),(1031,1058448728514674830),(1034,106393515870361244291309648),(1035,1085481323139809415),(1036,968374535870169230),(1037,309521583996834513706558095408),(1038,1117015867253014617),(1039,139104596893867),(1040,1139543212648366288),(1041,1139543212648317130),(1042,1117010367815549017),(1043,963850593868234838),(1044,100066229608526),(1045,819742553154904198),(1046,3514721),(1047,3383643),(1048,3579078226249221644314),(1049,3121499),(1050,8412728724089973891266),(1051,102266662387880),(1052,16980418780),(1053,3449175),(1054,3383639),(1055,3088727),(1056,2810191),(1057,1117015867252981849),(1058,2892119),(1059,113810124980367),(1060,3416445),(1061,932341340804694166),(1062,932341891634380959),(1063,986391133402873998),(1064,87420772114510),(1065,842260551895662682),(1066,1058448728581857446),(1067,788217356300238987),(1068,842269348257251467),(1069,9298244509316563935374),(1070,1139534415481421978),(1071,3383631),(1072,2892111),(1073,1117015867252916313),(1074,2842967),(1075,34760011924706101771681818),(1076,1035945575462789254),(1077,1040432130981970062),(1078,846779546229530781),(1079,8929260079443331440723),(1080,842269348726947979),(1081,138550143320125),(1082,981886983818158173),(1083,8634085096041432768608),(1084,842269899086880907),(1085,932347939015483531),(1086,846820508149126327687409426454),(1087,8634040080387332194393),(1088,132505715417264),(1089,8670811988390934077609),(1090,3383659),(1091,596756620066319953411897024646),(1092,846779546565034131),(1093,7158178974346951868550),(1094,1139534415481356435),(1095,102816753819802),(1096,8633918497494601515146),(1097,1121528814205788361),(1098,13872496542212319518776),(1100,3416435),(1101,1670901989993283640),(1102,19949194714727321077628934),(1103,933974),(1104,8486466158039661658246),(1105,936862533691826311),(1106,1053944579265749130),(1107,8633913992245169733770),(1108,8486322025257252348046),(1109,990912328639144095),(1110,5111783787106199801156788100366530),(1111,14020088512500852293692),(1112,35063091961364546388115530),(1113,87421509361679),(1114,1103514963975757970),(1115,129207784136843),(1116,1058466322848465038),(1117,129207784038539),(1118,13872496541113814548536),(1119,1139543212648317098),(1120,1058448728581857422),(1121,824255500577480843),(1122,1139544862318485724),(1123,2039894),(1124,1022417731398590602),(1125,309521584070576447955929595929),(1126,986406529451376787),(1127,8486466127797655748697),(1128,3481963),(1129,1139531663749259406),(1130,103915594293390),(1131,96218677321870),(1132,2028466290842674116885172300431366),(1133,8633913992245169840270),(1134,873778601589293190),(1135,13355960682703672369194),(1136,1058442130840871051),(1137,1049465171377447046),(1138,2028466291749516060052333485178886),(1139,8265073677566389452943),(1141,8671005660219421614219),(1142,14698438810),(1143,9298248997517256466510),(1144,1085491220020134095),(1145,9335137992516986142927),(1146,1053937981860438159),(1147,96218408665137),(1148,8080511661237051932806),(1149,14020088508102268911676),(1150,932336942758183047),(1151,8080624275417260540046),(1152,13577366650333239574576),(1153,8412728729038447247554),(1154,13208386729563971436582),(1155,936862535503962271),(1156,120410617782426),(1157,119859049332826),(1158,1035947225669755014),(1159,74962293209726508034818248),(1160,129207784546474),(1161,12322888959833724805134),(1163,7674777890848593273003),(1164,13872496542762007986201),(1165,113643639274792352479641625),(1167,4929140579312767979750745491980422),(1168,932356186829086879),(1169,8412557569709665771688),(1170,1139544861244612796),(1171,98967724851368),(1172,34760196392146838866862106),(1173,986391685037965471),(1174,1589829498911146026),(1175,13356005721448725102666),(1176,3579064714900986707990),(1177,981886983818403975),(1178,76171219020335037466517712),(1179,32342381650910976496189482),(1180,32342381650910976496230442),(1181,134702725243050),(1182,3579082731499056414794),(1183,3579082731499056414746),(1184,1062978719844114637),(1185,3579064711052628934726),(1186,13577312602188029493265),(1188,932332544376094859),(1189,15100919961),(1190,623989789920938291659305222299),(1191,1085491219147604103),(1192,1585329197751697487),(1193,1585329197751697425),(1194,3579078221851175133210),(1195,3579082729849721864214),(1196,1425522),(1197,4766935778193287541307972288839874),(1198,123706736369680),(1199,2039982),(1200,1252084810592174086),(1201,4464634540575601393744),(1202,8634062630277010899082),(1204,27808651527896491276943374),(1205,2974039),(1206,309519165923766794971811274812),(1207,842273747041992855),(1208,6899906535768341037198),(1209,69521130771167260804972683),(1210,4746653365566915466453483746058440),(1211,4746653365566915466453483746033858),(1212,15100919965),(1213,824254399991963786),(1214,58639839069350577686372486),(1215,1053937976423866443),(1216,132506990485703),(1218,37783396492986990253768733),(1219,238056951447600),(1220,284758853980834210783664201807),(1222,1585329197751664719),(1223,4612208489316651565116),(1224,1058466873409495179),(1225,1062963873483980912),(1226,8707682954685549502481),(1227,1089975025887764626),(1228,9298248963432396005392),(1229,1139539913106481325),(1230,12618036865563303231567),(1231,9335169527061703000269),(1233,1657386792259280913),(1234,9334903784443359903912),(1235,1139547609687875765),(1236,8929070911221921120426),(1238,103367400792108542938767439),(1239,139104597278893),(1240,139104597016685),(1242,8412526042313250930856),(1243,986391685037899935),(1245,8486479672687237652682),(1246,1139544860908953803),(1247,114363101986891),(1248,1058460275534053515),(1249,833262699832221838),(1250,9298244509318241714379),(1251,41875590571869138057092663252206936090),(1252,1094477525197996179),(1255,990912328840200339),(1256,34760233285634986286137366),(1258,936862535436583047),(1259,12618090910408166268950),(1260,12618090910408166268998),(1261,27808651550416138681237526),(1262,1139534415481241717),(1263,264950301641537240492568870991),(1264,1139544312226742453),(1265,9335151512112900833489),(1266,2974031),(1268,4612208489316382900253),(1269,6715330968503584514064),(1270,716155363745603673),(1271,986403780672577695),(1275,102816485294234),(1276,8707709979582654013469),(1278,7158183480145401471149),(1281,932356186829086859),(1282,8486322025257252274310),(1283,120960977551507),(1284,5030394144708503509273696881205262),(1285,936862535235526815),(1287,846779546699489450),(1288,5030641769895663112414069523923122),(1289,623994626140594960057253593254),(1290,842260551761551502),(1291,32342344752912628822786065),(1292,71032804599555056316268682),(1294,101716571013289),(1296,6862977020473640075402),(1297,788217356300238983),(1298,842269349196808334),(1299,824239005419749478),(1300,96768768532615),(1302,11678187609),(1303,9187325328253854843050),(1304,74959009283906837427200087),(1305,7305734908138730094727),(1306,8080547694432385982598),(1310,8634058125027780444298),(1311,31133418919791602235465750),(1315,9298194954321929101383),(1317,5571353607808490274886),(1318,38884584370724171464149310769110007942),(1319,69521130766643865874161798),(1320,7158129430351393734795),(1321,34155954870290006558760982),(1323,37783396492990288788684829),(1325,1085481323139948679),(1326,12282347640),(1327,58639654547857848767987850),(1328,542280306608377477140784988298),(1329,34759975017706604842237978),(1334,6789226075725204021383),(1336,8671005660219421343883),(1337,7342241038884607229974),(1338,9298249001915302977622),(1339,13355924648408021327914),(1340,61360143506397979670143118),(1341,8486434630092215926918),(1342,5111781311226121239412233515655368),(1343,72846488553454369823391887),(1344,824254397038682195),(1345,13651113095330339184727),(1346,136353804566617),(1347,1062978719843836079),(1348,8412557571359201657000),(1349,8929151952371149840465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872410,get4 s1872410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c17b865f0bf5 0x21643cb859f016a 0x3c20986bb0a22 0x1ea40ce825b03ea) (w 0x643ef87d304da 0x1ac50441f587d6 0x48c32f878300ba 0x31c3cb80dd1096)) (q (w 0x104c35d8511083a 0x1f4c0fa859d04db 0x643a383eb0032 0xfae038881883eb) (w 0x212a165c2cb057d 0x3f435d4485818e 0x643a381f50032 0x167407c86ba8bf7))) (q (q (w 0x1d1c0fa80190bf6 0x3f42ce40198032 0xe2437d41f581f2 0x1714197883d0546) (w 0x197c0988417069a 0x1cc09180b50186 0x2114338434d8826 0x104c43186fb082e)) (q (w 0x30c098434d869a 0x17ee0ce88590462 0xd3437e83dd0ced 0xd3620985fb0a16) (w 0x16bc4e886210ac5 0x1c2c38386fb0852 0x49405a865f0e0a 0x1cc450812300a2)))) (q (q (q (w 0xb941d645638826 0x1bec37c862f0556 0x104c38288630e0e 0x48c028844e875b) (w 0x1cc4508563089f 0x158e00c850b069a 0xeb40ce85bf10b1 0x641a681270ac6)) (q (w 0x68c45d8970875b 0x142c31383ad0ac7 0xc240ee86aa875b 0x674038887911ae) (w 0x641a683ad0dfa 0x11ea184c511001a 0x6441d3434d8912 0x19603285f2874f))) (q (q (w 0x24f20b5c88f02d5 0x1c2c37d862106be 0x9d424b848105ba 0x1884465870e875b) (w 0x49432982330e16 0x6a40b583ad06e2 0x77c12d825d036e 0x7cc06385110bee)) (q (w 0x6434e86c1002e 0xd7c2a843ad8c4e 0xeb618483ac8aa3 0x1dbc2cb8263094d) (w 0x1ac09880dd083a 0xdec00686b50246 0xcec11645bf8826 0x1fe453a88ef1332))))) (q (q (q (q (w 0x212402e806b0406 0x171c091884b10be 0x3420b86b50b8a 0x291c02e88068407) (w 0x121409186a10f0a 0x1e643b780c7024e 0x16fc092820307b6 0x80e00685d7001a)) (q (w 0x164c41389ad0da5 0x4c406e841d0b1e 0x48c425883d00d6 0x104c20b86b50b8a) (w 0x48c06e861e8b7f 0x16fc07a80c7083a 0x26c44c440f58826 0x1d2c12b82090b1e))) (q (q (w 0x1d3c30487630ed2 0xdc41388295002e 0xc24101800d01ea 0x175c00640f5875a) (w 0x14441d680f50407 0x121c144814081eb 0x826154819f04b6 0xc2431383ad01ea)) (q (w 0x201c31e40f58a16 0x48c155805d00d6 0x121406387870ee6 0x3437e85110bae) (w 0x3d418486d90f42 0x12240c988de81eb 0x2314260827b0e82 0x11741fb833303aa)))) (q (q (q (w 0x18cc26f84e508ae 0x1d2428e851f102a 0x23442e2860d024e 0xf641ed82330aae) (w 0x20f41ea83d7096e 0x255c32b85b50b62 0xd7c05a80c3070e 0x1c439a881d0246)) (q (w 0x1cfc3a2800d07d6 0x1bcc39d872f0d8e 0x3d400c803f0826 0x784461403f8a16) (w 0xc2607a86f28327 0x69445f81b70481 0x9de13b87f88483 0x1d2427083db0966))) (q (q (w 0x17406243878e8a 0x121406381230e66 0x243a062c6c9001a 0xa5c1d6c29d062a) (w 0x3121ebc6e90656 0xfc18487350732 0x1741be40c581ea 0x121406381230e66)) (q (w 0x125c240800d05ba 0xe1c39f86c90e8a 0x73a1ecc3990c4e 0x11760f0815b14fe) (w 0x20e44cf801505fa 0xbf624b84810616 0x3d439a83d90189 0x144400c8309007e)))))) (q (q (q (q (q (w 0x56c0e5403f8a16 0xfc39b40c583c2 0x6dc0d2403f81ea 0x3c2cf40f5917e) (w 0x23b44db81df00a2 0xc2623081de834b 0xf6617a807f0dbd 0xaa410482fb0b3d)) (q (w 0x1216119889a88c3 0x4941ab8653099a 0x263c33b83d50a5e 0x1c1421484e113d2) (w 0x3438587070e1e 0x167c025844e890f 0x47c52f444f801e 0xa5c14e8a7c8967))) (q (q (w 0x12cc42583cf05fe 0x1072297c8ed089e 0x464253813101ba 0x12cc091806b0a5e) (w 0x69412e8487089e 0x23b400c8413001a 0xf643604487807e 0x26441e683cf024e)) (q (w 0x263c4f483d50cee 0x1c3c0d284e104ba 0x121c230869d0e16 0xf66288803f0c4e) (w 0x80e1ec82030bee 0x1fc047808d09ed 0x68c3de82f5109e 0x23624b88bf0902)))) (q (q (q (w 0x16d401a856501ad 0xccc11981e50126 0x28fc32981310712 0x1be405a80c30556) (w 0x1d4417b80450246 0x1bec209800f0b3e 0x7cc36040358d3a 0x3dc01a40459006)) (q (w 0x1142888703032e 0x189c34e808d0e0a 0x80c01f801911da 0x107418140358bee) (w 0x48c035813101ba 0x23b4006844f0966 0xd418482710a22 0xfc20988ed0406))) (q (q (w 0x8a022c6f3006b 0x195a011c4e104ee 0xd5c09284cd090a 0xf541f683cd0cf6) (w 0x3427084290046 0x1cfc3a287490e82 0x250c19d8632811b 0x1ccc09387350556)) (q (w 0x19ec16e82f50a22 0x8c1ea83ed079e 0x1cfc3a28749001a 0xbe401f8035011a) (w 0x1a8c13d4023806a 0x17442ab82331232 0xbfa046c5c90b1a 0x30c047c8571096))))) (q (q (q (q (w 0xb4c0e9808d0cae 0x1d0421484770912 0x2362e2888505ba 0xb4c3de81c30245) (w 0x23424b88bf05f6 0xf4c1d283d5082e 0xe6447683cd1212 0x1440e8408d8e7a)) (q (w 0x28411386c90096 0x12e1e7899f011e 0x221c2e2863f0e65 0x1cfc1ea83c3082e) (w 0xc2c1bb41e586ae 0x2340f2804b118a 0x189c39f8745001a 0x8c28887350732))) (q (q (w 0xd401f8019008a 0x3f400640238a16 0x209a01fc023006b 0x32022c6d9138e) (w 0x384022804b81f2 0xfe011803f0a22 0xbe401f83870e6d 0x4142c2403f807e)) (q (w 0x32022c1010206 0x23e4006408d81fe 0x114046c08d03cb 0x3201fc023007e) (w 0x12c01185110b96 0xd433142038046 0x12c10183990046 0xd601180450046)))) (q (q (q (w 0x171450185d50c59 0x10a420b84f902ae 0x1d0425b806503a2 0x104c379873f0e8a) (w 0x4240268047009e 0x11601a80190046 0x8c02280eb0d91 0xd417c800d006a)) (q (w 0x1cdc494867a808b 0x3a428887350e8a 0x8c02282f901c2 0x8a2022c00d006a) (w 0xefc0e086ab0a92 0x171422e882f05de 0xf5418984170d96 0x28c04e82fd0732))) (q (q (w 0xa24288813f0e6a 0x22dc24083b105ba 0x11424b88bf0482 0xfc313802301c2) (w 0x79201fc0350032 0x234011404581fe 0x2282011c035007e 0x8a01ac04f008e)) (q (w 0xfe38680238a16 0xf6c3f381970e8d 0xffc0c987c90b5e 0x1e5c05a80c30cbe) (w 0x167401f83eb10ae 0x8c3d480190826 0x1f4c1368746808f 0x11c01f80230097))))))) (q (q (q (q (q (q (w 0x1961b1835a808f 0x142c1f5844f0e8d 0x11c011859d007e 0x11c025803e808f) (w 0x11e01186bb0046 0x248a025c41f05b5 0x2360e781d1030a 0x96a04ec0ff1291)) (q (w 0x4142cf4197833a 0xa241954203801e 0x3ec4e74241850e 0xa6c18a87ec84db) (w 0x19d421d89c484ef 0xa261198984850f 0xb4e21d843d0981 0x80a177c0731381))) (q (q (w 0x98c47d42f985ee 0xbf61c783d685f7 0x1c2a089c1d90225 0x3f42ca4303878e) (w 0x98c089432b81f2 0x67c25688c08227 0xe1e24b86ca86b7 0x10b218bc3170d49)) (q (w 0xce43d2438f8b72 0xb9449743a58ee6 0xf0e0f181ce8763 0x44a139c14b04e5) (w 0x65434d43c7867a 0x7c612c825703e2 0x4fa147c1e1051d 0xf6612d83d7833a)))) (q (q (q (w 0xeea1f6c61f0245 0x7421ffc2e50c6e 0x7cc1108141004e 0x20e0418326804f) (w 0x1e4221dc3570715 0x191a116c2e5045a 0x128c1ac444f83b2 0x117607e880086b3)) (q (w 0x1052230c00f14a1 0x239c09144158672 0x297c52781d0890b 0x89e28782270196) (w 0xdb442c822508b9 0x148c198445d8c32 0x40c0508964890f 0x134c3ac83c08207))) (q (q (w 0x12b641f8918894f 0xfcc1fac3f504e9 0x12de1e7888f0612 0x72210cc21904b5) (w 0x138425641c9876e 0x289400844f982be 0xeea291c19d11ae 0xea2297c5ad0b72)) (q (w 0xea626984cd0402 0x96c0f987510281 0x161608081a5036e 0xfcc49288b51155) (w 0x106443086cc8b3f 0x21044d645bf8676 0x7fc26845cb9226 0x152c44a84e30b06))))) (q (q (q (q (w 0x50a0ffc2e711b2 0x203c299454b82ce 0x216403e854b0572 0x7161cc81c48a97) (w 0x7cc0ef816b0b55 0xdac05980a88b07 0x2ce0b181428153 0x137c199845b12c5)) (q (w 0xb8c508890711ca 0x20c41ab82dd05d6 0x7161c18399038a 0xcba171c421065d) (w 0x1b3a175c2b7023a 0x10921b5c4830936 0xb2e28683930596 0x116e1ea82dd0b7d))) (q (q (w 0xdba24dc35f0781 0xb5c16d45bf8dbe 0x6a216dc16d004a 0x6d40108301122e) (w 0x6142a480aa8ba3 0x12f41a184f30a52 0x293a1a1c1b5097e 0x69c0d5800700ea)) (q (w 0x14a425c837e80eb 0x11b40c284c68973 0x128423589768baf 0x13dc2628467098e) (w 0x175c29444678482 0xb3c37444f788da 0x17ce2b9842c8baf 0x14410145f78bd6)))) (q (q (q (w 0x186450842038352 0xfcc21a44dd89ba 0xaf402e848e8bf7 0x814055437d86fa) (w 0x96412b8529030a 0x1d5c29c846b0522 0x279448942058946 0x270c4da429188f2)) (q (w 0x69e10181a6891f 0xef2101c9e30a51 0x14fa2f4c4790bd2 0x212c296461f87f6) (w 0xcbc471802f1266 0x2ac25880f50386 0x10241ac8301117e 0x14ec29e89730626))) (q (q (w 0x11b429084bb0582 0x119c21882d308d6 0x141438840f58a06 0x10261af838a86b3) (w 0xc040038a050de1 0x12842e8861b065a 0x119c07a88210982 0x3d628085030a0a)) (q (w 0x543e5853509ed 0x13cc27b446785a6 0xb4c40b800b0542 0xcb417b846711ba) (w 0x141430d85030526 0x9b2233c0f50a02 0x1c42250c2a107f6 0x12842358529111e)))))) (q (q (q (q (q (w 0x1414169814701f6 0x140428180f50526 0x101a0a3c46709ea 0x23fc1c0440780e6) (w 0x187c197820f005e 0xac03c82a107f6 0x119c27a814714b6 0x101c281829305a6)) (q (w 0x1252015c50101ea 0xac34f41479126 0x3d414981470946 0xb4c28085050a06) (w 0x10fc267402b8482 0x5340a880da81eb 0x6cc294414782a6 0x9ac38841b388da))) (q (q (w 0x14dc0d9850501b6 0x9bc38841b38a72 0x3420d9c5050366 0x1c01a894901b2) (w 0x213425e837e81a3 0x51c4af83470c12 0xdfa06cc1b30a0a 0x121a107c4971012)) (q (w 0x73c068818105ae 0x3d41fd83430972 0x141403e86090a06 0x3643788347041e) (w 0x34628281470366 0x14fc07a86090ded 0x128c25e848e81b3 0x80c10585250a76)))) (q (q (q (w 0x1bc4304807d01ea 0x14140a380d101b2 0xae280802b001a 0x34624083110d95) (w 0xc8a06cc18908e1 0x24ec29e40f5845a 0x67c45f414784d6 0x100423482348367)) (q (w 0x5dc23142038eae 0x1c744218a5682ef 0x19e4394872d0e56 0xd7c17283c0841f) (w 0x1ca438d87170e4a 0xa4e02c88f2845b 0x216a169c05911e1 0xa4c16989030c36))) (q (q (w 0xd2c120831f0e42 0x90448f82548527 0x144c35e85d10e22 0xacc15a82cf0a72) (w 0x1d5c37489810562 0x1c841698401080a 0x906149834b0482 0x19fa158c2970bad)) (q (w 0xac615886e9089a 0xc5c189818905a1 0x6261a589350562 0x23c41da812d0d3d) (w 0x1c8414982410312 0xbf215ac29b052e 0xac437642d18a1a 0x62447882d1056a))))) (q (q (q (q (w 0x1c841a582930482 0xb0418989748313 0xa4e4db869e8483 0x1c28184ff0ffd) (w 0xc7c3ff42b18012 0x1c8a15ac009000e 0x32160c72b117a 0x132c49642d1825a)) (q (w 0x1c641cd8957082e 0xb7438e83d50766 0x6ba169c1910e52 0x207c0b6872d0a02) (w 0x6ac4538a290292 0x195416984df114a 0x23c03e80b5017a 0x14417f8725078a))) (q (q (w 0x178c2e2408f8626 0x131439389530916 0x48c03683290c62 0x207c0fc872d013e) (w 0x22440a781b9036a 0x137c04781ad0352 0xf1416e871d07aa 0x14417f81910e4a)) (q (w 0x173c22a406d8626 0x25f4149802d00da 0xa3439583c50e2a 0x105c2e4858d0a0e) (w 0x140405e82130e3a 0x83a047c3d50a1a 0x23c12e81190692 0x1c54390832f0842)))) (q (q (q (w 0xbfc283850d0a02 0x83a047c0bd0626 0xfec48183f904ba 0x23c15c82b312fa) (w 0x1c5439087110de2 0xbfc283850d0a02 0x20a41e281230626 0x23e18982ff063e)) (q (w 0x23c38883fd0de1 0x1352047c507078a 0x5b6407865b005a 0x6b638a87110de2) (w 0x33406483fd0d89 0x141c45441f98a12 0x22aa107c19d07fa 0x13fc26e8a4d09fa))) (q (q (w 0x14c2149c07d0a0e 0x22b439683ef00da 0xc7c38a87210056 0x27b420b402b87aa) (w 0xbec39683f30e3a 0x20b430e802b0e4e 0x4642f588850cf2 0xb7423e83d501e6)) (q (w 0x228421489091156 0x1c843918513149a 0x1ca412d819104ba 0x135436280a10526) (w 0x5b439281f912fa 0xd54425807d041e 0x23c275402b8e2a 0x1cb2036c7150e42)))))))) (q (q (q (q (q (q (q (w 0x160427c871d0eae 0x19e4036871b147a 0x1cac38a87210232 0x74c13d406d8a02) (w 0x16d40e7808f8aae 0x1c6c29989d708a6 0x84c2e9806d1156 0xa4c394802b0a02)) (q (w 0x135412e86550142 0x1c640b680bd0d8a 0x2d40fc820f12fa 0x1f438a83551096) (w 0x12fc0c181e68057 0x141c146845480db 0x12541a2813081e7 0xe6c20d40f781ee))) (q (q (w 0x2404393834b0e3a 0x20b42f880f70e5a 0x10a423e85eb110a 0x1c5439087290a26) (w 0x1c8c19986550e32 0x4c413481f081ef 0x13fc390818903c2 0x1cb427788348233)) (q (w 0x1c9c11e881b0e3a 0x1cac10985d30232 0x3cc39180f709fe 0x1c94243842b00da) (w 0x212c38a872102da 0xb7418881d30caa 0x1f404886310662 0x106c42289d680db)))) (q (q (q (w 0x1b438840f78736 0x228c03d81b50322 0x334060802f1452 0xbe003884b11fa) (w 0x1b603e810114c1 0x30603e880f0e21 0x1c7208cc82f077d 0xccc16e80e112aa)) (q (w 0x19e445c83310e36 0xc4505802f01da 0x9520c1c07d0182 0x23544d4835b09b2) (w 0xd2c0f3814f1336 0x230404881830842 0xc4505815d033e 0x306388807d0182))) (q (q (w 0xccc1a581130e4d 0x13fc0e2872a8307 0x20bc1de835f0e52 0x60c38e84190b8a) (w 0x18c41bf89f90e5a 0x1c8419980910856 0x6c36187150e3e 0x3b433c8a3d01c2)) (q (w 0x73c15b87190e36 0x1c9415c872300fa 0xc403d8251049e 0x30400381010a66) (w 0xa1a0c1c02f0e22 0x122c394872709fe 0x234423e847b0852 0x27e41df872d0b7a))))) (q (q (q (q (w 0x90418a82dd0a82 0x93c0c185d1065a 0x1c8c03d81cf0322 0x19e415b82b90062) (w 0x3b438d8533147a 0x30439287110202 0x1c54003802f01c2 0xac388402f80fa)) (q (w 0x4341dd402b805e 0x15942dc80d5045a 0xd7c0af85b50b5a 0x1ca439582130ba6) (w 0x1c6432a85070a02 0x1c6c392871705ca 0xe2426f84ac805f 0x1cac10985d30aaa))) (q (q (w 0x30638c86550e2a 0xe2c086c96b14ed 0x13fc394835f0852 0x1c8c15580c102bf) (w 0x1c643928191005e 0x324050816d04b6 0x4b409180b509aa 0x1c5438d871106aa)) (q (w 0x326007802b0e2e 0x1b7c09181ad12c9 0xac00780c901f6 0xd5410788588193) (w 0x32606486c50e22 0x1c5c28382b5005d 0x95c4c385b4805f 0x84c2e984db0712)))) (q (q (q (w 0x1c3ff82b112ca 0x182a0c1c7190012 0x15942d280d70106 0x174c1c485b50b62) (w 0xb9438c86550426 0xaac0c1871b02be 0x5b4392802f0e46 0x2d400387170e2a)) (q (w 0x1c4451481d30e32 0xb431881d10322 0x48c096812f019a 0x46c016c0c90056) (w 0x75c0be402f8cf2 0x14c22b822f0072 0x1704393856b0632 0xf9c131842d078e))) (q (q (w 0x1b0c389871f0e5a 0x12244fc40398e4a 0x20bc442842d08f6 0xf54029408385ca) (w 0x9ec2e9822f134e 0x195436187130e3e 0x137c1fb851a82bf 0x269c29f872b0ba6)) (q (w 0x1c4c1ea83e107ca 0x1ca20bec1fd0d86 0x11ec214848913c2 0x13c4289418388fa) (w 0xf541c989a70a7e 0xf04216805906ae 0xe40c185eb0ae6 0x65412782e501b6)))))) (q (q (q (q (q (w 0x23040e687250322 0xb6a01cc72301c2 0x10ac25d8757083e 0x24ec13581470a7e) (w 0x1c5439080db03ce 0x10840258756828f 0x234c51780d90097 0x51c0a781dd11aa)) (q (w 0x3660e087150e42 0x51e13d822f00a5 0x10b42e085570ad6 0x36439683e704c6) (w 0x1b0c389871f0e4a 0x9ea06cc1d30c62 0xaac12e844b0fea 0x11442e9871904aa))) (q (q (w 0xdb42138431085e 0xe40e981c101b2 0x57401280310e46 0x1c38b815702ce) (w 0x195431880e10036 0x5f42f940318e36 0x57c0c182610bd6 0x18342b4858705ca)) (q (w 0x98c0a340398106 0x115c07940d987ce 0x1c64531851f0546 0x1ca439585d30426) (w 0x3ce28385010a1a 0x12242d089f9071d 0xcf425a82a30c16 0x7840c387270066)))) (q (q (q (w 0x3cc39180390a86 0x17c430680d90e5a 0xb9404185870ad2 0x64412781d30e4a) (w 0xc40e881cf101e 0x195438881010e36 0xbc097812d0c62 0x32400d802d01c2)) (q (w 0x1b0c389871f0e42 0xb633c802b0e2e 0xa6435e402f823a 0x76415f82cf0e4e) (w 0x29c13d839303a6 0x143412c825b04ba 0xf541ab89388063 0xccc15184250726))) (q (q (w 0x17ac2d38111064e 0x10a438b82e514ee 0x227c28687230e4a 0xecc38d819f0706) (w 0x16408f805d0322 0xe6016802b0e22 0xcf429c89810e4d 0xafc45783250e5a)) (q (w 0x217c42483d50546 0x161c2c482cb0726 0x96c018825d014e 0x17402c803904b2) (w 0x47c03b80710d8a 0x1ac318802f0e22 0x1cac1c1889f005a 0x143409685030ba6))))) (q (q (q (q (w 0x264a018c02b0e2e 0xfc4396860f078e 0x1c941ea842107e6 0x109418884348073) (w 0x6540e180390dc6 0x25941b280a704b6 0x1dc03886c50e2e 0x1ac318802f0e22)) (q (w 0xc40158679005a 0x43c01b808a8073 0x15742dc83c101ca 0x16a42d083e107ca) (w 0xde172832307fe 0x14d410182050a25 0x6540e189950956 0xccc21287150e42))) (q (q (w 0x5da041c33d0e4e 0x139428f827b03aa 0x140439582130ba6 0x7a415584d10e46) (w 0x155c2c6824704ba 0x16ec12c825b12d2 0xf541dd80830b82 0xccc19b833d084a)) (q (w 0x1c6c1af82e5006e 0x1c4c38f87250072 0x25402e87170d86 0xc438c812d0caa) (w 0x19e403586310e22 0x1c403b86c5005e 0xde264802b005a 0x174c42a808f0c0d)))) (q (q (q (w 0x109c218845109a6 0x7a41dc835f06da 0xdac22881ca8073 0xf341f98275076e) (w 0x7bc05380390e36 0x67c1e8865b04ba 0xc438c812d006e 0x1dc362802f0e22)) (q (w 0xde015802d00e2 0xb6201cc36912c9 0x163423d851f0582 0xc9c2d085a30bca) (w 0x1c9401c871b05ca 0x6440cf81c30556 0x1c8c39582130ba6 0x1c5c28384ff1392))) (q (q (w 0xda041c71900ba 0xc4041872900b2 0x1b14017812d0e22 0xac016807100ee) (w 0xcec22f402d8252 0x275c422841b0b02 0x14fc2018710805f 0x236426f83bb07aa)) (q (w 0x246c44a89190e5a 0x1c7c32a85d3016e 0xc6395835f0d86 0x24fc49e80e303fd) (w 0xc4092867907ba 0xa9415685010e56 0x16344d689d90e46 0x172441e882f0bfa))))))) (q (q (q (q (q (q (w 0x1b0c389871f0b8a 0x27aa017c02f06be 0xbc20d84170676 0xdb445b83fc805f) (w 0xcec4ef87110e4a 0x4ac33c863107ba 0x1c8c3138655024a 0xd7c017816902fe)) (q (w 0x1c7401587170772 0x16fa017c4c9005a 0x4041e983cf06ea 0x244c38882dd00ba) (w 0xe0c264885f0642 0x241439240318556 0xe2c05d865b003e 0x20ec2ec8095014e))) (q (q (w 0x213c2d180771056 0xd5c16e80bd0642 0x40445586e307fa 0x1c5c15586550992) (w 0xfa42b087110056 0xc42e2841907aa 0x4ac33c86310676 0xe5c3918655024a)) (q (w 0x1c4c38f816902fe 0xb438e802b0e2e 0x116a00fc02f0e36 0x213c1e983cd00ba) (w 0x196c4cb809f014e 0x258a01bc10107a2 0x153422b859909c6 0x71c17082e908aa)))) (q (q (q (w 0x96c36682a3054a 0xd5c053805d070a 0xa344b280950dbe 0x18401b87250ffe) (w 0x1c7c388810107fa 0xe0c26486c30e26 0x1404395883d10be 0x106c2e280310e46)) (q (w 0xbc38d833b003e 0xac38b802d0e3a 0x5b408187fe803f 0x1c44080884f07fa) (w 0x1c6c00f863100d6 0x13240158715005e 0x8c4318401f8706 0x254450b81910e4e))) (q (q (w 0x20bc46885c508fa 0xb94214842d0b7a 0x1c6c1b683dd0e4a 0xb438e87110202) (w 0x1c5c2868723085e 0x48c07080070056 0x1dc00f8719019a 0x19e40768710805f)) (q (w 0x1dc0668123005e 0xe9a017c01f0e32 0x1c9412c853d0852 0x1cb438881b304e2) (w 0x171426f81af110a 0xcec393841b0ffa 0x174c318817f047a 0x494093854f0caa))))) (q (q (q (q (w 0x10bc264802d0e3a 0x143439188c70e56 0xac38b801f0e32 0xd9c4554031805e) (w 0xde1ea83dd0e36 0x233438d836d0221 0x171442f86cd05ba 0x1ac31880370832)) (q (w 0x1b14091805d071a 0x1c441aa83fd03f2 0x10bc01780310cf2 0x1c5c264801f0e32) (w 0x7e016871d0056 0x302017c5b70b99 0x285409180b50142 0x1c6c201802f071a))) (q (q (w 0x37c0cf87250072 0x3c07c89c903ee 0x142427f88430e3a 0x141c39182ab005a) (w 0x227c01587170e52 0xa5c02d402f803e 0x942398093024e 0x73c26386c502ba)) (q (w 0x184c11881e3033a 0xcec19c86310e4e 0xac38b8333071a 0x13fc283802d0e3a) (w 0x96017801f0e52 0x1c941b0842706d9 0x250c33c82e507ba 0x1c4c38f812301da)))) (q (q (q (w 0x210c395871d0d86 0xaac016850909fe 0x1c5c39485070e46 0x9400f889f0056) (w 0xbc36280770e36 0x1c7449880b510b2 0xb428484ff1086 0x1ca428387230556)) (q (w 0x7c44f802b0e2e 0x1dc3624031804a 0xc40178859109e 0x210c38e80251496) (w 0xaac016850909fe 0x1c5c39485070e46 0x1c4400f889f0056 0x96195800c803f))) (q (q (w 0x159c105833f0d6d 0x92015c16302b6 0x88c12d402d82c6 0xae01581b7005a) (w 0xac0b187670611 0x32012c163004a 0x6ec2b3402b90b2 0x9410581cb143a)) (q (w 0x82c2828248805b 0xc6172837c805f 0xfcc1bb89bd05fd 0xc43d28965096e) (w 0x8c3d9812904ea 0x212c3bf812300ee 0xe7c3e7802d049e 0x8ec3eb87df0a1e)))))) (q (q (q (q (q (w 0xbc0a481851106 0x19a400685110f26 0x1f743b380dd0416 0x32016c02b0a16) (w 0x92c2ca81d100ee 0x94016822903e6 0x10a4253402d8056 0x1f3c07087d705ca)) (q (w 0x21ac091880f0efe 0x7cc2ca807700f6 0x1e941af802b03d2 0x14443c9802d136e) (w 0xbe012850b0fba 0xbc01bca0f0451 0x1652017c02d004a 0xac0f982511446))) (q (q (w 0x261404c87e08057 0x1dc34887a5011a 0xcac0768101073e 0x141433482570fbe) (w 0xac114822b01ba 0x14443c9802f033e 0x142c3ee87c3001a 0x65a012c02d004a)) (q (w 0x31c06585950656 0x1ada015c6b7004a 0x8840e8802700e2 0x9e01287670056) (w 0x1d9c0ce87bd0d6d 0x14ba012c027004a 0x21b2013c9d906be 0xce43fd402b84e2)))) (q (q (q (w 0xbe1998a72805b 0x1eba01cc1dd0d35 0x27443cd405990ee 0x102202dc7b50f12) (w 0x9bc25240618556 0x146437e4083880a 0x1c2c37d87070e0a 0x194c13386fe8117)) (q (w 0x1ed402c805a811f 0x16e039887080b3 0x1bfc04786210b5d 0xcf419240738df6) (w 0x60444780aa8127 0x21ec514813c813f 0x19da050c07d039e 0x1bcc07080ed1252))) (q (q (w 0x29c282866c814f 0x40437e85110df6 0x3da053c4130de6 0x194c02886fd0fde) (w 0x30c4bd86fb034a 0x48c40c80b50196 0x96412b81f3108e 0x1be438586f3014e)) (q (w 0x1cc05a8484817b 0x306282804680e7 0x30c09180790a1e 0x32428880728193) (w 0x1bcc13884130e16 0xbe44bd848480e7 0xfa064c6f30a22 0x143c09180790a0a))))) (q (q (q (q (w 0x1cc37e80c90186 0x29c37982710826 0xfe38586f9017a 0xcb415182dd14c5) (w 0x8a41cf818b0066 0x249c28281610e1a 0x1bcc135826f049a 0x27544ad403381c2)) (q (w 0x27541d14073906a 0x20d4379862b0106 0x29e38186f70ade 0xf5416e89bb0849) (w 0x18142b983bd0782 0x10a405381e909a6 0xd7c01980730e0e 0x211c36082eb0df6))) (q (q (w 0x3f407c86fd12f6 0x194c38580e10202 0x1bdc2b78835025a 0x1bcc28787050e06) (w 0x29c41cf808a8067 0x25ec37d859f0e1a 0x48c40c80b50a0a 0x95c0f481f3108e)) (q (w 0x1bcc287812d0ca6 0x211c4b840738066 0x22e37981f30496 0x29e091802112f5) (w 0x25ec05483f3075d 0x29c428884711ea 0x9bc045851104b6 0xcc039826b04e2)))) (q (q (q (w 0x1bfc096856f106a 0x1bdc38186f9007e 0x110a019c50b0de6 0x2a1437d870d0606) (w 0xf9c38285110a0a 0x19dc285870b0e1e 0x38408086fd01da 0x143c00686f30de2)) (q (w 0xf6c37f403f8de2 0x23c301407392f2 0x26fc1dd408b8dfe 0x2d44eb85ad0b72) (w 0x1bdc2b7883506be 0x19dc51683e70e06 0xbe437e808b0252 0x2d438786f30992))) (q (q (w 0x211c4bd80cf0df6 0x1bc413286f1018e 0x1c3428780228117 0x16ac4bc86ff0a0a) (w 0x211c0ef81f302d6 0x22c4a4812300f2 0x22e37886f70de6 0x48c03c8583108d)) (q (w 0x22c09280c31292 0x1be437b8033007e 0xce00686f30de2 0xd7c2d7848d127d) (w 0x23540f3403f8736 0x7c006407984a6 0x1092053c0330117 0x297c2f7840f059a))))))))) (q (q (q (q (q (q (q (q (w 0x282c03e8609019e 0x144448640bd8772 0x1d0c45388f102ca 0xed2064c07d1266) (w 0x9447884c10a4e 0x187417d80c90a22 0xc04417829b062a 0x184426b83bf147a)) (q (w 0x2f4425812d01c2 0x42c295807d0772 0x11d448382dd1416 0x141448781e68193) (w 0x6541288a6d030a 0x152c03d8315039e 0x1e7c51e830102c6 0x241c03e810110a6))) (q (q (w 0x1cda066c84b0c22 0x184406688a70742 0x33603e86091096 0x101c0e884490e6d) (w 0x33452f804f0042 0x1f430484750192 0x101c52f40c9920e 0x1f430480cd0f46)) (q (w 0x203c0b1885281bf 0x15f452f87371096 0x1f430480df05de 0x396059880e81bf) (w 0x243443482991299 0x39449985110a1e 0xbbc1788a5f1096 0x42c295807d0c12)))) (q (q (q (w 0x3ce1dc89071416 0x14e02981d701b1 0x170400d85570ad6 0x3e433383bf0bfe) (w 0x2164425812d01c2 0x1efc3728761017a 0x1f430480f30e82 0xb74131810b0a56)) (q (w 0x2f606480df120e 0x18cc1778a5f01c9 0x182406480bd0c86 0x68443540bd80fa) (w 0x18240678a5f11d6 0x20cc1e040c980fa 0x137c1af82dd0a62 0x14441c087351142))) (q (q (w 0x42449980a50136 0x143c31385710e6e 0x142c41a87450486 0x38421184210e7a) (w 0x1824064884b01ca 0xd2c1a0852b00fa 0x3ec2888a4c81b3 0x182452f884b0bfe)) (q (w 0x61453640f380fa 0x229c0ca825103ce 0x212c0b1807b039e 0x3de03e860914be) (w 0x3ce07b850f01e5 0x18cc3a081130e85 0x235c110807881ef 0x28407e819d00b6))))) (q (q (q (q (w 0x3c07b807990b2 0xccc1a580d901e6 0x3403e80a7017a 0x286131810b0066) (w 0x1e6007807d00f1 0x20f439a82a30875 0xfac49083cb016a 0x3fc17b809d0be2)) (q (w 0x1d0c43a81d91202 0xd2c03c86330e82 0x3405380330666 0x23c403c409d87aa) (w 0x33c4358737121a 0x282c0668021080e 0x1f40538007013a 0x2761ea8033001a))) (q (q (w 0x297c079834b0199 0x1f430480a7013a 0x15c204ec033001a 0xd041a588750c32) (w 0x11d406480df01ca 0x29c05083e7013a 0x14ac019800d00fa 0x216c4b9409d8216)) (q (w 0x1e4435834b110e 0x324094867b033a 0x182406580cf14be 0x274295800d00fa) (w 0xa1a03cc033014e 0x152c1a5894f0a0a 0x3e42cb80f3147a 0x19ec42c80e50202)))) (q (q (q (w 0x27403c884b0252 0x29c006807d0a56 0x14141da40798066 0xc0426b829b11e2) (w 0x3cc51e85ff129e 0x1444072810101f2 0x1f4096884b0c12 0x79c1398924813b)) (q (w 0xfcc1e4846f116a 0x73c4538a2100da 0x240b189330a22 0x142c03e81291096) (w 0x1aa426f83808143 0x16341a588350846 0xa8c2dd8a0b05c6 0xb7411983730782))) (q (q (w 0x22843a3882506be 0x1cdc28885050e6a 0x17fc0f280a50136 0x142c3a2850f0142) (w 0x27439e86570e92 0x38403e812d0c12 0x1444434409b9096 0x13449087f110d6)) (q (w 0x212c04d8007009e 0x1e34450404d80fa 0x1f43048226809f 0x25ba026c04d019e) (w 0x13204dc0fd033a 0xcc00680a700f2 0x674224805a809b 0x18240538a5f01fa)))))) (q (q (q (q (q (w 0x16e019800d00fa 0x1e603e860914f1 0x1e4490802f120d 0x16c39c87350d66) (w 0x29c05a80cf0186 0xbe0268033001a 0x79a01ac0070069 0x7ec240814b097a)) (q (w 0x229c510857d00da 0x58c4998a6d039e 0x18643a380230012 0x143c01a850b0a0a) (w 0x1f442580dd024a 0x8f424b8742806b 0x1d1c3a482330a82 0x1d1401f850507b6))) (q (q (w 0x143c453873f0a16 0x4542ff873702c6 0x3ac07480ef022e 0x1cd401a81310cae) (w 0x1ce403e884b0c12 0x29b201ac5110c66 0x58c03d80dd04a2 0x3e407685ff0262)) (q (w 0xbc425803510b2 0x3403e8609014e 0x73a017c04d0066 0x21ac0b280210122) (w 0x32c0678a5f009e 0x1842010c07d0c12 0x1aca01ac4610122 0x19ec39b88310a22)))) (q (q (q (w 0x58c0a18a350d2e 0x141400c403f81c2 0x4640f5404d8d2e 0x1a1c1bd84170b8a) (w 0x424106820b01ca 0x1414036865f0492 0xfc0708a6d0a16 0x182403e884b05ba)) (q (w 0xbd4084404f8012 0x197c531405b80ea 0x14143c4879b0f6a 0x4042858251009e) (w 0x240e880e100b6 0x212c16e803f009a 0x13415b860900fa 0x282c287884b0546))) (q (q (w 0x76c04881e3120e 0x49c095812f0c46 0x84425807d006a 0xb7453d40358c12) (w 0x73c0b28163007e 0x4bc0958127006a 0x1f401780211096 0x29c019800d0c12)) (q (w 0xf5424485e88043 0x26143c2853f0a92 0x8342148783073e 0x2343bd85050cba) (w 0x143c1af822b01ba 0x944127878114da 0x58c0e8850b0322 0x3b43b985ff0d02))))) (q (q (q (q (w 0x1d2c070810101f2 0x1df428887710ef2 0xcc053873301ca 0x340918021001a) (w 0x130c1a98424805f 0xd614d82990816 0x91c13d81d50751 0x11e42f685e70aae)) (q (w 0x2a41af80350912 0x1dc436887770ee6 0x1e04214825d0456 0x64432d877d0a16) (w 0x1ac31c80dd0386 0x4a42d5804b02de 0x14143c180230756 0x1d2c03b85110586))) (q (q (w 0x223c055818d0316 0x1de410c8889036e 0xcc20e850f0ef6 0x1ccc07c81f3012a) (w 0xfe00680a70042 0x1b8c136847f0421 0x4a42d5804b007e 0x8c0c6818b0756)) (q (w 0x223c0db87830156 0x142c44485050432 0x7cc20e850f0586 0xbc03b86d301f2) (w 0x1ccc28887790e96 0x29c019800d0042 0x1ccc019800d10b2 0x26c399402f8042)))) (q (q (q (w 0xbc06580c70da6 0x840068033014e 0xa8444083508043 0xce1cc8416805f) (w 0x1dc01fc0cb0245 0x8fa027c101009b 0x2694379405b81fa 0x1d64b4802080db)) (q (w 0x9da03cc8070041 0x1044010407b8636 0x25652980208123 0x148a04dc8050041) (w 0xa0c032409d81fa 0xd601a821080cb 0x1dd2011c5150045 0x1c404e40a1820a))) (q (q (w 0x2960828196813b 0x3d419282070f0d 0x131435384c0814f 0x2f6488849901a2) (w 0x32632b82330e8d 0xc9a05ec0bd070d 0x1d22066ca7713ca 0xe2067c67b04c6)) (q (w 0x202c1e9403983c2 0x21144ce40d1879e 0x10a42fc40d9931a 0x13ec24940df8556) (w 0xe8a074c2970532 0x3a40de808313fa 0x9bc2a084a31336 0x26bc28284fb052a))))))) (q (q (q (q (q (q (w 0xc7c0104083829e 0x3ae282849e81d3 0x3ce137814f0c95 0x1c1c37d89890df9) (w 0x144454289590e0a 0x141411181cb0df2 0x12240de81b904aa 0x20c1f9826f01e6)) (q (w 0x142c28780e901d6 0x22bc28286488107 0xd7c1dd882f0c3a 0x18ec172850b0c8e) (w 0x98c1f386310a22 0xc14186847681d3 0x5e40b8844681d7 0x1d04214873e81e7))) (q (q (w 0x125c4a0838681eb 0x9740ec827a81ef 0x137c09786870c82 0x18542c582331232) (w 0x169c3454103895e 0x11ec26385eb0666 0x100401a84890952 0x6440e1818d0536)) (q (w 0x1a412d82490152 0x233c13c89850faa 0x1a3409685110a2a 0x107411581f30252) (w 0x142c3e8812300ba 0x1f3401082e50772 0x1c1400680f90552 0x1f4a054c73f0e46)))) (q (q (q (w 0x1c8c05481058a0a 0x8ec03d82108153 0xd940c783f30bf6 0x24ac4b2820b04ea) (w 0xaa405487a10b0a 0x3e40f981230a16 0xc7c3af858f083a 0x216439185110042)) (q (w 0x3439f87050252 0x6441a684c080f7 0xa3c0e8803d05aa 0x1f3c15184571466) (w 0x8cc0818a630a3e 0x4bc0968665119e 0x16f446885730fa2 0x3841e085bb0b1a))) (q (q (w 0x58c285886f0246 0x1e8417285110f1e 0x3943e68021009e 0x1c14006807b00ee) (w 0x414391873f0106 0x98c029403d8e46 0xf43ea405387ce 0x17042ab856b00a6)) (q (w 0x1f3407082e50782 0x39409187a110de 0x6c03b804f0a16 0x1904094868d00f6) (w 0x1b843ae87bb025e 0x1994288878f0042 0x3439f8705025a 0x2a0c3c5403d8e46))))) (q (q (q (q (w 0x10dc219879d0f8a 0x1ee04b889c80a7 0x142c0fd40978402 0x32c2cb40a98452) (w 0x1ab43d74103818e 0x194c144870c820b 0x7c37841098cee 0x34088c50f021f)) (q (w 0x203c03b81408227 0x45632d82a911c2 0x2dc05c82e701cd 0xd7c2d7893d127e) (w 0x4a437f808f0173 0x42c010850b0e16 0x49432986bf0dea 0x26b43a2408f8df6))) (q (q (w 0x144428588250e6a 0x10642e2883d0a0a 0x49439c83db0676 0x8409386330252) (w 0x1c44089873f001a 0x197c023805881cf 0x7a41108505022a 0x49442b825b016a)) (q (w 0x4c0ce81290b22 0x11e28880ed000e 0x1661ed81290db5 0x30205cc39b0171) (w 0x39c076812300ee 0x197a060c00d0226 0x1e243da80f10a0a 0x4a41b680c10f62)))) (q (q (q (w 0x142c091862700ba 0x11c2888021063e 0x3b409283b90226 0x185a060c00d01ce) (w 0x170c2c982e500b2 0x1b9c1b6850b0556 0x2d406380cb1192 0x11c010831f0182)) (q (w 0xee4006811301ce 0x166206825a808f 0xf6c05c850b0fa1 0x1d743c780210f5e) (w 0x199409481130dc2 0x22c2888047024a 0x11e089800d0216 0x1d603a88b313b5))) (q (q (w 0xea407981d704f5 0x176c12380e900ae 0x16ec11885570ad6 0x6440d885c10b7a) (w 0x24dc1dd8559004a 0x98c1f3800d12da 0x15e01082e50852 0x17942ec83b108c9)) (q (w 0x15ec2d085a30bc2 0x1741ce839f064e 0xf8c21481230062 0xaac1af807507be) (w 0x22e006802105ca 0x170c2c9835f00ad 0x4cc2bf836d0a16 0x163c46486e700de)))))) (q (q (q (q (q (w 0x44c010831f0772 0x15e00680cb018e 0xc2412d82210391 0x4c038819d01fa) (w 0x40a009c00d0196 0x14ac006801300ae 0x15cc1dd4013808e 0x15441af82e50c0a)) (q (w 0x163c41385930b86 0x48a02bc1e903e6 0x16ac4478229038e 0x189c1b6805704b6) (w 0x8418f83b90a16 0x167202bc00d0a22 0x142c2c9831d0a0a 0x15c07080f9104e))) (q (q (w 0x3428880470226 0x98c1f380130a56 0x1abc1af87d880af 0x20bc424842d077a) (w 0x74c13d85870b12 0x8a4282822b039e 0x58c28585110042 0x384006807701ca)) (q (w 0x1bc12881d080df 0x1dc0b1826307ce 0x14ac006801300ae 0x3402b80770246) (w 0x19341bd40578026 0x341dc80750116 0xaac33e86890a56 0x1a3c01082e506be)))) (q (q (q (w 0x142c313869306da 0x1a0c42c831f0772 0x84346800d0a22 0x104274807a80df) (w 0x29dc1c584cd09a6 0x234441d8247064e 0xf042de85bb0b4a 0x1a3c1af82e50852)) (q (w 0x1dc28580e50d26 0x1bc070805b0036 0x19cc33e86830556 0x4c42c80570d1a) (w 0x44c00680210a22 0x4e006801f008e 0x138402bc5050e8d 0x4c388850b0e8a))) (q (q (w 0x1be096882480b7 0x1d1401989ad0e72 0x144428587470e6a 0x189441e882d0a0a) (w 0x8402d85310c3a 0x1c44089873f001a 0x4c06783b910ea 0xc92009c0470a56)) (q (w 0x236409182a700ba 0xef41dd80e101c6 0xabc29884e71502 0x171c42f882f1092) (w 0x18bc19d84190b8a 0x1c2c096812b0dfe 0x3401080c30a16 0x1c0408987050de2))))) (q (q (q (q (w 0xf9c29588730d7e 0x422023c0130cee 0x11c3788505145a 0x11e00989590026) (w 0x23c023801300e5 0x1bc402385df0706 0x2512009c00d0026 0x29dc3724047901a)) (q (w 0x1eda02dc1370276 0x97418440198032 0x244c2d4855704f6 0x10743e887950456) (w 0x3e4394850f0a22 0x1ac3c085931516 0x17403e807700e2 0x1da418440738ed2))) (q (q (w 0x24201fc729007e 0x1ca03ac233073e 0x48c039c06b089e 0x1c2c05287290f7a) (w 0x1e9c3a2825b0ed2 0x1ee00687e50026 0x1ef411480730119 0x1c2c394819d02b6)) (q (w 0x1ec03480ab001a 0x1f1c12b825b036e 0x164a039c7450ed2 0x19aa03dc07700e2) (w 0x2d406187e300ea 0x1f4403d81230a0a 0x14440f987950a1e 0x1d14006870b0e52)))) (q (q (q (w 0x1ec1c8407380e6 0x3f438587290b26 0x1d140518251001a 0x23203ec07300eb) (w 0x29b43f280e50132 0x1ec00980cb02c6 0x1c2c39487a70b26 0x3408080fd01f2)) (q (w 0x1cc25787450f8e 0x180410e407380fa 0x1b7c0db888f0386 0x25943ff825b083a) (w 0x4c3d3892b014a 0x1444010831f0fca 0x1cc3ee800d0e52 0x1f63a2870b0cb6))) (q (q (w 0x1e9c2d082e502e9 0xccc244826d1226 0x131c26182350096 0x8c0c6818b0f6a) (w 0x1ec3f182290586 0x7840ad805d00ee 0x1ef410e81230a0a 0x96c04e826f0322)) (q (w 0x1f4403e806904ae 0x1f1c32d87d90a1e 0x1e54010831f0ed2 0x1f7400687290a22) (w 0x1a6385874500e6 0x11ec03ec3d50bed 0x1524172853f0912 0x1f640c8824f041a)))))))) (q (q (q (q (w 0x1f9407281d1011a 0x4c52f816314da 0x3e43d3807b0b26 0x1a4070810101fa) (w 0x1da43e3870b0e52 0x1a600687450042 0x92c0e6407580ea 0x7b403d8039007e)) (q (w 0x343a287c703e6 0x1cc3ee807500d2 0x8a01cc70b0e52 0x24a01fc16302ca) (w 0x7cc3954047808e 0x1ce2c8872a80d3 0x265c026c04d0019 0x1ce12c800900e6))) (q (q (w 0x1a603980690b39 0x1a44fb809d0019 0x67c034c25b0f92 0x1d6035812280e7) (w 0x3403dc07703e9 0x4a400c407380e6 0xc9a00cc5ab1426 0x17ac3d485a705ca)) (q (w 0x12243278479111a 0xdc41f6804b006a 0x2ac0c6818b0032 0x70c0e388890416) (w 0xb0c21482ab0322 0x9e401c87d300d2 0x1e5c06e850b0a1e 0x7cc288841d018e)))) (w 0x1c403d859d0e56 0x8418f800d00ee 0x1f6c3b687c900ba 0x1980e6))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(6,158),(8,1026919682631073931),(9,1024091),(10,1026919682631073939),(12,1116995523670302840),(15,12215247007),(16,78),(17,1035928528602734689),(18,1080966727188471920),(19,34760011924706101771714630),(21,1139513522008613021),(22,36574175471427284128694297),(23,596756016009297068013580206256),(24,3225274543752966592563240613109839),(25,1585333595798208599),(27,56826413428427738337034390),(28,1982578),(29,3122240455364105195389349438561857214248787978),(30,126458937917542),(31,824254950284402785),(34,986390583647101062),(35,34155991682703462462791694),(37,626467785988668796628127727752),(38,100617059254407),(39,8080516178032161185927),(41,1666464917665529957),(43,12483747960),(44,463043378348817688168171225222),(45,1630431714076123171),(48,103367400792108542871592982),(50,2332724718724998253256490438705158),(54,1139514621990125736),(55,9150598488136323686489),(58,788217356300238993),(60,436897547064320014),(62,13393331551860762992666),(65,1139534413333717165),(68,82215848109282772222312456),(70,68915671633582329186009230),(74,4169428084752198066198),(75,35363515423647907258122246),(77,284758551601751306392154980378),(79,68915671633577930871070874),(80,8929210537654111821963),(83,827014676889565655717609332750),(84,56221839838157080735432850),(89,56524034363536646295699598),(94,626470506330030860124707995828),(95,284758551638698843234070356047),(98,1085468127255675049),(100,136351925338169),(102,264948790447315183715521740814),(103,138550948626493),(104,8929210537655118545042),(108,34155954870290006558785615),(109,100067639132328),(110,1515673),(111,886401642377635721902182555727),(114,71031291808897981134061710),(117,1630361895557537869),(122,1053968769125081187),(123,76473450479738995382894798),(130,8486511163792654278743),(131,74961665921321318558793817),(134,12654948373607058366506),(135,1491103),(136,1892511),(144,10403111055),(153,80273610948643),(156,168228769128466),(159,873792345753075846),(162,14499591230488700059682),(170,9335061411529963667552),(172,161630893957126),(199,1035926881885814886),(201,1085468127255666827),(211,73148646149317538956542123),(212,1053937981860438154),(213,1053944578930204810),(223,1135037410910306460),(260,581900129672843494267743715462),(264,9335169527061367455956),(268,842274847426166938),(280,1085463728873529489),(282,72846340947976033335263408),(290,1761465),(291,3449203),(310,990912328840241299),(318,1058470171944280203),(328,2190765187496243285937433220562958),(349,1035945575865450695),(350,284757342233196325944452268058),(353,1035945575865442438),(355,26599578134329822517215302),(360,1843353),(374,827043686533867342118183862342),(377,1085496717980950733),(383,1053955576194228362),(387,1504253408134668358),(388,58639839069354977142194310),(389,1139543212648267957),(391,126941195970631135958482956),(428,2039994),(430,37783396492987540009615416),(438,71032730812578761746538634),(439,1089988771796639890),(444,12281905238),(458,900821640501395593),(466,8855419053355559501905),(470,74962293182692814099144904),(481,1085463728604979342),(491,7158178969948368552070),(492,58639802135330033620893830),(502,67706302975003145121497238),(506,76170628665970734161887404),(507,2454431560583041301546289728946210),(522,4169401058206027399182),(526,6899911046515867771027),(538,599233709292125307270466224332),(558,71032435610619941236367519),(589,12765664862997775466522),(590,5132063721132041249219137427275970),(601,7158160955549053804682),(630,1139543212648366256),(637,1117027414004367540),(674,14499438098204019736582),(675,14647012050793696149510),(676,139104060121269),(678,15089733908562725388294),(680,111829881547431942942285874),(681,3481969),(683,3547457),(686,3547409),(689,71032730672954527035113611),(690,3547417),(694,14499591248083033849922),(695,15101239470),(699,7261357683376656222094747609677830),(700,3219763),(710,3449209),(711,1035908187906162790),(722,3481935),(723,3514703),(725,9298001285247925452954),(729,3514711),(732,3416411),(737,1053922586415644778),(741,284757342233196325944519417870),(746,3383655),(749,3481959),(762,3088753),(773,12322906976431257542726),(780,1859767),(787,16242229475),(807,130305953980587),(808,684627416971264024),(813,1058448728716075162),(824,846824135369770964982606528599),(864,95667310641286),(868,102264380407942),(869,8707921672962785788108),(873,927821796849270862),(874,963869287847886934),(876,981864992377716826),(877,1008886590141939808),(883,824246153117778006),(885,15100919953),(887,1135006073687965820),(1013,196819561537603),(1017,9335169526511208620205),(1023,599233709255209296722970951818),(1031,1058448728514674830),(1038,1117015867253014617),(1041,1139543212648317130),(1042,1117010367815549017),(1043,963850593868234838),(1048,3579078226249221644314),(1051,102266662387880),(1052,16980418780),(1053,3449175),(1054,3383639),(1058,2892119),(1063,986391133402873998),(1065,842260551895662682),(1068,842269348257251467),(1070,1139534415481421978),(1071,3383631),(1074,2842967),(1075,34760011924706101771681818),(1081,138550143320125),(1086,846820508149126327687409426454),(1087,8634040080387332194393),(1090,3383659),(1092,846779546565034131),(1093,7158178974346951868550),(1094,1139534415481356435),(1095,102816753819802),(1098,13872496542212319518776),(1100,3416435),(1102,19949194714727321077628934),(1109,990912328639144095),(1112,35063091961364546388115530),(1118,13872496541113814548536),(1128,3481963),(1132,2028466290842674116885172300431366),(1133,8633913992245169840270),(1147,96218408665137),(1157,119859049332826),(1165,113643639274792352479641625),(1170,1139544861244612796),(1171,98967724851368),(1172,34760196392146838866862106),(1173,986391685037965471),(1185,3579064711052628934726),(1189,15100919961),(1198,123706736369680),(1200,1252084810592174086),(1202,8634062630277010899082),(1207,842273747041992855),(1213,824254399991963786),(1215,1053937976423866443),(1220,284758853980834210783664201807),(1230,12618036865563303231567),(1233,1657386792259280913),(1238,103367400792108542938767439),(1243,986391685037899935),(1260,12618090910408166268998),(1262,1139534415481241717),(1271,986403780672577695),(1283,120960977551507),(1289,623994626140594960057253593254),(1292,71032804599555056316268682),(1299,824239005419749478),(1302,11678187609),(1304,74959009283906837427200087),(1305,7305734908138730094727),(1326,12282347640),(1327,58639654547857848767987850),(1339,13355924648408021327914),(1346,136353804566617),(1347,1062978719843836079),(1348,8412557571359201657000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1d2201ac0a10ffd 0x142c01c40698026 0x1ce26484fa8073 0x189a03dc4c906dd) (w 0x1324108408b8992 0x2462648434811f 0x19c2049c4c90939 0x132405040998992)) (q (w 0x28626481a6813b 0x342051c4c90ffd 0x132402940a58992 0xd6264803480a7) (w 0x95c0aa823907d9 0x31c0f980f90056 0xae03b80710db6 0x1bf2055c1b107ed))) (q (q (w 0x1cda05cc70f0026 0x21144ec406980d2 0xce1ee83990066 0x8430285b31359) (w 0xd7c39f80f5099a 0x34619c89428183 0x2272071c4df0a39 0xb9436940e78402)) (q (w 0x3e4429849b0b86 0x143c00f40e981c2 0x3c61f98838803f 0xc22079c5050e41) (w 0x2a1c027809107ea 0x40401c8511124e 0x1c8439e831f0f3e 0x1bbc0108013001a)))) (q (q (q (w 0x5440a6843902a6 0x1d6c21e829f053a 0x9c28b88b08123 0x2fc1af842905ca) (w 0x63c36a87c10556 0xe428785110d96 0x54c0108721063e 0xa740a8814d0872)) (q (w 0xf5407987c9087a 0x244078879f1072 0x1e7c0838030804f 0x1f0401180cb009e) (w 0x2a1c0c787c90daa 0xe428785050a22 0x1cf406d8927001a 0x54c01387ad0042))) (q (q (w 0x10f40a8814d0872 0x4200ac015004f 0x9c0054011804e 0x13e01380928017) (w 0x8d2048c0271431 0x9c5444093804e 0x236013808c817f 0x27a025c0270095)) (q (w 0x9c05e409f804e 0x9e013802e817b 0x1daa017c0390e25 0x36e38983990a0a) (w 0x6440cf847d0ec1 0x1d9431a88d10462 0xe14068833b0b62 0x14443a680db058e))))) (q (q (q (q (w 0x9fc010872f0dea 0x1c4c14182850502 0x36e168800d0eaa 0x13942ba85790271) (w 0x1334269817302b2 0x176c44c844b0fd6 0xe7c1c285b10b5a 0x14443a680db0cb2)) (q (w 0x4142827f0eba 0x1dac38982830006 0x1414389850f005e 0x943a140018e26) (w 0x9603381228007 0x2aa001c0030e11 0x26242228a7709c6 0x1b1c3a080f50182))) (q (q (w 0x16c446885db0556 0x1cfc010835f133a 0x3dc185402f8002 0x2ae06c802080cf) (w 0x3d401780eb0c15 0x20dc0fe80670e82 0x22c379831f0fe6 0x16941dc80690556)) (q (w 0x844d685b111a2 0x18ca017c5150e7e 0x268c033c739025e 0xbc001845901b2) (w 0x154c1af8711001a 0x1cfc01089ad0b62 0x15a017c71100ae 0x18cc03583c3007e)))) (q (q (q (w 0x20f42e2841b0676 0x1bcc00687110042 0x1d40b18044807f 0x1c44006806b0786) (w 0x258409840578de6 0x48c00280ef0abe 0x1e402f805d003a 0xd8c05a80570c66)) (q (w 0x1ce401f83850712 0x8439f82ab0d8e 0xd7201fc001001a 0x208c02bc749019e) (w 0xc8417682dd060e 0x33a060c4750042 0x9ec28e825d13ba 0x168c2ab858d01b7))) (q (q (w 0xcdc03240f18b52 0x15342cd80c1066a 0x439d86c70042 0x3061ea835c80cb) (w 0x208c1e48749019e 0x19402f832705ba 0x17e39b802106ae 0x20f42ab860d01b5)) (q (w 0xd8c02f40658b6a 0x3240788065070a 0x236c28281d30e8e 0x11400d8163039e) (w 0x3439b87110246 0x14405240458de6 0x112c0ab805183a2 0x9f42d880f50bb6)))))) (q (q (q (q (q (w 0x31c08d8a5f0712 0x1cc43888045016a 0x1cfc15583830116 0x18cc09486f30042) (w 0x1cdc01f812d025e 0xd3c1d64045801a 0x15a02fc2ff052e 0x281a02bc3d507e6)) (q (w 0x1b24010831f00be 0x1bcc006807700e2 0xc9c0e980f080bf 0x281c13682dd004e) (w 0x32402b805f05e6 0x1c436483590e8e 0x4b4022805d00ee 0x1cc4379803f0252))) (q (q (w 0x8439f82ab0116 0x268a013c00d0e6e 0x32422c851f0bea 0xd6401fc0210e8e) (w 0x34097812d0c66 0xbc01380030e7e 0x34c09840458e22 0x3bc03180bb0102)) (q (w 0x14091855b0abe 0x2d400e80430a8e 0x254068836300ba 0x11439c80d9082a) (w 0xbc39b80270006 0x1c4400680210556 0x16000873f0d8e 0x2072017c5110e21)))) (q (q (q (w 0x1414021c00d00de 0x1c440178735000a 0x1c4428787110072 0xbe2878710800b) (w 0x3c03880ff00a1 0x1c44002815b001a 0x76402340458de6 0x48c03a805d0c66)) (q (w 0x11425980a901f6 0x1cdc013800308b2 0x1cd41af80430556 0x3401085110072) (w 0x140ad814b0e62 0x1d1c39f86f30e22 0xb401f8066808b 0x841af80270006))) (q (q (w 0x8ac3a3873f001a 0x1c4411c88250cae 0x1141228735000a 0x1c4401783590072) (w 0x4b401f8632805b 0x10c0558739025e 0x1cfc1ac85110e6a 0x1c440068003005e)) (q (w 0x2f4034402d805a 0x1cd402180270772 0xe428883590c32 0x52c010831f005e) (w 0x3140c981490356 0x1c4400286f3005a 0x3404e884e800b 0x213c0064027800a))))) (q (q (q (q (w 0x234453b402d800a 0x284017c5b10dfa 0x25bc1c481910332 0x3f437d8021016a) (w 0xfe383800d000a 0xfc01380310df9 0xaac00687070852 0x28b42b180210df6)) (q (w 0x3f401186ff025a 0x1444002800d000e 0x1c34287808b0e0a 0x6fa003c0390a0a) (w 0x2444db848310ba 0x140068021063e 0x1c3c43980c0804f 0x1400689251156))) (q (q (w 0x172c19e8002807f 0xfc05c86fd017a 0x1cc03d80270496 0x1bfc0f6856f0252) (w 0x17401480790452 0xc7c01281230c5e 0x144437d82ab000a 0x143c04580210e0a)) (q (w 0x1c360800d12f6 0x1c343298233145a 0x14fa012c0390a0a 0x20f41ea860d01c6) (w 0x24404c8867049e 0x38408080b90dfa 0x194c5168233004a 0xaac002800d063e)))) (q (q (q (w 0x143c38285110df6 0xe4282870d0042 0x252c37f4025800e 0x49437e86770066) (w 0x1e437f4027801a 0x213c096805d150a 0x94095862f004e 0x144437d82ab000a)) (q (w 0x1c34010850f0e0a 0x344bd80390a0a 0xd44274025800e 0x34010831f0202) (w 0x2a140184027800a 0x9438380270dfa 0xe4282800712f6 0x144437d800d0042))) (q (q (w 0x1bfa003c50f0e0a 0x1c3403f80230dd6 0x31c07c85050246 0xc7c0038009001e) (w 0x143c002800d0042 0x9c01886d8800f 0x4b41048a310b86 0x186401c8021023a)) (q (w 0x1b6c2c78511104e 0x143c28280190046 0x1dc002841d10b2 0x8a2004c007001a) (w 0x1c00281d104a2 0x2cc00680090246 0x1c002800d0012 0x21f4214810c8013))))))) (q (q (q (q (q (q (w 0x28c405185c30ea6 0x6741eb86e70b1e 0xc7c32d896f0322 0x1074288850f0042) (w 0x32c05a8005000e 0x141401c800d0186 0x170a007c009044a 0x28c422e82bd05ca)) (q (w 0x40442986e70b1e 0x141400780e101fa 0x2406580c30072 0xc7c2878007083a) (w 0x1e002800d0042 0xe4030886501d1 0x86c0908853101e 0x8418f80b50196))) (q (q (w 0x3400280fd000e 0x10405b80e68013 0xe2c2a884cd003a 0x20ec123832714ee) (w 0x16f42dd85a511a2 0x3a41af82e50852 0x214c09986510b86 0x1407c80fd063e)) (q (w 0x401082ab001a 0x13340208096801f 0x10a453b8551064e 0xd7c01082ab05ca) (w 0x14143ed401d8002 0x1c06e824510fe 0x2344123801c804b 0x4d42de85bb0b4a)))) (q (q (q (w 0xaac172809b0936 0x28ca00ec35f0042 0xb1409782bb072a 0x24a41f088d90f62) (w 0x9405b8867057a 0x1efc37286670d1e 0x3b40708245003a 0xdb4007801b0556)) (q (w 0x40407e84410116 0x8418f8005001a 0x1ec200ec00701ba 0xec1ee8643025e) (w 0xb9c333868f004a 0xef402982df05ca 0x16e444c805b0782 0x16c42d6856511a2))) (q (q (w 0xd7c00e80610b6a 0x3b407082450456 0x3f4220808b06da 0xc7c002800d0202) (w 0x400380dd0042 0x3ac248830e803b 0x51402a82e9060e 0x5642ba85450ada)) (q (w 0x2bc05880ad0592 0x354225844502f6 0x16942ed88d101ae 0x16d42d8883b0aca) (w 0x84155844110fa 0x242a012c0010852 0x1c06e8661073e 0x9e002800d0202))))) (q (q (q (q (w 0x58c006807711ed 0xc8417083f68053 0x16342d3851f112a 0x122423c85e70bd6) (w 0x14142a481910f52 0x8405f800b006e 0x10a436b80070456 0x232005c001000a)) (q (w 0x1eac041800b0296 0x97412f826304c2 0x1c115802904f6 0x34002816300ee) (w 0x17542bb400b8f46 0x106c4a185c505d2 0x6c010800b0f36 0x43d184290dae))) (q (q (w 0xe941e1863c8017 0xc6010831f0676 0x163428f889507ed 0x1ea424484790bce) (w 0x74428285490322 0x98c13087ab011a 0xa419a827b04be 0xc43cd812f0c7a)) (q (w 0x1c11580210016 0x34002816300ee 0x43d184290dae 0xc9c020847c8017) (w 0x5642ba854505d2 0x2214225844502e6 0x2c2c3885f0baa 0x10a40138025016e)))) (q (q (q (w 0x1e7434286610f46 0x3c00d801d0dae 0x8ac18f808b06da 0x40407e800701ba) (w 0x1104006800501da 0x400480210556 0x141402740098072 0xec05b88d9058a)) (q (w 0x15bc2b2812f0c5e 0xf8417386ff0b6a 0xaf449489ad07ca 0xaac115800d10ce) (w 0x1afc38086f70042 0x1c06e86530036 0xe7c52e40018002 0x2e00380dd0ca6))) (q (q (w 0x2c15e800112fd 0x2e437e86770072 0x38401080090d82 0x3b407c810101fa) (w 0x1c12000c00d000a 0x26000800d0222 0xf417288310f5d 0x143c3e687a10d1a)) (q (w 0x84065807701ca 0x14076810101c2 0x3f4513400b801a 0x3e006800501f2) (w 0x2c287803d0209 0x34004800f0196 0x6000800701ba 0x64429f807d14ed)))))) (q (q (q (q (q (w 0x2340e8826b041a 0x1e3c21480050042 0x143c01c87990f22 0x1dc0b1801301ca) (w 0x1bec41386e70f0e 0x3f408080f90002 0x34122800501c2 0x260268001800e)) (q (w 0x2e00680010245 0x2c063821707b1 0x243a78001000a 0x3400382450df6) (w 0x21404480028017 0x9ec05381d9010e 0x17ac2ab855d0b4e 0x843c38a770bda))) (q (q (w 0x1ac31d805d0456 0x644444825d0f22 0x1414124818d0432 0x1c40048827111e) (w 0x3412286fb0016 0x1c06e8001000a 0x9b4327808e801f 0x16ac025800f111a)) (q (w 0x6340c587890252 0x8641bc82490046 0x209c06e8505111e 0xc7c161874f1116) (w 0x8243c884290042 0x22c000800b00e2 0x1437d80090882 0xe40068007048a)))) (q (q (q (w 0x1c122850f0f1e 0x3e17280cc8017 0x10a415589650db2 0x4fc2e1858f0516) (w 0x2c0008021063e 0x3c01040138322 0xcf42638002801f 0x190c43f85cb0666)) (q (w 0x1c06e82450042 0x10a4007401b8016 0x8400582ab0036 0x76422c80468037) (w 0xccc148401d8042 0xc26184c70912 0x1e8c31e8429003a 0x6c010800b0556))) (q (q (w 0x284c049802a8037 0x960038005001a 0xe7c2ee85b31339 0x74321862901be) (w 0xd5c1b280250006 0xc7c155801b12ca 0x17400580dd0042 0x64011801700d6)) (q (w 0x634004801f0a0a 0x14006888f002a 0x1eba00ac0070002 0x640118015007a) (w 0x7c00980c70a0a 0x644006805d0386 0x67c0ce81950012 0x12009c039000a))))) (q (q (q (q (w 0x2340008007111e 0x4e00380050026 0xb404c8429005d 0x2c010831f0072) (w 0xe7c287821f0e0a 0x37432981910016 0x140d18707000e 0x8dc00840158026)) (q (w 0x66400a870d0476 0x460098007000a 0x34008897b0245 0x22f2008c0130002) (w 0x13b441e80030c1a 0x8418f80b90132 0x1c1400580070456 0x744ae86fe802b))) (q (q (w 0x5e0068021082a 0x267416e835713dd 0x183442f883d064e 0xc276870f1236) (w 0x6343868015002e 0x66c493823b030a 0x374329822b001a 0xaac0028039000e)) (q (w 0xe010800b0e0a 0x3c44480350df9 0x1c1c0d48429036e 0x6440038245063e) (w 0x44024803900ba 0xaac00080050026 0x1c32007c0210016 0xc493839f0476)))) (q (q (w 0x14382800f0336 0x1c06e86530016 0x223c009801100ba 0x400380050a1e) (w 0x2e12d80048007 0x1c00080030431 0x2402c4003800a 0xc10d8215001a)) (q (w 0x260008005000e 0x4002806d04ad 0x1c00182150302 0x6dc04f400f8012) (w 0x2c00780b91256 0x400182150012 0x43c002800d000e 0x1a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h80 h95 h96 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1297 18),Z2367,Z3837⟩,⟨Z353,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3949⟩,⟨Z660,Z1903,(R u127 (R u123 Z3049 123) 127),(R Z4026 u23 23)⟩,⟨(R u82 Z998 82),Z2166,Z3559,Z4111⟩⟩,⟨⟨(R u1 Z104 1),Z1381,(R u80 Z2476 80),Z3875⟩,⟨(R u65 Z447 65),(R u98 (R Z1745 u66 66) 98),Z2793,(R (R Z3965 u15 15) u29 29)⟩,⟨Z761,(R (R Z1979 u47 47) u55 55),(R u123 Z3099 123),(R Z4043 u27 27)⟩,⟨Z1065,Z2242,Z3682,Z4127⟩⟩,⟨⟨(R u1 Z206 1),Z1440,Z2594,Z3912⟩,⟨Z543,Z1796,(R (R Z2906 u119 119) u128 128),(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,(R (R Z3227 u125 125) u128 128),(R Z4060 u29 29)⟩,⟨Z1156,(R (R Z2302 u47 47) u61 61),Z3741,Z4144⟩⟩,⟨⟨Z307,(R u32 Z1514 32),Z2665,Z3930⟩,⟨Z618,Z1855,Z2966,Z4005⟩,⟨Z951,Z2077,Z3430,Z4093⟩,⟨Z1215,Z2336,Z3799,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),Z2374,Z3849⟩,⟨(R Z374 u16 16),(R u98 (R u65 Z1692 65) 98),Z2753,Z3953⟩,⟨Z669,(R u34 Z1911 34),(R u127 (R u123 Z3056 123) 127),(R Z4030 u23 23)⟩,⟨(R u82 Z1009 82),(R (R Z2195 u47 47) u59 59),Z3615,Z4115⟩⟩,⟨⟨(R u65 Z126 65),(R Z1388 u95 95),Z2499,Z3895⟩,⟨Z455,Z1754,Z2802,(R Z3970 u15 15)⟩,⟨(R u80 Z807 80),Z1988,(R Z3123 u128 128),(R Z4047 u27 27)⟩,⟨Z1072,Z2256,Z3688,Z4131⟩⟩,⟨⟨(R u65 Z232 65),(R Z1446 u96 96),(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z551,(R u34 Z1815 34),Z2912,(R Z3986 u29 29)⟩,⟨(R u82 Z906 82),Z2044,Z3323,(R Z4064 u29 29)⟩,⟨(R Z1176 u95 95),(R (R Z2323 u111 111) u125 125),Z3760,Z4150⟩⟩,⟨⟨Z332,Z1532,Z2679,Z3936⟩,⟨Z645,Z1868,Z2972,Z4010⟩,⟨Z964,Z2109,Z3451,Z4098⟩,⟨Z1235,Z2342,Z3806,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),Z2381,Z3861⟩,⟨(R u80 Z399 80),(R u98 Z1730 98),Z2763,Z3957⟩,⟨(R Z694 u16 16),(R u98 Z1932 98),(R u127 (R u123 Z3063 123) 127),(R (R Z4034 u27 27) u29 29)⟩,⟨Z1023,(R u123 Z2206 123),Z3632,Z4119⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1412 32),Z2539,(R Z3901 u27 27)⟩,⟨Z472,Z1777,(R (R Z2880 u55 55) u64 64),(R Z3974 u15 15)⟩,⟨(R (R u80 Z829 80) u96 96),(R (R Z2010 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),(R Z4052 u29 29)⟩,⟨(R u18 Z1083 18),Z2270,Z3721,Z4136⟩⟩,⟨⟨(R u65 Z239 65),Z1490,(R u123 Z2635 123),Z3921⟩,⟨Z562,(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z3993⟩,⟨(R u82 Z912 82),Z2054,Z3333,Z4083⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2327 u125 125),Z3764,Z4155⟩⟩,⟨⟨Z340,Z1536,Z2695,(R Z3940 u15 15)⟩,⟨Z650,Z1881,Z2998,(R (R Z4017 u23 23) u27 27)⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),Z3495,Z4103⟩,⟨Z1268,Z2357,Z3826,Z1268⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u123 Z1371 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),Z2782,(R Z3961 u15 15)⟩,⟨(R u80 Z713 80),(R u98 Z1943 98),(R (R Z3092 u59 59) u64 64),(R Z4039 u27 27)⟩,⟨Z1057,Z2229,Z3641,Z4123⟩⟩,⟨⟨Z158,Z1428,(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z521,Z1791,Z2897,(R Z3978 u15 15)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2019,Z3223,(R Z4056 u29 29)⟩,⟨(R u82 Z1109 82),Z2276,Z3735,Z4140⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1497 u95 95) u125 125),Z2652,Z3926⟩,⟨(R u80 Z597 80),(R u98 Z1840 98),(R u123 Z2953 123),Z3998⟩,⟨(R (R Z938 u23 23) u27 27),Z2065,Z3341,Z4089⟩,⟨(R u32 Z1202 32),Z2331,Z3787,Z4159⟩⟩,⟨⟨Z344,(R u32 (R u31 Z1611 31) 32),(R (R Z2722 u55 55) u61 61),(R Z3944 u27 27)⟩,⟨Z656,Z1894,Z3013,(R Z4022 u23 23)⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3515,Z4107⟩,⟨Z1285,Z2362,Z3830,Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u18 Z1299 18),Z2368,Z3839⟩,⟨Z360,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨Z663,Z1904,(R u127 (R u123 Z3050 123) 127),(R Z4027 u23 23)⟩,⟨(R u82 Z1000 82),Z2170,Z3560,Z4112⟩⟩,⟨⟨(R u65 Z115 65),(R u123 Z1382 123),(R u80 Z2479 80),Z3876⟩,⟨(R u65 Z449 65),Z1746,Z2794,(R Z3967 u15 15)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1982 u47 47) u55 55),(R u123 Z3100 123),(R Z4044 u27 27)⟩,⟨Z1069,Z2250,Z3683,Z4128⟩⟩,⟨⟨(R u1 Z207 1),(R Z1442 u96 96),Z2597,Z3913⟩,⟨Z544,Z1798,(R (R Z2907 u119 119) u128 128),(R Z3983 u27 27)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,Z3317,(R Z4061 u29 29)⟩,⟨Z1158,Z2307,Z3756,Z4146⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u32 Z1516 32),Z2670,Z3931⟩,⟨Z625,Z1860,Z2968,Z4006⟩,⟨Z960,Z2080,Z3432,Z4094⟩,⟨Z1218,Z2337,Z3801,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),Z2375,Z3854⟩,⟨(R Z375 u16 16),(R u98 (R u65 Z1694 65) 98),Z2755,Z3954⟩,⟨Z671,(R u34 Z1916 34),(R u127 (R u123 Z3057 123) 127),(R Z4031 u23 23)⟩,⟨(R u82 Z1010 82),(R (R Z2196 u47 47) u59 59),Z3618,Z4116⟩⟩,⟨⟨(R u65 Z127 65),Z1394,Z2511,(R Z3897 u15 15)⟩,⟨Z459,Z1763,Z2804,(R Z3971 u15 15)⟩,⟨(R u80 Z808 80),(R (R Z2005 u111 111) u119 119),Z3177,(R Z4048 u27 27)⟩,⟨Z1074,Z2258,Z3716,Z4132⟩⟩,⟨⟨(R u65 Z233 65),Z1478,(R (R Z2620 u55 55) u59 59),Z3917⟩,⟨Z555,(R u98 Z1826 98),Z2920,Z3990⟩,⟨(R u82 Z907 82),Z2045,Z3325,Z4080⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2324 u111 111),Z3761,Z4152⟩⟩,⟨⟨Z334,Z1533,Z2690,Z3937⟩,⟨Z646,Z1872,Z2990,Z4012⟩,⟨Z966,Z2111,Z3458,Z4099⟩,⟨(R (R Z1256 u27 27) u29 29),Z2344,Z3808,(R (R Z1256 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1337,Z2435,Z3862⟩,⟨Z402,(R u98 Z1731 98),Z2767,Z3958⟩,⟨(R Z695 u16 16),(R u98 Z1936 98),(R u123 Z3068 123),(R Z4036 u27 27)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z2218 u111 111),Z3633,Z4120⟩⟩,⟨⟨Z139,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),(R Z3902 u29 29)⟩,⟨(R Z511 u66 66),Z1778,(R (R Z2881 u55 55) u64 64),(R Z3975 u15 15)⟩,⟨Z830,Z2011,(R (R Z3201 u61 61) u64 64),(R Z4053 u29 29)⟩,⟨(R u18 Z1087 18),Z2272,Z3722,Z4137⟩⟩,⟨⟨Z249,(R Z1494 u95 95),(R u123 Z2640 123),(R Z3922 u23 23)⟩,⟨Z565,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z3994⟩,⟨(R u82 Z914 82),Z2060,Z3335,Z4084⟩,⟨Z1182,(R (R Z2328 u111 111) u125 125),Z3774,Z4156⟩⟩,⟨⟨Z341,(R Z1547 u96 96),Z2697,Z3941⟩,⟨Z651,Z1886,Z3003,(R (R Z4018 u23 23) u29 29)⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3496,Z4104⟩,⟨Z1273,Z2358,Z3827,Z1273⟩⟩⟩,⟨⟨⟨Z88,Z1375,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868⟩,⟨(R u65 Z437 65),(R u98 Z1739 98),Z2783,(R Z3962 u15 15)⟩,⟨(R u80 Z751 80),(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),(R Z4040 u27 27)⟩,⟨Z1058,Z2230,Z3670,Z4124⟩⟩,⟨⟨Z159,Z1429,(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨(R (R Z533 u15 15) u27 27),Z1793,Z2898,(R Z3979 u15 15)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,(R (R Z3224 u125 125) u128 128),(R Z4057 u29 29)⟩,⟨(R u82 Z1113 82),(R (R Z2297 u47 47) u61 61),Z3737,Z4141⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1499 u95 95) u125 125),Z2655,Z3927⟩,⟨(R u80 Z598 80),Z1850,(R u123 Z2954 123),Z4000⟩,⟨Z948,Z2067,Z3385,Z4090⟩,⟨Z1211,Z2332,Z3789,Z4160⟩⟩,⟨⟨Z345,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2724 u55 55) u61 61),(R Z3945 u29 29)⟩,⟨Z657,Z1898,Z3015,(R Z4023 u23 23)⟩,⟨(R u18 Z986 18),(R u98 Z2157 98),Z3517,Z4108⟩,⟨Z1286,Z2363,Z3831,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1316 82),Z2369,Z3840⟩,⟨Z369,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨Z664,(R u34 Z1906 34),(R u127 (R u123 Z3051 123) 127),(R Z4028 u23 23)⟩,⟨(R u82 Z1007 82),(R (R Z2191 u47 47) u59 59),Z3613,Z4113⟩⟩,⟨⟨(R u65 Z117 65),(R u123 Z1383 123),(R (R Z2482 u111 111) u128 128),Z3878⟩,⟨(R u65 Z450 65),Z1751,Z2799,(R Z3968 u15 15)⟩,⟨(R u80 Z804 80),(R (R Z1983 u47 47) u55 55),(R u123 Z3101 123),(R Z4045 u27 27)⟩,⟨Z1070,Z2253,Z3684,Z4129⟩⟩,⟨⟨(R u65 Z227 65),(R Z1443 u96 96),(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z546,Z1799,(R (R Z2909 u119 119) u128 128),(R Z3984 u27 27)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2042,Z3319,(R Z4062 u29 29)⟩,⟨Z1161,Z2311,Z3758,Z4147⟩⟩,⟨⟨Z329,Z1519,Z2673,Z3934⟩,⟨Z627,Z1866,Z2969,Z4007⟩,⟨Z961,Z2097,Z3439,Z4095⟩,⟨Z1227,Z2338,Z3803,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1329 82),Z2377,Z3858⟩,⟨(R u80 Z387 80),(R u98 (R u65 Z1695 65) 98),Z2757,Z3955⟩,⟨Z678,(R u34 Z1917 34),(R u127 (R u123 Z3061 123) 127),(R Z4032 u23 23)⟩,⟨(R u82 Z1011 82),(R u123 Z2199 123),Z3619,Z4117⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1407 32),Z2537,Z3899⟩,⟨Z460,Z1764,Z2805,(R Z3972 u15 15)⟩,⟨(R u80 Z810 80),(R (R Z2008 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),(R Z4049 u27 27)⟩,⟨Z1075,Z2261,Z3718,Z4134⟩⟩,⟨⟨(R u65 Z237 65),Z1479,(R u123 Z2628 123),Z3918⟩,⟨Z556,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3991⟩,⟨(R u82 Z909 82),Z2047,Z3327,Z4081⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3762,Z4153⟩⟩,⟨⟨Z335,Z1534,Z2691,Z3938⟩,⟨Z647,Z1877,Z2992,Z4014⟩,⟨Z967,Z2112,Z3488,Z4100⟩,⟨Z1262,Z2345,Z3809,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1369,(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨Z406,(R u98 Z1732 98),Z2768,Z3959⟩,⟨(R u80 Z700 80),(R u98 Z1937 98),Z3071,(R Z4037 u27 27)⟩,⟨Z1051,Z2223,Z3637,Z4121⟩⟩,⟨⟨Z141,Z1423,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z512,Z1779,(R (R Z2883 u55 55) u64 64),(R Z3976 u15 15)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2015,Z3220,(R Z4054 u29 29)⟩,⟨(R u82 Z1103 82),Z2273,Z3724,Z4138⟩⟩,⟨⟨Z255,(R (R Z1495 u95 95) u125 125),(R Z2643 u119 119),(R Z3923 u27 27)⟩,⟨(R Z588 u16 16),(R u98 Z1838 98),(R u123 Z2941 123),Z3996⟩,⟨(R u82 (R Z916 u66 66) 82),Z2063,Z3337,Z4085⟩,⟨(R u32 Z1196 32),Z2329,Z3784,Z4157⟩⟩,⟨⟨Z342,(R Z1552 u96 96),Z2700,Z3942⟩,⟨Z652,Z1892,Z3004,(R Z4020 u23 23)⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3500,Z4105⟩,⟨Z1274,Z2359,Z3828,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u123 Z1376 123),(R (R Z2461 u16 16) u64 64),Z3873⟩,⟨(R u65 Z443 65),(R u98 Z1740 98),Z2787,(R (R Z3963 u15 15) u23 23)⟩,⟨(R u80 Z752 80),Z1955,(R (R Z3094 u59 59) u64 64),(R Z4041 u27 27)⟩,⟨Z1063,Z2232,Z3674,Z4125⟩⟩,⟨⟨(R Z193 u66 66),Z1430,(R u98 (R u82 Z2586 82) 98),Z3908⟩,⟨Z539,Z1794,Z2901,(R Z3980 u15 15)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,(R (R Z3225 u125 125) u128 128),(R Z4058 u29 29)⟩,⟨(R u82 Z1115 82),(R (R Z2299 u47 47) u61 61),Z3738,Z4142⟩⟩,⟨⟨Z300,Z1500,Z2656,Z3928⟩,⟨(R u80 Z603 80),Z1852,(R Z2963 u125 125),Z4003⟩,⟨Z949,Z2074,Z3399,Z4091⟩,⟨Z1212,Z2333,Z3791,Z4162⟩⟩,⟨⟨Z346,Z1659,(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨Z658,Z1900,Z3017,(R Z4024 u23 23)⟩,⟨Z995,(R u98 Z2158 98),Z3553,Z4109⟩,⟨Z1288,Z2364,Z3833,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),Z2371,Z3841⟩,⟨Z372,(R u98 (R u65 Z1689 65) 98),(R (R Z2752 u119 119) u125 125),Z3952⟩,⟨Z666,(R u34 Z1910 34),(R u127 (R u123 Z3055 123) 127),(R Z4029 u23 23)⟩,⟨(R u82 Z1008 82),(R (R Z2193 u47 47) u59 59),Z3614,Z4114⟩⟩,⟨⟨(R u65 Z125 65),(R u123 Z1387 123),Z2488,Z3881⟩,⟨(R u65 Z452 65),Z1752,Z2801,(R Z3969 u15 15)⟩,⟨(R u80 Z805 80),(R (R Z1984 u47 47) u55 55),(R u123 Z3105 123),(R Z4046 u27 27)⟩,⟨Z1071,Z2254,Z3686,Z4130⟩⟩,⟨⟨(R u65 Z231 65),(R Z1445 u96 96),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z550,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),(R Z3985 u29 29)⟩,⟨(R u82 Z903 82),Z2043,Z3321,(R Z4063 u29 29)⟩,⟨Z1167,Z2320,Z3759,Z4148⟩⟩,⟨⟨Z331,Z1520,Z2678,Z3935⟩,⟨(R (R Z639 u15 15) u29 29),Z1867,Z2971,Z4008⟩,⟨Z962,Z2103,Z3445,Z4096⟩,⟨(R Z1234 u96 96),Z2339,Z3805,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1331 82),Z2380,Z3860⟩,⟨(R u80 Z388 80),(R u34 (R Z1729 u2 2) 34),Z2762,Z3956⟩,⟨Z680,Z1929,(R u127 (R u123 Z3062 123) 127),(R Z4033 u23 23)⟩,⟨Z1021,(R u123 Z2204 123),Z3620,Z4118⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1411 32),Z2538,(R Z3900 u23 23)⟩,⟨Z471,Z1765,Z2859,(R Z3973 u15 15)⟩,⟨(R u80 Z812 80),(R (R Z2009 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),(R Z4051 u29 29)⟩,⟨(R u18 Z1081 18),Z2262,Z3719,Z4135⟩⟩,⟨⟨(R u65 Z238 65),Z1481,(R u123 Z2629 123),(R Z3919 u15 15)⟩,⟨Z557,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3992⟩,⟨(R u82 Z910 82),Z2051,Z3328,Z4082⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3763,Z4154⟩⟩,⟨⟨Z336,Z1535,Z2692,Z3939⟩,⟨Z648,Z1880,Z2997,Z4016⟩,⟨Z970,Z2114,Z3489,Z4102⟩,⟨Z1267,Z2356,Z3823,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1370,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864⟩,⟨(R u1 Z420 1),(R u98 Z1735 98),Z2781,Z3960⟩,⟨(R u80 Z701 80),(R u98 Z1942 98),Z3085,(R Z4038 u27 27)⟩,⟨Z1053,Z2228,Z3639,Z4122⟩⟩,⟨⟨Z146,Z1424,(R u34 (R u18 Z2561 18) 34),Z3905⟩,⟨Z516,Z1790,(R (R Z2884 u55 55) u64 64),(R Z3977 u15 15)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2018,Z3222,(R Z4055 u29 29)⟩,⟨(R u82 Z1107 82),Z2274,Z3733,Z4139⟩⟩,⟨⟨Z261,(R (R Z1496 u95 95) u125 125),Z2647,(R Z3924 u29 29)⟩,⟨(R Z590 u16 16),(R u98 Z1839 98),(R u123 Z2942 123),Z3997⟩,⟨Z917,Z2064,Z3339,Z4086⟩,⟨(R u32 Z1199 32),Z2330,Z3786,Z4158⟩⟩,⟨⟨Z343,(R u32 (R u31 Z1607 31) 32),(R (R Z2721 u55 55) u61 61),(R Z3943 u23 23)⟩,⟨Z654,Z1893,Z3010,(R Z4021 u23 23)⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3505,Z4106⟩,⟨Z1280,Z2361,Z3829,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u123 Z1377 123),(R u80 Z2474 80),Z3874⟩,⟨(R u65 Z446 65),(R u98 Z1742 98),Z2788,(R (R Z3964 u15 15) u27 27)⟩,⟨(R u80 Z755 80),Z1958,(R (R Z3096 u59 59) u64 64),(R Z4042 u27 27)⟩,⟨Z1064,Z2233,Z3680,Z4126⟩⟩,⟨⟨Z194,Z1436,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z541,Z1795,Z2904,(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,(R (R Z3226 u125 125) u128 128),(R Z4059 u29 29)⟩,⟨(R u82 Z1120 82),(R (R Z2300 u47 47) u61 61),Z3739,Z4143⟩⟩,⟨⟨Z304,(R u32 Z1512 32),Z2664,Z3929⟩,⟨(R u80 Z610 80),Z1854,Z2965,Z4004⟩,⟨Z950,Z2076,Z3427,Z4092⟩,⟨Z1214,Z2335,Z3794,Z4163⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1663 1) 34),Z2736,Z3948⟩,⟨Z659,Z1901,(R u127 (R u123 Z3045 123) 127),(R Z4025 u23 23)⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3555,Z4110⟩,⟨(R u18 Z1290 18),Z2365,Z3835,(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
