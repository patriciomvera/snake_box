import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436914790) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 6241787981) (lf 3260709)) (node (lf 25840603750411) (lf 62126769446929) (lf 1540279456911474710) (lf 3359079)) (node (lf 100615582834835) (lf 66524279136281) (lf 127008828350631) (lf 105563585773596)) (node (lf 17044242358287) (lf 35738222010417) (lf 133605831098546) (lf 117659958689846))) (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 114363102478478) (lf 3359031)) (node (lf 114908697059469) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3277173)) (node (lf 84628054252200188107210760) (lf 136902151184537) (lf 136904835915945) (lf 117658348077086)) (node (lf 53330676293663) (lf 1745097) (lf 1693419988130136120) (lf 126456320278586))) (node (node (lf 92919001325703) (lf 837765199679471754) (lf 132505178595529) (lf 3260741)) (node (lf 3422773267) (lf 4094074901) (lf 1117012018828214424) (lf 10939924496)) (node (lf 17044376608779) (lf 1548349) (lf 13355929156955920744490) (lf 13825064995)) (node (lf 864779649745649816) (lf 127008023109831) (lf 1999036) (lf 13825065027))) (node (node (lf 13624369291) (lf 1360113478899417126) (lf 1089988771796639890) (lf 3359063)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 827491) (lf 100065759117336)) (node (lf 1286173) (lf 12953559197) (lf 132506990739664) (lf 102266258800686)) (node (lf 1482921) (lf 14027399367) (lf 3178761) (lf 136353267253326)))) (node (node (node (node (lf 1335431) (lf 16108003440) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 13758980237) (lf 3309863)) (node (lf 96216999387275) (lf 106114751766673) (lf 118761685926086) (lf 3539303)) (node (lf 100615582834823) (lf 101717107974297) (lf 127558852591782) (lf 10469851164)) (node (lf 10805829787) (lf 1441187618644951072) (lf 16712114419) (lf 126456051843126))) (node (node (lf 11208302727) (lf 11879653513) (lf 53331750412365) (lf 3244349)) (node (lf 114910844690577) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3375481)) (node (lf 101715094446217) (lf 1531963) (lf 132506789159081) (lf 126454441230366)) (node (lf 53328528777233) (lf 1630279) (lf 136905574121688) (lf 136351925076026))) (node (node (lf 1138699) (lf 4094042157) (lf 132505178546321) (lf 3211591)) (node (lf 10403094675) (lf 12685058227) (lf 1654938) (lf 105562780467216)) (node (lf 10404224881745549475850) (lf 35738221912093) (lf 16175177901) (lf 786467)) (node (lf 417827) (lf 963883583378350214) (lf 3162371) (lf 868419))) (node (node (lf 95118293082253) (lf 11879702695) (lf 7852466261) (lf 3539287)) (node (lf 1237015) (lf 12416639155) (lf 1908965) (lf 117657945423896)) (node (lf 88521223397525) (lf 1581243) (lf 1085497268139327664) (lf 117659421818926)) (node (lf 1876149) (lf 15638077641) (lf 3424537) (lf 126458199326806)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 44535523106831) (lf 3440943)) (node (lf 113809185431687) (lf 132504104607913) (lf 118211594469526) (lf 3539307)) (node (lf 118209782145171) (lf 101717107875993) (lf 62129454243913) (lf 10603487262)) (node (lf 18144022470681) (lf 106115557171377) (lf 16712114389) (lf 136351656640566))) (node (node (lf 13355835527) (lf 8560118009301034123400) (lf 62128917192781) (lf 3440961)) (node (lf 7674638256168252850316) (lf 8929043885775664726162) (lf 119311441666201) (lf 3539321)) (node (lf 6789122479188201341064) (lf 3959840811) (lf 8855486620552901755048) (lf 136350046027806)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 1121530463204868280) (lf 12885688384))) (node (node (lf 5033385995) (lf 12685025453) (lf 14430150867) (lf 3359055)) (node (lf 12013723795) (lf 12416622741) (lf 1567303803253391388) (lf 9664462864)) (node (lf 10537361547) (lf 12685107381) (lf 62129454063665) (lf 1335402)) (node (lf 1466531) (lf 5436416071) (lf 3285391) (lf 117661569302606))) (node (node (lf 918820095555379338) (lf 35737416622121) (lf 14564368595) (lf 3375457)) (node (lf 47832447000599) (lf 12282290327) (lf 57731273482311) (lf 131951596797976)) (node (lf 103914654638229) (lf 1532087) (lf 134706483716307) (lf 11677810734)) (node (lf 56628003282983) (lf 1663051) (lf 3359007) (lf 136353804124246)))) (node (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 3288670217) (lf 1504245711217672206) (lf 3162419)) (node (lf 6420178585566483398790) (lf 8855301943827497320616) (lf 53332287348809) (lf 3457393)) (node (lf 7896026205551422750854) (lf 136902151184565) (lf 136905372803303) (lf 102265185058846)) (node (lf 35736342749209) (lf 680003) (lf 2039929) (lf 117660227125306))) (node (node (lf 7305658333200028598407) (lf 58827026554891) (lf 62128917192721) (lf 3547567)) (node (lf 1812111379) (lf 4094074931) (lf 1117012018962530504) (lf 3383707)) (node (lf 7969822190145161576584) (lf 12685107355) (lf 7315742763) (lf 12482723875)) (node (lf 88521223381137) (lf 113812943986823) (lf 207815348928570) (lf 12885770304))) (node (node (lf 13624254603) (lf 15906218125) (lf 16309215443) (lf 3539279)) (node (lf 14161436819) (lf 16443154581) (lf 1859683) (lf 136349106503696)) (node (lf 12550660251) (lf 106115557138589) (lf 1657386792259289136) (lf 16241680498)) (node (lf 1384611) (lf 5436416009) (lf 3449251) (lf 126457662455886))) (node (node (lf 17043571204103) (lf 35737416605713) (lf 14564368533) (lf 3514795)) (node (lf 30238650327047) (lf 35737953558569) (lf 1612345848116068390) (lf 10940022812)) (node (lf 846764701413228692) (lf 1499295) (lf 134156727894226) (lf 102266795671606)) (node (lf 88859811084653856798556166) (lf 13758980235) (lf 3522847) (lf 868448))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 868453) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 7315628109) (lf 3309861)) (node (lf 25840603750407) (lf 97318524526737) (lf 1540279456911376406) (lf 3424615)) (node (lf 118207768879251) (lf 66524816023605) (lf 127558852821190) (lf 117658213859356)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 2007157) (lf 12214599734))) (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 114363102445710) (lf 3424567)) (node (lf 114910844559503) (lf 133602945179827) (lf 66526963769429) (lf 3309941)) (node (lf 84122774184073) (lf 136901614182553) (lf 128108608430249) (lf 10603986974)) (node (lf 35736342732825) (lf 1745101) (lf 1693419987324829752) (lf 12483117114))) (node (node (lf 110511187370119) (lf 1417261) (lf 114912858284177) (lf 3293509)) (node (lf 5570256915) (lf 7852236853) (lf 14161633435) (lf 95667175669776)) (node (lf 32437673631771) (lf 35738222026805) (lf 1941613) (lf 13825761358)) (node (lf 864779649745649808) (lf 118211393151111) (lf 1933500) (lf 14362001475))) (node (node (lf 13624500363) (lf 1360113478899417102) (lf 6241820755) (lf 3424599)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 860261) (lf 102264782405656)) (node (lf 33537051025429) (lf 12685058205) (lf 132506990739632) (lf 105564793733166)) (node (lf 1876137) (lf 14564270279) (lf 3326217) (lf 14362083414)))) (node (node (node (node (lf 1204363) (lf 16241279077) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 15906513101) (lf 3326247)) (node (lf 113809185431691) (lf 132504104607917) (lf 972895731106496662) (lf 3211625)) (node (lf 118207768879239) (lf 136901614297269) (lf 127008761233574) (lf 131951865233436)) (node (lf 10671579279) (lf 12953559225) (lf 136905641320629) (lf 12214681654))) (node (node (lf 13355786375) (lf 15637815465) (lf 53331750412361) (lf 3277117)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 136903762043093) (lf 3424633)) (node (lf 119307280490633) (lf 4094124083) (lf 136904835670185) (lf 10604068894)) (node (lf 53330676293661) (lf 56630687899719) (lf 136905574121656) (lf 12885450816))) (node (node (lf 1812062219) (lf 7315365933) (lf 941365585509941392) (lf 3293511)) (node (lf 12013707411) (lf 12148170901) (lf 14094516378) (lf 9664225296)) (node (lf 10671595675) (lf 11658617006051033448476) (lf 15906480301) (lf 1335392)) (node (lf 811043) (lf 1035941177416278150) (lf 3187075) (lf 16107044931))) (node (node (lf 112710479126669) (lf 792729753094504590) (lf 7852499029) (lf 3277145)) (node (lf 17044108140563) (lf 12416639143) (lf 1941733) (lf 10201333784)) (node (lf 86322065875085) (lf 1581239) (lf 1990771) (lf 11677728814)) (node (lf 1026919682631073954) (lf 14027399305) (lf 3490073) (lf 14362165334)))) (node (node (node (node (lf 1105927) (lf 15435907174) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 1504246261309063238) (lf 3457327)) (node (lf 113810124972175) (lf 132503030800529) (lf 1777753) (lf 3285391)) (node (lf 118208171532423) (lf 136901614297257) (lf 66528037642313) (lf 10940039198)) (node (lf 18144022470673) (lf 869298094524989600) (lf 16712114357) (lf 105565599039546))) (node (node (lf 11208417415) (lf 1400875) (lf 53331750395921) (lf 3473729)) (node (lf 7674638256168252850312) (lf 8929061900174174208146) (lf 136903762043033) (lf 3187075)) (node (lf 7969714099905612644488) (lf 3959840795) (lf 9150634525732254580904) (lf 11678277678)) (node (lf 53330676293649) (lf 98531217821732469624815622) (lf 942187) (lf 12885729344))) (node (node (lf 9597722763) (lf 11879686285) (lf 133605092925651) (lf 3440975)) (node (lf 14161207443) (lf 16443187381) (lf 1585320401323098144) (lf 9664544784)) (node (lf 12550643867) (lf 103916399599773) (lf 1657386792527921232) (lf 16107044899)) (node (lf 1859747) (lf 7047028807) (lf 3293443) (lf 13825212494))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 16443416787) (lf 3440993)) (node (lf 30238650327059) (lf 828762948696850582) (lf 57731273252903) (lf 133051108442136)) (node (lf 103914386137229) (lf 1532079) (lf 134706483716275) (lf 131953073193006)) (node (lf 56628540203047) (lf 58829174300683) (lf 3440927) (lf 827488)))) (node (node (node (node (lf 4764803079) (lf 16107044970) (lf 4764803079) (lf 4764803079)) (lf 7046832169) (lf 114912858300559) (lf 3277107)) (node (lf 82209907429036952849072140) (lf 8855301943827497320592) (lf 66526963769431) (lf 3482023)) (node (lf 1253401) (lf 136901614280857) (lf 132506789404873) (lf 105563719991326)) (node (lf 53328528793625) (lf 811075) (lf 66527500640313) (lf 12483035194))) (node (node (lf 9740205152083657170950) (lf 90068884532266470469812234) (lf 101553901283135817486237712) (lf 3178821)) (node (lf 3422724115) (lf 7852171315) (lf 977398781112287384) (lf 83572547584016)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 7181459531) (lf 12483584058)) (node (lf 106113677893785) (lf 127008023060679) (lf 16443613373) (lf 131954281152576))) (node (node (lf 10403045515) (lf 8707709976289488486540) (lf 14430134419) (lf 3211601)) (node (lf 29139004497941) (lf 9002857885867424759956) (lf 106994141370980030466244642) (lf 85772107743256)) (node (lf 12550627475) (lf 12953559221) (lf 132507057856721) (lf 16643981347)) (node (lf 1417379) (lf 7047159881) (lf 3482023) (lf 13825294414))) (node (node (lf 25840603766799) (lf 62126769446957) (lf 16443416725) (lf 3539297)) (node (lf 47830836371463) (lf 35737953558553) (lf 1612345298024710182) (lf 95667980976156)) (node (lf 846764701413228684) (lf 1433759) (lf 134156727894194) (lf 105565330604086)) (node (lf 96218610196615) (lf 13893197963) (lf 3178789) (lf 16107044960))))) (node (node (node (node (node (lf 1138823) (lf 1876074) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 14027432139) (lf 3326245)) (node (lf 43433863667727) (lf 97318524493969) (lf 1540278906820018198) (lf 3457383)) (node (lf 87421443301511) (lf 66524816023593) (lf 127558852821158) (lf 10469769244)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 66528305913909) (lf 12214640694))) (node (node (node (lf 9597689991) (lf 136355683172466) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 113813011087502) (lf 3506487)) (node (lf 97316510998665) (lf 133603213615283) (lf 66526963769417) (lf 3342709)) (node (lf 101715094462613) (lf 7084382990303170461848) (lf 136905372803273) (lf 10604027934)) (node (lf 53328528777241) (lf 1876181) (lf 136905641238745) (lf 131953878499386))) (node (node (lf 92919001391241) (lf 4094009387) (lf 132505178595473) (lf 3342661)) (node (lf 5570453523) (lf 7852171285) (lf 1720522) (lf 100065222246416)) (node (lf 32437673615379) (lf 35738222026781) (lf 62129722712109) (lf 14362001443)) (node (lf 319523) (lf 127007486173319) (lf 16376496316) (lf 786499))) (node (node (lf 86321394720907) (lf 1360113478899384334) (lf 7852433491) (lf 3473751)) (node (lf 954862087250813074) (lf 1396146674501730326) (lf 958565) (lf 105563317338136)) (node (lf 51129237069845) (lf 12684992669) (lf 132506990543024) (lf 11677491246)) (node (lf 1482925) (lf 15638012103) (lf 3457297) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 16242221170) (lf 1335435) (lf 1335435)) (lf 8486322024707362447522) (lf 15906480269) (lf 3162411)) (node (lf 87420906365063) (lf 132503030833297) (lf 118761685926038) (lf 3309929)) (node (lf 118209782161559) (lf 106115288719513) (lf 1908841) (lf 133051376877596)) (node (lf 720663361889681550) (lf 12953559217) (lf 16443662549) (lf 131953610063926))) (node (node (lf 10134610055) (lf 15637881001) (lf 62128917192783) (lf 3350935)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 119311441764505) (lf 3449251)) (node (lf 119309428007061) (lf 4094124075) (lf 9150666052579048063176) (lf 131951999451166)) (node (lf 35736342700049) (lf 56630687948871) (lf 136905573990584) (lf 113262583201856))) (node (node (lf 2885804043) (lf 7315234829) (lf 1728595) (lf 3342663)) (node (lf 14161191059) (lf 16443154611) (lf 53332555767837) (lf 113259361976336)) (node (lf 102814874558611) (lf 12953559227) (lf 1080994217999302828) (lf 1876131)) (node (lf 1368227) (lf 1035945575462789254) (lf 3195139) (lf 16241279043))) (node (node (lf 112711552868493) (lf 1450033) (lf 6241820693) (lf 3244381)) (node (lf 30238650343447) (lf 12282388647) (lf 2007269) (lf 126454038577176)) (node (lf 103914386186389) (lf 1581231) (lf 7852679251) (lf 15369355310)) (node (lf 1368103) (lf 15638143177) (lf 3522841) (lf 131955757547606)))) (node (node (node (node (lf 1006706695) (lf 131956831289446) (lf 1006706695) (lf 1006706695)) (lf 3825541159) (lf 1504246261309063182) (lf 3506479)) (node (lf 113810124955783) (lf 132504104607889) (lf 53332287348821) (lf 3375473)) (node (lf 118209782145159) (lf 136901614297241) (lf 108807456308923179341512744) (lf 95668115193886)) (node (lf 35736342749213) (lf 581699) (lf 16443416757) (lf 12482797626))) (node (node (lf 13355901063) (lf 58827026571307) (lf 62128917192777) (lf 3506497)) (node (lf 7674638256168252833928) (lf 8929061901273685835922) (lf 136903762026649) (lf 3219847)) (node (lf 7969822190145161576596) (lf 3959775259) (lf 9150666052578913616040) (lf 12214255651)) (node (lf 88521357631641) (lf 118211393167559) (lf 942139) (lf 15369502784))) (node (node (lf 10403029131) (lf 15906250925) (lf 16309199059) (lf 3457359)) (node (lf 12013756563) (lf 12685058197) (lf 1585320401323032608) (lf 131951059927056)) (node (lf 10671579283) (lf 12685107373) (lf 1657386792527921200) (lf 16107462768)) (node (lf 434211) (lf 4899528713) (lf 3326211) (lf 13825253454))) (node (node (lf 918828892453707914) (lf 62126769446959) (lf 14295916693) (lf 3473761)) (node (lf 47830836371475) (lf 1515577) (lf 1612345848116297798) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 1532063) (lf 134706483585203) (lf 133052584837166)) (node (lf 56628003266567) (lf 12175328511995280900106) (lf 3473695) (lf 1876064)))) (node (node (node (node (lf 2617368583) (lf 16241279082) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 114363102478534) (lf 3309875)) (node (lf 82209907429036952849072136) (lf 8855301943827497287824) (lf 53332287348761) (lf 3506545)) (node (lf 48929945346057) (lf 106115288604825) (lf 132506789404841) (lf 10603749406)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 1693419988130267224) (lf 12483076154))) (node (node (lf 84122371432583) (lf 102815948431499) (lf 132505178595533) (lf 3195205)) (node (lf 1812127763) (lf 4094107701) (lf 1117012018962530456) (lf 85771570872336)) (node (lf 1269787) (lf 12550824091) (lf 7181459499) (lf 12885426211)) (node (lf 106113677893777) (lf 118210990497927) (lf 1999084) (lf 133053792796736))) (node (node (lf 11476787339) (lf 1433647) (lf 133605092909203) (lf 3162451)) (node (lf 46731190542357) (lf 1499191) (lf 126459139874978) (lf 86871619387416)) (node (lf 12550627467) (lf 106115557073053) (lf 132507057856689) (lf 16644333688)) (node (lf 1482915) (lf 5973286921) (lf 3514795) (lf 131955220676686))) (node (node (lf 43432789811215) (lf 35737416572945) (lf 1761367) (lf 3309923)) (node (lf 47832447049751) (lf 66524816023607) (lf 128108608643271) (lf 100066027552796)) (node (lf 846764701413179532) (lf 864793395251757214) (lf 134156727763122) (lf 12214362166)) (node (lf 127005338443943) (lf 113263389532298) (lf 3195173) (lf 16241279072))))) (node (node (node (node (node (lf 1204359) (lf 16107044965) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 15906480331) (lf 3211559)) (node (lf 87420906365067) (lf 132503030849681) (lf 119311441748167) (lf 3506535)) (node (lf 118208171548823) (lf 66524816023577) (lf 1044962122311188646) (lf 15369207836)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 13724904574675183108148) (lf 15369420854))) (node (node (lf 10134560903) (lf 12416589993) (lf 1712209) (lf 3522871)) (node (lf 114910844559501) (lf 133602810945683) (lf 66526963769369) (lf 3252619)) (node (lf 101715094462601) (lf 9150449853405433594024) (lf 136905372803241) (lf 15369224222)) (node (lf 35736342732817) (lf 125358554317000) (lf 136905641238713) (lf 133053390143546))) (node (node (lf 110512261243017) (lf 7315234859) (lf 132505178579089) (lf 3162439)) (node (lf 10134659219) (lf 12416622771) (lf 1720474) (lf 102264245534736)) (node (lf 32437673615371) (lf 35738221977629) (lf 16175177933) (lf 14362632278)) (node (lf 352291) (lf 127008023044231) (lf 16376496316) (lf 15435874371))) (node (node (lf 95117487743115) (lf 1360112928808026126) (lf 6241853525) (lf 3490135)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 1876195) (lf 113259898847256)) (node (lf 51131384569877) (lf 7084401006900703232156) (lf 132506722107568) (lf 113261375242286)) (node (lf 1876141) (lf 14564335817) (lf 3490065) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1695823) (lf 3359023)) (node (lf 96216999387271) (lf 106114751733905) (lf 118761685827734) (lf 3342697)) (node (lf 118208171532435) (lf 136902151184567) (lf 66528037642343) (lf 136349911810076)) (node (lf 1318945) (lf 12953526449) (lf 16443662517) (lf 133053121708086))) (node (node (lf 11208351879) (lf 15637749897) (lf 53331750412305) (lf 3375425)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 136903762043081) (lf 3506553)) (node (lf 119309428007049) (lf 4094124059) (lf 9150666052579048063144) (lf 133051511095326)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 136904768684216) (lf 117660629778496))) (node (node (lf 2885902347) (lf 15906218155) (lf 12470512450370236071954) (lf 3342667)) (node (lf 10403111059) (lf 12685090997) (lf 53332555702301) (lf 117657408552976)) (node (lf 10537361555) (lf 103916399665309) (lf 1974385) (lf 868387)) (node (lf 1400995) (lf 1646665) (lf 3227907) (lf 16643981379))) (node (node (lf 112711552966797) (lf 35737416622125) (lf 7852433429) (lf 3318163)) (node (lf 47830836387863) (lf 12282388631) (lf 1892455) (lf 10201415704)) (node (lf 103914386186381) (lf 1581215) (lf 7852679219) (lf 126455514972206)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 3244315) (lf 133055269191766)))) (node (node (node (node (lf 1543577607) (lf 133056342933606) (lf 1543577607) (lf 1543577607)) (lf 2751782921) (lf 1504246261309030414) (lf 3522863)) (node (lf 113811198697607) (lf 7084346957107568115856) (lf 66526426882133) (lf 3441009)) (node (lf 6715326495144419672198) (lf 106115288703129) (lf 108807751456828358694338600) (lf 100066161770526)) (node (lf 53328528793629) (lf 614467) (lf 9150688575524852891828) (lf 113262180548666))) (node (node (lf 13356032135) (lf 58827831894059) (lf 53331750363153) (lf 3522881)) (node (lf 1204243) (lf 3825639475) (lf 136903761928345) (lf 3342715)) (node (lf 7969822186296669536392) (lf 12685107379) (lf 7315742795) (lf 12215148598)) (node (lf 88521357598865) (lf 127007486189767) (lf 876603) (lf 126456722931776))) (node (node (lf 11476770955) (lf 15906349229) (lf 14295916691) (lf 3490127)) (node (lf 14161240211) (lf 16443220149) (lf 1585320401054597152) (lf 133050571571216)) (node (lf 10671579275) (lf 12685107357) (lf 1657386792527724592) (lf 16241279011)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 3350935) (lf 15369617486))) (node (node (lf 1171471) (lf 62125695688721) (lf 16443449557) (lf 3490145)) (node (lf 47832446984211) (lf 35737953558581) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 720662262378037388) (lf 1499311) (lf 133605898215603) (lf 136351119769646)) (node (lf 88858040197222780681601030) (lf 13893214411) (lf 3490079) (lf 15435874400)))) (node (node (node (node (lf 4764852231) (lf 16643981418) (lf 4764852231) (lf 4764852231)) (lf 7046766601) (lf 936862535504150670) (lf 3326259)) (node (lf 97316511015053) (lf 1466419) (lf 66526426882121) (lf 3539313)) (node (lf 84628054252200188107210772) (lf 136902151184553) (lf 136904835915977) (lf 113260301500446)) (node (lf 53328528793617) (lf 1679561) (lf 1693419988130267192) (lf 15369453626))) (node (node (lf 110510650499207) (lf 783720904639398026) (lf 114912858316945) (lf 3227973)) (node (lf 5570224147) (lf 7852204085) (lf 1117012018962432152) (lf 86871082516496)) (node (lf 17044376608787) (lf 846779546229620890) (lf 7181262891) (lf 12886237248)) (node (lf 106113677861009) (lf 127007083520135) (lf 16376496316) (lf 136352327729216))) (node (node (lf 13624270987) (lf 26941189316623) (lf 16309182611) (lf 3277139)) (node (lf 86321931657363) (lf 31339772698647) (lf 133056209641634) (lf 95667712540696)) (node (lf 6862900449933387776138) (lf 12953559213) (lf 132507057660081) (lf 100067235512366)) (node (lf 1417385) (lf 7047028745) (lf 3547567) (lf 133054732320846))) (node (node (lf 43433863553039) (lf 62126769446953) (lf 1540279456911474758) (lf 3342691)) (node (lf 47832446984199) (lf 66524279136297) (lf 128108608643239) (lf 102265050841116)) (node (lf 1302559) (lf 1581121) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 100616656707719) (lf 1679437) (lf 3227941) (lf 16643981408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8a413c4590911 0x1b22140c2770502 0xa0614086c304ea 0xe9a414c42d0825) (w 0x1ec131482b87ce 0x1a0635c8680905b 0x18bc2f8c6b90be1 0x1ffa418c183105f)) (q (w 0x18ba419c7f70a1e 0x177c31b48358d72 0xe242ee86348c6f 0x1ab435548378bee) (w 0x167c41dc6311073 0x1ab434b483d8712 0x12c41d346978d56 0x20fe35c860e8963))) (q (q (w 0x19ca420c5f10d51 0x135c355c6ab0d5a 0x68426b48438b42 0x211e287859c908b) (w 0x61c424c5f10ce1 0x213635c86a89097 0x180a427c6810d51 0xe740eb86430cde)) (q (w 0x1a162ed868490a3 0x1882307c8350c1d 0x89429a4835909a 0x20ae202882a909b) (w 0x1ae434a48538846 0x10fc22183a690ab 0x106c1f5803890af 0x17e62ef85f890b3)))) (q (q (q (w 0x9822f3c6790bcd 0x9d41c4485b83e6 0x184c34d85f490bb 0x2186085848e90bf) (w 0x1b42429c8530849 0x1562431c1a1033a 0x1a541c484d70b36 0x422cdc62f0ce2)) (q (w 0x1862156c1d1055a 0xbf417046198d66 0x219e42f818490cb 0x21a6196832f04ce) (w 0x21ae0cd80ed030d 0x20aa436c2c7055d 0x81c282486f88e2 0x21c625985ae840f))) (q (q (w 0x61a439c5890af9 0x1e4a43ac387105e 0x16a243bc36106ae 0xdb438a48798a4a) (w 0x1d1c008487b86de 0x21fe188813090fb 0x18d4440c6790ced 0x195634d86549107)) (q (w 0x188a32bc6790cad 0x1cfc00845d98bb2 0x1cfe3a580108c47 0x107239dc73b0021) (w 0xfdc264474b8782 0x12b625684b0910b 0x184a258c883070d 0x18cc13286138bb6))))) (q (q (q (q (w 0xe9c3a68010910f 0x188635c86208e9b 0x18ba444c83b0b41 0x2236172888b8c42) (w 0xb94447c5dd0c49 0x13b42de48918bee 0x1ab4331489389d6 0x120c44ac5f30cc7)) (q (w 0x198635c8660912f 0x17642f948998d52 0x15642ef869e9137 0x17dc44782e6913b) (w 0x1cde39b8010911f 0x9942efc5df0c2d 0x22863318652913f 0x1ebc3c082fd0fe1))) (q (q (w 0x1e0424d87909147 0x198433848a58f06 0x17762ee85f6914f 0x1ffa2fbc4b30b59) (w 0x22a63c187b105fa 0x180415085d10c35 0x1f9c3a381ea8ba3 0x1d1e31d839c8c37)) (q (w 0x22ae27584ed0b7d 0x175e0eb85d70c09 0x16b2302c3fb0991 0x13b42bd48ad8b12) (w 0x16242bd48af89ce 0x22ce44383869163 0x19c435cc6b90ca1 0x22de2c485a8916b)))) (q (q (q (w 0x159245cc6550be9 0x147428448bb8a8e 0x2620fec1fd117b 0x266211841d00be) (w 0x131245fc897030d 0x20dc0c348c187f6 0x1cce39980109187 0x39a3a1c7430021)) (q (w 0x217c0c342cb8596 0x73410748c584ca 0x8841128566841f 0x13a427685aa918f) (w 0xf9c1f685669193 0x23362ed86989197 0x233e3b4849b0eed 0xe22468c3c50845))) (q (q (w 0x17405548d384e6 0x1144245405780ae 0x77c0f2832680bb 0x235e1e1803891ab) (w 0x108a46cc451074d 0x1acc2e448db884e 0x75c00185fb11bb 0x8e611a823911bf)) (q (w 0x39a470c4a70b41 0xbf43dc48e388f2 0x183c1c348e5903e 0x172400148e784c6) (w 0xf841e645c98b96 0x23a601a84228b97 0x168a475c1550e7d 0x1082476c2e5106a)))))) (q (q (q (q (q (w 0xe122e5c4250b96 0xbf437a48ef8682 0x73410648f185f6 0x1d7c17e8762841b) (w 0x23d60ac84c691e7 0x168247bc441074d 0xc0447048f98602 0x23ee0f984fa91c3)) (q (w 0x168a47ec2fd0711 0x215432848ff8a1e 0x176e2ed86328ca3 0x235a42ac5830b79) (w 0x1a62480c2210452 0xd042e045db8bb6 0x1562481c5830d33 0xbf438d49058872))) (q (q (w 0x242623b8596920f 0xe14485c88b05c5 0x243e16685c0921b 0x131a488c5830b81) (w 0xb5c2de491382b6 0x11cc23049158b86 0x246614780aa922f 0x153248dc4410845)) (q (w 0x146c2b0455f8abe 0x1976359865c923b 0x16442e0491f8c76 0x1dcc13986d49243) (w 0xc043df49238502 0x249e1db8422924b 0x1092341c6ad0d05 0xdc24849298782)))) (q (q (q (w 0xdc20f492b8066 0xed420e492d805e 0x21be437848e925f 0x15842b2822b0a65) (w 0x24c623b83a68a67 0x1682499c3c30921 0x77c14d49358942 0x89c192429b853a)) (q (w 0xb1e1638324853b 0x16a42d6822d0a61 0x185e44e86168a63 0xe7400188dd0c75) (w 0x7660ec80108c77 0x15ea44ec3e9074d 0x14342d548dd89b2 0x24e623b85bc926f))) (q (q (w 0x134a26ec4e709b9 0x10e426b44b18962 0x24f633c869c9277 0x218249fc4590919) (w 0x11542634861895a 0x250e24e84d29283 0x251629584af0b51 0x251e2d4822d0b59)) (q (w 0x252624883e30919 0x1b124a5c88b0711 0x253e3af894d80f6 0x15bc2e8c5d103ad) (w 0x225424049518576 0x21424aac18312a7 0x1164262424d849a 0x255e077818290a3))))) (q (q (q (q (w 0x25661f483e10a11 0x131c262806107f9 0xb8c44d818692b7 0xb342ba859692bb) (w 0x2586444838492bf 0x135a4b1c5190acd 0x14342b34965914e 0xc1c1c485a304da)) (q (w 0x212642484d692cf 0x25a603e842f030a 0x12424b5c1430305 0xbc04c496d8782) (w 0x16c210496f8846 0x24f433b497180c2 0x144421a85528cef 0x24f614f857c8a23))) (q (q (w 0x104e26b88b50825 0x168417185831279 0x25ce44d82e2927b 0x60a4bac8490305) (w 0x14124bbc0fd112e 0x15e24bcc2010a3a 0x10ac26b497b8b1a 0x1916322839c92fb)) (q (w 0x16a24bfc03d0261 0x19e433349818ab6 0x189e31c86268ccf 0x260e24480350919) (w 0x261621080310839 0x12224c3c0fd0e29 0x1d8a4c4c9830796 0x26141e6487b90f6)))) (q (q (q (w 0x10b42ab43cd883a 0x263607e81829317 0x161c321866f0d45 0x88c2d7498f873a) (w 0xe724c8c5210a0a 0xdc1e4463f8c7e 0x142a4c9c5030a0a 0x21342854995878a)) (q (w 0x14642d4484d8a06 0x26660178422932f 0x16f24cdc3c50a16 0x190c1ce499d8b12) (w 0x267e355859c8c87 0x247e227891f0739 0xb8a4d0c3750e29 0xf0424449a381fa))) (q (q (w 0x269e28c8560934b 0xb2a4d4c2fb0711 0x74c26e40cb8196 0xace0e882b28597) (w 0x165a105c1cd0415 0x74c26f44dd89da 0xac60e882b089bf 0xad211fc1cf047d)) (q (w 0x74415742b583a2 0x9060e78240855f 0x14ba2a6c4eb0a99 0x13a4296452f89d2) (w 0x14d627485348a5b 0x248a2cbc1d110d9 0x13b4484486d86fe 0x248e276895e9213))))))) (q (q (q (q (q (q (w 0x161a28ac4e30a29 0xe541d9458789ca 0xfd61cb83f48767 0x145a11dc1c70475) (w 0x724150451789c6 0x7de0e281f68543 0x7e2227c399089d 0xe541d841f9838a)) (q (w 0xebe1ca83ae8763 0x157a0e5c1cb09b5 0xee442c44db89d6 0x216627289508abf) (w 0xa11cc1c70471 0x175400145d38ba6 0x17362e680028bab 0x75a001c5cf0005))) (q (q (w 0x17f40eb45cf8bf6 0x17f62ff81d68bf7 0x75a2ffc60103ad 0x18f41ce41d78c06) (w 0xe76320839c8c03 0x17a22dcc6b70b71 0x1a6c2f245e98d5a 0x17ae33c85ea8bcb)) (q (w 0x191a2f6c6390bd9 0x1acc30646038d66 0x173635a85cc8c1b 0x18022fdc6b50bf5) (w 0x1a9c00146018d6a 0x17f635385fc8007 0x17fa31cc6a70c7d 0x1a4c1ce45ff8d26)))) (q (q (q (w 0x18f6337864a873b 0x190a2e9c66f0ba5 0x18b42f1463f8cde 0x182e316860a8bc7) (w 0x175230fc62d0c3d 0x73400845d58c5a 0x7760ee8010839b 0x420e9c1d30021)) (q (w 0x74400841cf839e 0x76e0ed801083a3 0x42316c7130021 0x1d5400846418eb2) (w 0x191e37c80108c87 0x42325c75d0021 0x1b04008466f8ea2 0x2600481ea8023))) (q (q (w 0x7aa006c00d03d5 0xe6c0e5400f801e 0x139c26f41cb89c2 0x137e239892283d7) (w 0x216226dc40b09b5 0x67c4b444e18392 0x127c24b863e8cf3 0x3400481d0892f)) (q (w 0x1a6e31b83868d27 0x1872353c5db0aad 0x2264240461d8ba6 0xfdc1e646ad8b42) (w 0x125e24b81d6879b 0x612299c5470a65 0x1ad620c86b39172 0x153235bc1850e29))))) (q (q (q (q (w 0x1752360c5c104ae 0x1be60c380fb01ea 0xe1a389c8cd0aad 0x20ec2d146a78d4e) (w 0x14343aac3890ea3 0x1d662b2856104da 0x3400780090e65 0xa7c226857c8ebb)) (q (w 0x1ace35984149077 0x170a42cc29f11b9 0x45439948dd869a 0x113426349238222) (w 0x257e077895492a3 0xe124b4c5b70ec1 0x3c435649ab8c6e 0xc6418f875c8d5b))) (q (q (w 0x11cc2e049ad8eda 0x26c60788480935f 0x26ce2de85430aa5 0x1682356c3010d59) (w 0x1aa44dac3851206 0x19a43308637136f 0x17ec34585149373 0x33c03087328d17)) (q (w 0x12344c184c5098e 0x25c44c287329377 0x18bc4b349bd8986 0x26fe2f985f11072) (w 0x27060ab81550e65 0x1644360c6c10b79 0x271609e84c69387 0xfc44e3c13d0991)))) (q (q (q (w 0x272e2c885bc9393 0x273622683f10989 0x124216bc2d709b9 0xb5c2e149cf8062) (w 0x1db43ae42d78b7a 0x27462a385bc8ebb 0x170a4e9c1070919 0xb5a4eac56504a2)) (q (w 0x146c28149399272 0xfa42b149d78776 0x9b41c449d98aca 0x277614a856693b7) (w 0x161a4efc547074d 0x15e215fc5a3057e 0x80428449e188a6 0x27862c689e093c7))) (q (q (w 0xe4a15fc2bf0b39 0x163c2bd49e586c2 0x148c28449e78546 0x27ae2a3895a93d3) (w 0x11fc24180bf089d 0x65c0d5887a817f 0x18e433684d090f7 0xf1c085849089a3)) (q (w 0x19b620480ac8c73 0x1a3a4ddc4591375 0xbc4284468f8bae 0x27b61dd851b1292) (w 0x1dc24f7c0490b91 0x15ea4f8c7750b66 0xf9428249f38b06 0xce42e149f58a16)))))) (q (q (q (q (q (w 0x13144ad840713ef 0x16dc3b0840f098e 0xdc447949f98ee2 0x23cc0d089b893f7) (w 0x3f424083690ec6 0xdc43af83750e2a 0x1d8446787690eee 0x27e422687710b6e)) (q (w 0x27f62db877093f3 0x18c11f49ff8ec2 0x2772500c24f00c7 0xcec2e149dd8a1a) (w 0x12441e382cb0b02 0xe8c20384c10216 0x56c399895b073e 0x131403089fd0ec2))) (q (q (w 0x27c422c89bb098e 0x11824fcc9f9081e 0x13224fec4c901ae 0x2c06b8a0387fa) (w 0x39a502c95b08c2 0x31e09c813b018e 0xe12503c3550eb9 0x175c35249039206)) (q (w 0x27e64fc876a9413 0x141428180370415 0x26442d782eb1417 0x12ac1d34a0d8a0a) (w 0x147c28144ab895e 0x140c1f18992941f 0x12dc25a83a69327 0x284e4e2898c9423)))) (q (q (q (w 0x27f42624a15889a 0x285e167875c93fb 0x283250cc14f098d 0x16944d94a1b8a32) (w 0xd442e045a58a1a 0x143428149b38b26 0x287e18985ae943b 0x1d7a510c0450271)) (q (w 0xc4c19186df01e2 0xd8c1b2875c9447 0x289e2138566944b 0x1702514c45f0b01) (w 0xd044d54a2b84ae 0x28b607681829357 0x2674517c4070989 0x135a518c4590956))) (q (q (w 0x1bec34e887b1102 0x1dcc512842d0b4a 0x169624985190a42 0x1a762c582a50af9) (w 0x1d7c17180fd1341 0x1bee17a829f0552 0x1984171883b0901 0x6c41c2862f0c42)) (q (w 0x288c18986df0ebe 0x26b43ae87630646 0x16942d582f5059e 0x26742e0834104ae) (w 0x1da42c484930ed6 0x1db44fc89f11462 0x151c41487728b4b 0x13d41d3853b133a))))) (q (q (q (q (w 0x1bec2d5850d07da 0x195434285b70ec2 0x11fc33486650c4e 0x15e42bd844d08e2) (w 0x16943b782cb075a 0x16243b88a310ed2 0x27e44f8876d0926 0x1a405544f58ed6)) (q (w 0x1bee0d089a08b4b 0x281a3b7c5490b7d 0x151c4ce483b859e 0x268622a887b874e) (w 0x26742e08257142d 0x13d42c489470b5a 0x140a27ac9f913e2 0xfdc4fe49ad8782))) (q (q (w 0x4f44e086b693f3 0x1dc23f844d0996 0x107421089850752 0xe842c885308d6f) (w 0x270623983a68a63 0x281e048808b0e65 0xe9a4d8c49d1361 0xe8c4fc49c39386)) (q (w 0x272e4e583a693f3 0x1be60c281410df1 0x120423f80230761 0x26f606b89bc8047) (w 0x175a355c6ab09a5 0xe2413fc27b04fe 0x288e07e8186942f 0x15e2519c02f0415)))) (q (q (q (w 0x102c4de4a3588b2 0xda437d8762946f 0x248c1fd88509473 0x24f2491c4f50ece) (w 0x16dc3b0836911e6 0x19ec33986271072 0x2543af89870ebe 0x13d43b382ad0552)) (q (w 0x160c47985a0927b 0x20e449e857d06e2 0x16dc3b083690ce6 0x14242868904927b) (w 0x281c01786c30502 0xfec49e845f0e66 0x19ec2fc86b70846 0x1bec33a88cd0cc2))) (q (q (w 0x16dc3b083690ec6 0x13d43b387710ce2 0x1ade28685088503 0x27ea37dc0d5098d) (w 0x12323b1c76106d2 0x1582482c45d0222 0x10f428c874b080e 0x23de21e88f68e97)) (q (w 0x159a497c441125d 0xe8c25c493d844e 0xfb425c4987873e 0x163c153857c93f7) (w 0x231c017875d0e66 0x146c2b085090a92 0x28ee1b88968854f 0x17042bf833b098d)))))))) (q (q (q (q (q (q (q (w 0x1a8a2bfc58d08aa 0x19dc26b4a3d8c7e 0x236a2a9c553147f 0x290603b88db8752) (w 0x22040c3848309ae 0x1aa435785f90cc2 0x115c26346af8d62 0x2656104899488af)) (q (w 0x142250cc45f1431 0x1422521c209078a 0xf14220851b1332 0xfdc22a8733074e) (w 0x1db426484c707f6 0x291e20385c2948b 0x292606b80cf12d9 0x292e28183ed1099))) (q (q (w 0xb5a4cfc99f09ad 0x16ba16bc3a30a8e 0x293e2908a4d8646 0x2132507c3b7141d) (w 0x109c4ba4a518ae2 0xb438a842314a7 0x292407487330226 0x295609e83c112da)) (q (w 0x1d7c0c1884111c1 0x44c07489230e2a 0x3541da87330922 0x15e42c084c10b06) (w 0x1b7c52a82cb13c2 0x1ddc1fb813d095a 0x28c426288c1098e 0x1db44dd84590926)))) (q (q (q (w 0x13d43b389f10ed6 0x221451b8a2e9083 0x248e2e082570a9a 0x16f24ddc589133a) (w 0x26f426249239246 0x25a251bc3f7110a 0x281c22f84c702b6 0x108c140893b0d86)) (q (w 0x1db451b83a7076e 0x1dc442087690ed6 0xa0627a876713e2 0x20e42db87630b41) (w 0xa0421384d70ce6 0x1ddc49185830b1a 0x1dc43b587731376 0xa0627a876713e2))) (q (q (w 0x1d741e282091179 0x3541648733055e 0x2304263857d0672 0x291422089bc8d87) (w 0x1b0c22a845f074e 0x16f42e085490a8e 0x15c415346c38eda 0x1074211850307f6)) (q (w 0x28dc1d383b70a36 0x163447b858d0eda 0x1d9c3b682810d86 0x26ea140c9f109ea) (w 0x124c4678589132e 0x1dac27a87670502 0x25a2140c84113e2 0x17043b8857b066e))))) (q (q (q (q (w 0xa0614089f10596 0x1dc2153c0fd0d5d 0xa9c2d046af9476 0xda41ba88f30e2a) (w 0x1abc3af85b70ec2 0x1dc427a87670ed6 0x1ddc2c188410ed2 0xa064f882810b12)) (q (w 0x10e449d86770ab1 0x13d61dc8422854f 0xc8441d825706cd 0x1b7c2e08a250636) (w 0x16244ce89470b5a 0x1da424988cf093a 0x1dac4f888410502 0xa0451c89fe8503))) (q (q (w 0xd640ba42818ed6 0x1abe2c985ac8cef 0x14d2361c58f0b81 0x1ca36fc3ed0456) (w 0x34c0e647158812 0xf0c24747338066 0x1d7e18387908ebb 0x214a3b0c4c30849)) (q (w 0x24cc1e1848f08e2 0x1d9e30782628ec7 0x1dae0a281470ba9 0x75a3b6c4471175) (w 0x1cda3b8c26f04e2 0x243c3800f001a 0x11dc23885788ee7 0x20ee0e181308eef)))) (q (q (q (w 0x1312420c8a71089 0x1702453c4c901ae 0x3bc45f48bb86c6 0x22fe5048586917b) (w 0x12fa45ac8b50829 0xafa25ec4bd0742 0x1e1c3b942bf947a 0xd5c0a68178897f)) (q (w 0x9d42878754829b 0x168c42784f88eab 0x5ec064817c89f3 0x94412a85c28ee7) (w 0x2440458736909f 0xa942c5857a919f 0x23ce12885648b17 0x2214491c3b7074d))) (q (q (w 0xaec351858692d3 0x26f60d486f69377 0x27c61e18091083d 0x27fe1e180910845) (w 0x99220ec4410839 0x101422546178c2e 0x22364468388940f 0x1602437c86f0845)) (q (w 0xb342c04a0988b2 0x237a166c4590af2 0xabc2c04a25848a 0x223251bc459059a) (w 0x894105488d85f6 0x123a51cc5030a16 0x28ee1e1893308e2 0x2342475c15711d5)))))) (q (q (q (q (q (w 0xfb42844a3d812a 0x29561e0850a948b 0x28e252bc3bb074d 0x7c446f4a598782) (w 0x232440841f583ea 0x183630685ce94b7 0x139c27489ad1001 0x26a613a89a89003)) (q (w 0xf04494886f12d9 0x183e307826090df 0x2976317862105c1 0x243a52fc3f90991) (w 0xc428542c98592 0x52c264490f805e 0x298e0f987f694c3 0xe9a48dc3b91235))) (q (q (w 0x26bc26349419282 0x29961db8a44935f 0x299e03f80850d7d 0x299c38f807b0d99) (w 0x154e216855294cf 0x135a531ca630f05 0x120245ac42d116a 0x67c3644a6981fa)) (q (w 0x230a535c7b10e36 0x3f44ae4a6d81da 0x29c6216841494df 0x203400680090c81) (w 0x34004873a94e7 0x18b253ac00f0f3e 0x3c3938009001a 0x126c3d84a778e4e)))) (q (q (q (w 0x1aae35585a094f3 0x1f72515ca2b0b79 0x2d253dc42f0872 0xc7c004406d80da) (w 0xeb43bf4a7d8632 0x4e4471813094ff 0x2a06082804111c7 0x45e2468983022d)) (q (w 0x2a0e1ee80190075 0x1552542c42d09a9 0x2a2613a8a878a1e 0x105c1ee801b0075) (w 0x6e217809d09ae 0x23ca1eec5190ac5 0x15242e148f38a92 0x2a362db872a9517))) (q (q (w 0x1314263806102bd 0x164c1a885be951f 0x24f6293893c9523 0x18d44408a2709ad) (w 0x1c6c36e81b1070a 0xc7c19182270682 0x149c2d585c105ea 0x16cc3954a278926)) (q (w 0x2a562c48a938e5e 0x251a513c723144e 0x26cc53b8a27152a 0x164c16785c0944f) (w 0x1c6254ac5930b5a 0x289e5138a8d951a 0xe9a54bc31f0b55 0x54c2634a998892))))) (q (q (q (q (w 0x2a7622a897a9537 0x1b8a356c4a10d59 0x1b8254fc7a90942 0x14d2550c7910942) (w 0x12843754aa387d2 0x12743ff4aa58936 0x1ba237acaa50dea 0x1bd43f887e3094e)) (q (w 0x1b9c24e87d08deb 0x12241f28988954b 0x1fe424e86ee9313 0x1542068072954f) (w 0x1560bc817d0b86 0x19ba039c1911459 0x201453e800d001e 0x1c8a0c8c31f0632))) (q (q (w 0x218e43186bf0366 0x1dfa516c58f1175 0x1d253ec78d085a 0x38409d4aa980b2) (w 0x2ab6042877e9557 0x24c22cac595074d 0xf9c2e185c10816 0x2abe0a5817a9263)) (q (w 0x2aae508831b1555 0x2ac61cf83a30975 0x1c5226dc25509b5 0x218c535471580b2) (w 0x85e10b8a8290c7 0x1a4a535c58d0b79 0x15bc4dd4693801e 0xe961d285309377)))) (q (q (q (w 0x2aaa298c1e11501 0xe7c1e64a8183d2 0x7d60e281f4879b 0x29d2298c0070a61) (w 0xb44e74a758f3e 0x14003815e939f 0x2a0e01a850882bf 0x16aa555c3f30b91)) (q (w 0x6943804ab38b12 0x14144fa8534956b 0x297e52f89408a6b 0x246a28bc68f0a2d) (w 0x143c412468f812a 0x15dc2654ab7902e 0x103403a44cb83d6 0x2ae624d8722881b))) (q (q (w 0x74a038c07104b5 0x139c004800d001e 0x2af600781cc9577 0x1e022ffc5ff0c55) (w 0x11644c1462b9542 0x50409f85d49543 0x2b060a984c8957f 0x211a561c3b9083d)) (q (w 0xeb438f48999132 0x128407888ec958b 0xc6455d48ed8602 0x2aea54bc5ab152e) (w 0x19ba563c30b0626 0x2014007800d0012 0x3c00481ce9593 0x340048742839f))))))) (q (q (q (q (q (q (w 0x1dfa3a1c7d7001e 0x158a3ebc7d903e6 0x159a565c5ab0b76 0x149c566c5af1262) (w 0x2b32567c1e30522 0x170a566c59914b6 0x16441d38ad18a8e 0x296c56685250b82)) (q (w 0x15742d54acd8b32 0x282a2aecacd0b7e 0x16cc5644a0b8a32 0x16242c9800f14e6) (w 0xa2c567855d09da 0x16d453a455d959a 0x1a4c4588a73069a 0x166452d800f1576))) (q (q (w 0x296e2ae835b06be 0xa442ae85271595 0xda453a455d94b6 0xc642a48ac90b6e) (w 0x64252dc55d063e 0x6464588a730b66 0xc6418f8abb03a2 0x165c0c84acb8aba)) (q (w 0x2aec18783290323 0x2b362ae8319063e 0x1e7c567c34d0b7d 0x2b2c00484ed159a) (w 0x296c2ae831f0632 0x13b456781908f3f 0xc3c52d879f001a 0x157418c831f1576)))) (q (q (q (w 0x13a41c885628323 0xc7c52d8191001e 0x13b42df855d0632 0xc6452d8191001e) (w 0x1dba0c8c55d063e 0xa2c2ae85630b4e 0x64652d819106be 0x1e8a038c24100e1)) (q (w 0x1ba2120c5b50b66 0x1cfa187c0fd01da 0xc66006800f0012 0x6960d481a50d75) (w 0xc3c37080ef0f01 0xc663fa8318861f 0x23121c8c00f14e5 0x7cc40c455d83e6))) (q (q (w 0x11142b345a78f22 0x1e7e22c84c68b7f 0x296e1f083e7104d 0xeb4539c0850831) (w 0x2b3607e82e49597 0x219427b858310b1 0x20e42ec86830b3e 0x216613a838689ef)) (q (w 0x2b3e17d81990709 0x230a569c0851189 0x1a9256ac27300f6 0x13a42d4461f8c3e) (w 0x89c14c4ad789da 0xc6c191874295b3 0xbec48589a895b7 0x2b761d684169353))))) (q (q (q (q (w 0x8ea56fc07b0e41 0x1361308265009a 0x108a11dc4a512f9 0x117c489497d80ee) (w 0x2b8e04888d095c3 0x16aa572c8f71309 0x6843f14ae78a32 0x2bae07c85c895d3)) (q (w 0x1faa576c5890b81 0xb2a577c7990b6e 0x149c2d84af18a42 0x3cc57545b18646) (w 0x2bce2c888f695d7 0x161a48ec9591239 0x148454b46a18d42 0x20c04085d2952f))) (q (q (w 0x2bde187872095eb 0x2a6257cc85f04c5 0xa3430d4a99888e 0x11a42c34afb8526) (w 0x159a234c59f0b46 0x1422224c51b0892 0x28a257ec4bb07c6 0xbf437e4a298556)) (q (w 0x187630e82a095ff 0x16fa580c27311f9 0x17bc0a44b038a3a 0x217c13340038006) (w 0x109c0574149830e 0x724060861c8bdf 0xbe413e83888c3b 0x3f44b9898c90bf)))) (q (q (q (w 0x17fe2ff834a92e7 0x1ec43a4b058572 0x2c2617b8770960f 0x29a247dc3ad11f5) (w 0x9441ee4b0b8cc2 0x9cc58343dd84ae 0x1b3421686d4960f 0xa4c2b34a7b94f6)) (q (w 0xe9a586c4450a4e 0x2ab438b4b0f80d6 0x23c43af86e0955b 0x23c449286e48ebf) (w 0xc3c07886dc924b 0x2140c34b1188fa 0x73e00681ce9627 0xc6e2c9831b0b59))) (q (q (w 0x4da58ac083157d 0x159258bc0450646 0xd4418c4b198a92 0xd5430d4b1b86aa) (w 0xa341498692963b 0x1f6c2d987de963f 0xe4640683909643 0x2c8e36c82fd0d89)) (q (w 0x262a389c7130be9 0x16cc402498b84ea 0x32423d80e6900b 0x100c29b83f48193) (w 0xfd64c58a71150a 0x2a1626784cd0c89 0x2c9627284e30b39 0x2b2593c88b1599)))))) (q (q (q (q (q (w 0x10fe508843f00d6 0x2ca60d08b270711 0x2aa595c06902f5 0x13c0014b2d808a) (w 0x53606f814c965f 0x4c2598c3651655 0xd8c0bc4b3381c2 0xf441d9436381c2)) (q (w 0x2cd628e85668767 0xe12510c3111441 0xa4c5814b099612 0x2cde03280ac9607) (w 0x105259cc0450261 0x6cc35e4b3b8a7e 0x8240e94b3d8356 0x126c2d14b3f8596))) (q (q (w 0xd3c30d4b4185fa 0x2bfe57f870e869f 0x2d0e3bf82fd0fc1 0x34004800f0c8d) (w 0xc8c29085aa968b 0x240078642968f 0x65c3804b49801a 0x2d360cb86fe9697)) (q (w 0x29d45a7c5b71591 0x1e9c2db881c96a3 0x16cc3f542418482 0x1f6a5a9c7ef0f4f) (w 0x2aea5aac7970b6e 0x2d425abc35f06b6 0x207a5acc35f06b6 0x1af25adc7a90b6e)))) (q (q (q (w 0x98a5aec197033e 0x19c42ef86b91676 0x14641654b3b8cf6 0x1de42db878a96bf) (w 0x1e9411b881a96c3 0x2d744de86be846f 0x1e5c0428718937b 0x25ae0cb896a96bb)) (q (w 0x6e54285e30035 0x1b920c9c1930e09 0x1b725b1c1a10336 0x2d225b2c1a10362) (w 0xeb440a48099012 0x2d9e25387a89693 0x1af2185c30b0d5d 0x6960d286db035e))) (q (q (w 0x113a357cb670dc5 0xa241c946bd8002 0xd641c846db837a 0x2da622286d696cf) (w 0x2d5c5b5c6931161 0x16245768a2b06b6 0x1ddc29584ba96af 0x1e9225dcab3115a)) (q (w 0x2dbe40d8b6d8b6e 0x22f604283ad1179 0x2dc63d085b71025 0x124236dc35d0db5) (w 0x149c1184b738a02 0x15dc525848e96eb 0x13bc4b683c11002 0x292e1d184c09003))))) (q (q (q (q (w 0x446088811503a5 0x13225bbc0851169 0xd040bc4b79880e 0x2df61e0848e96f7) (w 0x2af600680091579 0x123424883e30981 0x6f60de817896ff 0x1bba01bc037041d)) (q (w 0xa9a5c0c6e30b6e 0x219c13142a784ee 0x1c1e3838b4490cf 0x29ea5a2c475026d) (w 0x1faa53dc4270846 0x55c3cf4aa7954e 0x103612c840c9707 0x2c42064c2d90191))) (q (q (w 0xd345ac42d985ba 0x145e27185169623 0x2b52583c19d160d 0x2c9415f4ad5833a) (w 0x2d661b28a8a857f 0x280a5c2c42f0829 0x2e1e26384610746 0x16520e7c24f039d)) (q (w 0x93e0f485c105ae 0x1dba2cacac50e51 0x2a7c3cc4ac58b06 0x2e261ac8392953f) (w 0x2e2e3f584a10ddd 0x1a5e5438697108d 0x1e663cc849b0f35 0x2a1e3f484a10dd9)))) (q (q (q (w 0x26f436881930e45 0x1fb424d87fa8327 0x1e643d449bd9046 0x2d6c2db8b8a8f33) (w 0x16dc3fc4a9f953e 0x24ea5c6c79b1717 0xa3c1c94b8f833e 0x2d8c5b2871a9723)) (q (w 0x6be0d786c89727 0x2e563c981b10dc5 0xe9a2e2c5430b89 0x20325cbc3b5110a) (w 0x183c1c34805900a 0x2e6631b885c8c1f 0x1ee251fca3f0ab1 0x1b925cdc7930b6e))) (q (q (w 0xde454641af835e 0x2e7e1b58b9a973b 0x6e40984ba186e2 0x7745a74ba381be) (w 0x2d3e39d81d903b6 0xaac22f82cb0b01 0x12345774ba58482 0x1c6a5d3c4930936)) (q (w 0x11342624b4b9696 0x2eae2db86d29753 0x15f25d6c37116dd 0x16cc3de445388a6) (w 0x68437b4baf8f72 0x18b25a5cb4b0356 0x4ca5d8c6230342 0x1140574bb38386))))))))) (q (q (q (q (q (q (q (q (w 0x14ce29983a6976b 0x2ed636b8bb50de5 0x1bca5dbc45111ed 0x204a5dcc6ef0b66) (w 0x9025ddc8170b66 0x2b2c5ce4bbd86e2 0xeb423f86650caa 0xfc414083fb16aa)) (q (w 0x113422c8aef0992 0x2d425cec37116e2 0x126c5ce81db03b2 0x2e94263845915de) (w 0xb2c5de89e706e2 0xdec1404b9d86ee 0x18402d85ca974b 0x35406b85808b97))) (q (q (w 0x198c5d4847e81af 0x2a3404281850be6 0xeb409e806102ae 0x2d3c5b885cb16aa) (w 0xdc41408aef0936 0x1842624ba9973a 0x11645048bbf83a2 0x2ef416580d71752)) (q (w 0x1aea5d4c377173a 0x191a35dc1b30362 0x53c5d846478356 0xde45a58b9d02a2) (w 0x1b225cecba906d6 0x2cf659e87010352 0x2ea639381a10f69 0x1322229c58d08a5)))) (q (q (q (w 0xfe42624bb182ba 0x2f0e23a81329783 0x27f25e2c15508ad 0x15825e3c3a3080e) (w 0x2ec2274c4e909d6 0x25c42644bc987f2 0x9d4443497187f6 0x116c4894bcb90ba)) (q (w 0x2f065e0895a979b 0x2bda5d8c3fb1761 0xa410542d985b2 0x14241f788c704d2) (w 0x256a57bc51b0ace 0x74a5e7c3a308aa 0x14d25e8c2cb147a 0x28f429ac1cd03b2))) (q (q (w 0x209a5e9ca3d03a6 0xb1c2bd4a5794ae 0x2322163c5ad128e 0x2f560f481e3064a) (w 0x39a072c0cd01c9 0x2f5e099813905a2 0x123a492c9250ef5 0x1ee25ecc031005a)) (q (w 0x1cac5edc7f90342 0x2b3c076883097bb 0x1bac0d686d09063 0xdb414041ad8d76) (w 0x287e2938a1e8d77 0x1c8a5efc3bd10c1 0x2d2c3d88705032a 0x2f8644881829697))))) (q (q (q (q (w 0x1ec25f1c3030b9d 0x29d20d6c1ad035e 0x14220d7c28d0526 0xbf427b4be58446) (w 0x20540f9878c89ef 0x2fa6092817497cf 0x18c2448c8911625 0x6ac3fc4beb8bd2)) (q (w 0x3b44484bed8e12 0x2fc60f984f697df 0x204c37781f317dd 0x2aec5b548138e56) (w 0x21ee449887a96d7 0xb6618782d90e2d 0x21ea187c2e90b2d 0x121243cc58910f2))) (q (q (w 0xeb42424bef912a 0xc401283ee97e7 0x1ca45378788804b 0x299c5374bf58fd2) (w 0x1e042ae87e897ef 0x2b7c367455d8e42 0x2fe603e818695bf 0x15642ab824b0a2d)) (q (w 0x2fee03d81868497 0x265a5fec42d0ff9 0xdbc3de4bff8b22 0x220e44184d69803) (w 0x612601c3770501 0x22c211482f905e 0x301e20383a6980b 0x1e3a604c5490721)))) (q (q (q (w 0x100c2ab4c0b86e2 0x10c4338869509aa 0x1d7608a875c981b 0x2702607c1c10155) (w 0x14962d785ad0a4a 0x2722d6c085082d 0x2be40c349c18872 0x2c4c216884895f3)) (q (w 0x11b405c863a9823 0x21745f5811e88db 0x8410a8a248c77 0x99413180bd009e) (w 0x17e42ef8187030a 0x13c2ea4215857a 0x99413180bd0042 0x17c441f8b13030a))) (q (q (w 0x9544b14021810a 0x220c46940bd934e 0x145e10e851692c7 0x18dc1c48215070d) (w 0x47c05c8182842b 0xdd412040b981d6 0x2d02075c1a10e5e 0x24641c84a258a1a)) (q (w 0x24661ae835902de 0xe425f5c0eb1801 0x38405586db051e 0xe42091c123024a) (w 0x48c0be4c01862e 0x142434b88169827 0xb6c2c189390a86 0x124c36f8153056a)))))) (q (q (q (q (q (w 0xc5c540813b104a 0xa5414788210722 0x1ac034891904da 0x300215ac70d02d6) (w 0xad41c982db863a 0xd448c8c1300d2 0xb40848033004e 0x1ef406781510c82)) (q (w 0x9e38686d70de6 0x1a415ac2db13c9 0x3841ac81bc8d2f 0x1a434b828f0722) (w 0xa3c59646978e1a 0x5d41ae83590722 0x48e38686970246 0xa3c1c880e10ced))) (q (q (w 0x1b6a15ac2b5013e 0xad4034835d17d2 0x1b5c38680270246 0x66c0cf81970de6) (w 0x1ef40c78beb0e5e 0xd740bd402781d6 0xa3c4f2412380d2 0x48c16d80e10722)) (q (w 0x5d40228b66856b 0x48c16d82b50262 0x5cc5c8839082eb 0xe420b9c2db01c2) (w 0x4c402280a51712 0x48c16d817502e6 0x67c0cb86d70e1a 0x1ef40c7836f0e5e)))) (q (q (q (w 0x4c2091c02701d6 0x5bc0b58393014a 0xeb40f984f882df 0x142424d8817156e) (w 0xbc3ba87ef0fbe 0x23c5ec80910062 0x2d402d8aa30c82 0x4a406f812d0156)) (q (w 0x5ce412882105ea 0x38c0b98a990169 0x1b6c190817d0252 0x77c144806906ba) (w 0x5ce1b5878f101a 0xd640b68b390721 0x3840be416d85b6 0x5b41c9828f0722))) (q (q (w 0x1c340b982db02de 0x63c0cf81970dae 0x48c01380eb0f7a 0x48e1b7872e804f) (w 0x9e07587bd004e 0x9c379819b0245 0x5f2013c0eb0f7a 0x9c3fe40a7814e)) (q (w 0x22e0458b36804f 0x1ac0bb812b0169 0x48e1ba872e81d7 0x61a095c42d1105) (w 0x18bc4da416d8bf2 0x5be2f985f11072 0x1ef20b9c62f136d 0x10c44c7417586d2))))) (q (q (q (q (w 0x134c289846b058a 0x22042d185a109ae 0x18ec31886351072 0x207215ac30710ba) (w 0xcd42dc42c58a6e 0x8413181850a7e 0x1a7c34a85df0bf2 0x1d5c3e682c50aae)) (q (w 0x1712162c415004e 0x23341c3898b0682 0x135c33d86750c6e 0xa8216dc42d04ea) (w 0x131a190c5870c3e 0x11c412084318672 0x255a289c4770b82 0x2b3229bc4a1137e))) (q (q (w 0x20b230fc5f30bb2 0x289c398463b84ee 0x2bc02c840c8cef 0x9448d40598842) (w 0x1a5e3af8924804b 0x1324226813d12a9 0xa0236fc407145e 0xdcc1404207840e)) (q (w 0x265c4c485a88e1b 0xfc409e86b28ebf 0x2602359c4c5098e 0x273420c47758b22) (w 0x17d43318655090a 0x205e51180fd0be6 0x131c1f8813d0d69 0x7ac4c8482d898a)))) (q (q (q (w 0x170a441c527116e 0x220c3a1854907ba 0x1d3248cc9970b26 0x340048547141e) (w 0x2f44d38abb001e 0x13b42c9891911ee 0x1d364cb8bff1106 0x2b2448cc5b30721)) (q (w 0x16a42a4893d0b26 0x164e45b85610b5e 0x1a4c56488b11231 0x13a42a489199576) (w 0x2462492c5930a4e 0x27542c9852709d2 0xe9a274ca95124a 0x16cc3374593978a))) (q (q (w 0x2b5c4e549258c82 0x10f6274843d0882 0x10f42ad85bb0b51 0x1dd447b443d89d2) (w 0x13a421e88ab0b86 0x13a62768af2887b 0xc2c3a185490b79 0xdc43cb430b943e)) (q (w 0xc2c2c487df0b6a 0xd54157430b887a 0xc6c56d80d90ede 0x162416385790af6) (w 0x2c8421e830b115a 0xb1e3a6843d0596 0xc2e07681991119 0x6540408aeb0305))))))) (q (q (q (q (q (q (w 0x1d0e0cc88308b6b 0x15923a6cb430f59 0x2b7c0c2476f888a 0xdd439047758e42) (w 0x2bba3efcae915de 0x1f7c3d7883186d2 0x22361ba8aee8fbf 0x21fe020810910fd)) (q (w 0x2c1249cc15315dd 0xd4c1a749578492 0xd4e0508176869f 0x17c431789570709) (w 0x3a40c3895d1186 0x1f9409d813305ea 0xca43c087df0e8a 0xda43d7821102c2))) (q (q (w 0x255e03b872115de 0x2bbc0ec805f1581 0x6e4022895701be 0x26261f78b0e9303) (w 0x3cc5974991816a 0x98c2f88b13030a 0x1fb413a859b107e 0x1fc44c884271532)) (q (w 0x4e41918227045a 0xb401887690fa2 0x2604009808f0122 0x1f0c3a2895701c6) (w 0xca43c087df0fce 0x1143f181b902c2 0x1c8457783690f5e 0x84322403180ee)))) (q (q (q (w 0xe242d0862f08d6 0x3ac50887f11146 0x10b421487ed15f6 0x135c26984270856) (w 0x1f9410a867b0d62 0x1f7c3f387c30e8a 0x1ebc0f087e30372 0x124c49c8aef06d2)) (q (w 0x4c407184b881d7 0x159a215c22d07da 0x10ac118812d06a6 0x2dd24abc0450372) (w 0x9d43f689570646 0x1da43e880eb04da 0x23c048802d005e 0x2bbc1b487af008a))) (q (q (w 0x2d2047c0771272 0x2a62223c06b088e 0x255e0dc835301c6 0x168c074816d0d61) (w 0x255c2b3850d0856 0x111c50887f11146 0x1140dc87df0fce 0x1dc49c8aef06d2)) (q (w 0x5b639080310926 0x14c0a6c14d03b1 0xc40478aef0372 0x21643b4442b8e42) (w 0xd040ec86370112 0x21140bd80df0cf6 0x10ac05a842706a6 0x6e43ef816d0fda))))) (q (q (q (q (w 0xda43d780450fc6 0x23c249893915de 0x5da044c7210062 0x1f4404581d901be) (w 0x27c051876901d6 0x23c044826d050a 0x1140dc80770062 0x532018c7211272)) (q (w 0x228c3aa87e915c6 0x1940358a110fe2 0x109c21680ad0fa2 0x6e43ef87e709ae) (w 0xda43d780450fc6 0xa143b4803115de 0x228c21f87d08113 0x18dc10a885d010a))) (q (q (w 0x1d143f280890cf6 0x6e43ef87e70f86 0x2bbc1b487af008a 0x1da413680310e42) (w 0x16bc4514089850a 0x22e3d787df10ba 0x135c21389890159 0xd404586351102)) (q (w 0x4e407180df0232 0x8ac3b480890276 0x1f7c3f38285044e 0xda402287e30372) (w 0x22a044c03115de 0x21742ac82f50a1a 0x23e3d787df04ea 0x7ec01c81250461)))) (q (q (q (w 0xe9c0ec83e907c2 0x187204fc0e301be 0x12c00e82c30ade 0x61c42182e305ca) (w 0x3a41c287f112ea 0x4ec09982f50646 0x1f0c0478281013e 0xca43c087df0fce)) (q (w 0x19ec31385f90c6e 0x109c4228675119a 0x23e57783690f5e 0x38c04fcb7b0709) (w 0xf9c50883a71146 0x211433d8637011e 0x2ac213806500d6 0x1f7c3f380890166))) (q (q (w 0x1ebc02287e30372 0x1c8449c8aef06d2 0x228c47740898062 0x1f7c3f38a1102f2) (w 0x2c4c386408f8f5e 0x23c09980e90147 0x1f4433d86370bf2 0x2a64222884501c6)) (q (w 0x2bec22380b3084e 0x1f7c3f380890fda 0x1140f087e30372 0x24e457783690f5e) (w 0xa044c0310e42 0xb9400e804b0182 0x18840c3818305c6 0x3a404f862f0be2)))))) (q (q (q (q (q (w 0x1d1409d813305ea 0xca43c087df0f86 0x1ebc02281b902c2 0x1c8449c8aef06d2) (w 0xe200ec0890926 0x1ac0ec83a707c2 0x89c11180ab00ca 0x38c02281b9024a)) (q (w 0x1ac44e408f81be 0x2c4a04fc0ab0462 0x22c3e8862f0be2 0xa14115876910ae) (w 0x3a408c8033013e 0x2a643f6808f0272 0xda40dc87df0fce 0xc4390804515de))) (q (q (w 0x37c07180890926 0xd41f7408b803a 0x4e40ec83a7011f 0x89c115806500d6) (w 0x37c04580b3015a 0x224249801d01c6 0x1140dc87e70062 0xd3c595401d911a)) (q (w 0x6e449c8aef003a 0x186c07081788063 0x2bbc00e834f0062 0x21d200ec1b91272) (w 0x61c2f8862f1612 0x155c29c863a8063 0x9dc2fa88cd0c26 0x217404287668113)))) (q (q (q (w 0xecc20a408b84ea 0x14fc32680f90832 0x21404580211626 0x8635c85f104ea) (w 0xc2a045c85d0c5e 0x2844456409f84ea 0x13ec28883ae8183 0x49629e853901d7)) (q (w 0x3cc2e686490fd6 0x1a04466826105ca 0x18bc319883f0c42 0x1f7c3e1874510ba) (w 0x214041808103e6 0x72c075413b84ea 0x8d41238681119a 0x2164307862f0c66))) (q (q (w 0x19f40eb86490692 0x2040428af50b9a 0x22c2075c2750106 0x1764173829f0596) (w 0x4fc07981830be6 0xbdc3d387ef01d6 0x1c0c09d88a305f2 0x1ebc04f86e9003a)) (q (w 0x1f7c3e187450fca 0x2b7c3c081f309de 0xda43b4888d0e42 0x2baa075c7e315de) (w 0x15740c2814d8282 0x1f7c3e187450e42 0xd242e783750f02 0x1ba42ee801d0e06))))) (q (q (q (q (w 0xbec17c82f70c2a 0x9d45e582651166 0x1d143f28aef0f5e 0x1e040f984ef0fbe) (w 0x2bbc1b4816d8ed2 0xf7c01d41fb81d6 0x10e44e08617043e 0x9dc13286150bce)) (q (w 0xec2f186448077 0x5c1ef811d08ce 0x270449d861709aa 0x1f943f18439181a) (w 0x22042f387df0f86 0x9dc132883f0c2a 0x5e3b481f30d9e 0x87c1ef84670499))) (q (q (w 0x185c2ab84d50136 0x10e460689c11276 0x1a5430a88810bce 0x1f8c13b8265107e) (w 0x5c17282e7056e 0x9dc13286110bb2 0x7cc07581fb0d9e 0x1f7c3e187450fca)) (q (w 0xb6200bc7690f02 0x2f2c46288a30182 0x223439087e70fbe 0x1da441887af04ea) (w 0xbec06086e88077 0x1ebc3f387811146 0x15541db86b68137 0x1f4409e85391282)))) (q (q (q (w 0x20fc010818504c6 0x26c42e862f0be2 0x1f9c3c0803b03da 0x85434f80170fd2) (w 0x1f0c44687210fca 0x1f7c3d782750e8a 0xee3f588310ed2 0x6143e8813d1109)) (q (w 0x217431785f10042 0x863ef87c30e8a 0x2bb44d985211639 0xec01088a31566) (w 0x1fa43c08aef0fd6 0x1ebc4468721002e 0x248a01dc8310ed2 0x215c210842307ee))) (q (q (w 0xe8c2c686c08137 0x1dc04287d10136 0x153c3f3803b01d7 0x1c8400b87e90ed2) (w 0x230a00bcb53111a 0x1f7c37482d905f6 0x135201dc7210f02 0x2afc3ba411d8872)) (q (w 0x2c1c38185f101f2 0x12a41a083570b36 0xe74322866b0b86 0x119c201854307b6) (w 0x10e408e85570ab2 0x1a7c08d87e3171e 0x2b7c10a803b0cf6 0x1ebc13a80170d9e)))))))) (q (q (q (q (q (q (q (w 0x2bbc44687211062 0x1f7c3e187450fca 0x270200bc7690f02 0x17843f18b8f042e) (w 0x2f2c02780ed15d6 0x2b7c3ba8ad50c76 0x1e043e187450e42 0x18bc41f85f104ea)) (q (w 0x18d444086330bca 0x1da400b82f510ba 0x2bbc1ba86cf0fbe 0x2d4c570887c8237) (w 0xfd43e88ae312e2 0x13c55f89590c9e 0x61413180f903da 0x1f0c3a288c31796))) (q (q (w 0x1ae441f85f104ea 0x220431988cd0c5e 0x13e3ef885d0c6a 0x1f4408ec443124d) (w 0x1f8c0278077010a 0xbd457787810e06 0x22343908769002e 0x5b2027c11b003a)) (q (w 0xbd41bf87810276 0x3aa09dc769002e 0x842dc40eb8fce 0x3e409e8abf1282) (w 0x1fbc07588c3030a 0x1f9c3c087c30e8a 0x17c413a854f0652 0x5c17a885d0c5e)))) (q (q (q (w 0x7438187df0ed2 0x1f8c09d87e9009e 0x2bbc08d888d0e42 0x3ac5a940178f4e) (w 0x4ec3f480170076 0x46c44687210fc6 0x5e3b4854f04ea 0x2bbc00b83690f5d)) (q (w 0x7621684d6802f 0x16f4360840b0799 0x1b0419d8b788043 0x13e2c48aed133a) (w 0x5e5778373002d 0x20f2075c21b0d15 0x15942b0826d0a1a 0x4f40ac87748237))) (q (q (w 0x3e455f413b8fbe 0x2a120b6c185030e 0x238400d41fb8bc6 0x1fc11d827309aa) (w 0x22043e886cf0fc6 0x2a6435c88390bca 0x18cc31a842711ee 0x1c0c08d862f0c62)) (q (w 0xd041ab85bb070a 0x1f9c3ef87c30fca 0x2a642b3401b8b06 0xe24367826d0237) (w 0x87e3f387df1602 0xbd445185271565 0x20c45a980170fda 0x93654c8568848f))))) (q (q (q (q (w 0x1fb41a7c3551515 0x131a1a9caef002e 0x13221d7c575067a 0x46a031c33f00c6) (w 0xebc031813b15f6 0x14a410f862f0be2 0x228c2e18547074e 0x16242c6861b0fe2)) (q (w 0x1fb43f387810b1e 0x20c43d78b53002e 0xd4c57783730ed2 0x232c4ef411b8b82) (w 0x15f411384710ac6 0x16242938ab3116e 0x151c4ac89408277 0x89c2b185670596))) (q (q (w 0x1f8a10fc7e70446 0x1b3c56f87d1170a 0x1324224844107e2 0x159c16585471282) (w 0xece35c87e70ac6 0x117c22a80e71075 0x2b7c56a803b01d2 0x9b457d82290d9e)) (q (w 0x15ec2be821f0766 0x1c845a980170fda 0xce41b9876906ea 0xe143178357066e) (w 0x2bbc1a8861b048e 0x1f7c08d834106a6 0x6a01dc8310f5e 0x2fc43f4401b8b1a)))) (q (q (q (w 0x6c01d850d0a3a 0xe14318813b0fe2 0xcdc30d8211048e 0xd4c08d834106a2) (w 0x20c43d783730ed2 0x1fb43f387810fbe 0x5e5778b53002e 0x183200dc0770309)) (q (w 0x216c02682f9038e 0x1e2201dc1f30712 0x259a026c79111fe 0x161a08dc62f0d52) (w 0x1a9423f84650ada 0x116c22c82b08277 0x92416088de843f 0x2e408f8219002a))) (q (q (w 0x8660c381210712 0xe1413c827d17c5 0x10dc3a34247870e 0x8641c242798866) (w 0x1ea417e87928433 0x76c0ec829884fb 0x1cbc0138a228583 0xbf442e43538f1e)) (q (w 0xece3c787bd104a 0x9821e6cb630f61 0x176c4c5426184ea 0x100e12c85c287eb) (w 0x3a407e886f0fdd 0x1494412442b901a 0x10fe40682f505fa 0x111e433832f11cd)))))) (q (q (q (q (q (w 0xcd4233c82f070d 0x12a60428447065a 0x2cc05a805300e9 0x1c4c0c24053808a) (w 0xb12288c07b0872 0x21421681851172 0x9d4254453d804e 0x1576202866c8a9f)) (q (w 0x12022b6c3690481 0xfd442c459b92ca 0x16e6021813687eb 0x118406980cd026d) (w 0x11c508832310e2 0x176e29583a1073e 0xb122f0c2fb14d9 0x1d5c04282150cb2))) (q (q (w 0xb16013880b0f9a 0x178e17e894b10c9 0xb7e43a82df1165 0x135c1ea81fb042d) (w 0x99420b809d09aa 0x20fc35c85e51102 0x10bc31786330c6a 0x29e05480a6813b)) (q (w 0xb92054c07b1189 0x85e07681fb85f6 0x234a20bc19d17f5 0x1796139807b110e) (w 0x2d22f3c45b03b1 0x2fbc511460d837e 0x6641e6461781fa 0xf365c986eb0e46)))) (q (q (q (w 0x1fd230dc4091551 0x60c396463b9752 0x193e31b85f910ba 0x120a28bc3d70a2d) (w 0x172a335c49d01e2 0x101421145cb800a 0xdc4cc466d884a 0x11344aa4037841e)) (q (w 0x193c0c1871a841f 0x85c0ba464f8bf2 0x19f60c385f30bb2 0x2632345c16f00e5) (w 0xdcc12046b782de 0x1ba616482b08d9f 0x1ade17e849b0d6d 0x42c46585130981))) (q (q (w 0x1adc00b89331306 0x256c460813d0c82 0x9c3c784c71226 0x2a4c16b87fd104a) (w 0xda45d78bbd06ea 0x7cc33e44c18482 0x2eec5dc808501d2 0x275c5ef8b21091e)) (q (w 0x77448b892f077a 0x56c0ae84c31196 0x11cc03183a709ba 0x170454584c109be) (w 0x1e3c140880503d6 0xdd454982d7004e 0xef612086cf177a 0x1ec5da8b691641))))) (q (q (q (q (w 0x61403a8077010a 0x90409e815d0e86 0x162239c6cf0502 0x11143b785bf045e) (w 0x16603b807b0dae 0x11445cb88610c81 0x21ac00b86f3179a 0x1e3c1fd805906a6)) (q (w 0x16626484c706ea 0x21ac5c284271769 0xff4042841500be 0xfc455480591642) (w 0x17c435c84730992 0xe4417e83850c5e 0xd441aa8357175e 0x2a4c1de8341069a))) (q (q (w 0x90440282d706ea 0x2ef43c786cf0502 0x1663fe8825004e 0x176c13985e11771) (w 0x2a644ad86d714ce 0x1e3c293856709d2 0xe9c0c88baf004e 0x170c2a385c10b22)) (q (w 0x2ef402c83751526 0x90440286cf0502 0x1644d985c31812 0x251450243538482) (w 0x16a21dec3a10882 0x16ec1de83a70a26 0x149c2b385630816 0x26cc1a983550722)))) (q (q (q (w 0x166120880500b2 0x15b43c785e1175d 0xd4e013824106e2 0x1641368281010a) (w 0x9b41a943bd8d9e 0x282c127435380b2 0xc2c0f98bbb076e 0xe441a883710f1e)) (q (w 0xa341498423175e 0x1ec36b8445052a 0xef4590835300ee 0x9b4140824103d6) (w 0x2ca21a9c6cf00b2 0xed45dd8b5303e6 0x209412782fd076e 0x9041a886cf0502))) (q (q (w 0x93c50882c6849f 0xe441fb83710f1e 0x1ff42118421175e 0x111414a828d0526) (w 0x21403d8b210dae 0xa04120880500ee 0x1bcc367805904da 0x12cc4fc424f86a6)) (q (w 0x201459082c71422 0x14145dd428d8322 0x7b40f98527052b 0xd041aa88b30722) (w 0x7ac2a38a910b86 0x9b401382810482 0x2ebc12786cf00b2 0x10fc1c442c78322))))))) (q (q (q (q (q (q (w 0x20fc00b862f091a 0x2b4c13280e901fa 0x284450d8bbb03e6 0x6445d7828d058e) (w 0x9c140880503d6 0x1bcc367805904da 0x6463c7824f06a6 0x2eec4eb88d90919)) (q (w 0x5c13284ad03e6 0x18bc07480fd107e 0x7ac17e83891186 0x9b40138281100a) (w 0xd4c37986cf00b2 0x644412878f049e 0x64416b824102ea 0x904091824106e2))) (q (q (w 0x6460ae864080b3 0x93e462827502e9 0x3f43798bdf002d 0xb1e16e839f01da) (w 0x147c16bc3690765 0x208412081eb0a0e 0xefc16e802700b2 0x7b40f9862f1776)) (q (w 0x20840c3824f0be2 0x90402c82c7004e 0x215c211424f900a 0x1ec59086d70772) (w 0x20141278077010a 0x302c120870d0742 0x48e12081230482 0x2a4c13a853d0ff9)))) (q (q (q (w 0x237447a813d175e 0x2f1c2308b21170e 0x208412083a313f2 0x93e003800500b2) (w 0x1c26389170d81 0x17c431782d6858f 0x2a4c163813d131a 0xa0412789c306ea)) (q (w 0x20841208b530d9e 0x2014091802700b2 0xfdc20f424f8f1e 0x2c8436b88570786) (w 0x201403b808500f6 0x29c43fe42c78746 0x261432c853f1642 0x101c205821510ce))) (q (q (w 0x202c3e68757058e 0x2a4c1278027103a 0x2ebc13a89f706ea 0xa04120813d06d2) (w 0x260a163c0591042 0xb1c1d3845108ee 0x48c12083390b82 0xb12163c24f100a)) (q (w 0x23745d7827517fa 0xe9c44284071642 0xb1c26384c908a2 0x90414083751526) (w 0x201409180591042 0x2ef41208373049e 0x6460ad81908247 0x244a127ca5d10b9))))) (q (q (q (q (w 0x904091864101b2 0x2be40a6834a858b 0x18a4119886711ce 0x173c2fe833f15ea) (w 0xca4121835503ae 0x8e20a6c2f705f2 0xd0416f860f0106 0xbdc0a6823f067e)) (q (w 0x202c3e6875705f2 0x9040c88027103a 0x164410827504ba 0x190405b8bbd0f1e) (w 0x4943fe414d8246 0x173442d8acd0c92 0x20fc3108681119a 0x18cc04280810106))) (q (q (w 0x53442e8bcb0c5e 0x20743e6875703e6 0x1644108275004e 0x190405b8bbd0f1e) (w 0x10ac17241258246 0x1dc04286211642 0x53442e8bcb0c5e 0x1e3c01380591042)) (q (w 0x22141e4414d977a 0x7b44fa89c3179a 0x4945dd8a39029a 0x19041ba8a93058a) (w 0x97402c880503d6 0x9040918191177a 0x5365e489c2824b 0x28e428f83e31419)))) (q (q (q (w 0xd5411e833e847f 0x342958a4c847b 0x27c37984b70636 0x7cc41083751526) (w 0x4940a6823f1776 0x974120880500b2 0x2ef43c781eb0246 0x794158823c801b)) (q (w 0x644092800b001a 0x365de82410246 0x9d4544853910b5 0x131c5e488d8813f) (w 0xe8450241258776 0x201409283c9073e 0x28e412081230322 0x90409181eb1762))) (q (q (w 0x233404f8bbb04ba 0xecc317883f0c66 0x34412837f004e 0x1644108bbd0f1e) (w 0x115c4b44125903a 0x22c2268616847f 0x8fc59084c7010a 0x28e41d483751526)) (q (w 0x27c5dd81250c82 0x18bc319883f119a 0x3441283b305fa 0x7ac1bf8bbd0f1e) (w 0x20743e68757100a 0x64401380591042 0x5d412e82410246 0x36120870d0482)))))) (q (q (q (q (q (w 0x135a013c49b09a5 0x21410a40598936 0x206c12686d28117 0x2d1204fc27504e6) (w 0xee41d384c708e2 0x48e44280410072 0x1fe2092c451098d 0x5d600685b3094e)) (q (w 0x1dc5dd809b0fb5 0x61c0f98b130da6 0x2a4c10b80ed15aa 0x207c4a3859106ea) (w 0x2b24402849302ea 0xa04310835106aa 0xe1431785f10d9e 0xd045de878b05f6))) (q (q (w 0x1c241a68baf0346 0x342d9824106ae 0x3b40b2811e82eb 0x17a41ba8a930e86) (w 0x1e2c17d83850c62 0x2ebc0d18341177a 0x9041ab8709069a 0x5960ba800d0b66)) (q (w 0x22040b284d30ff1 0x1e2c17d83850c6a 0x2ebc0d18341177a 0x9041ab8709069a) (w 0x5960ba800d0b66 0x7b40f9850d0529 0x188441c88650b46 0xe142b7862f0c62)))) (q (q (q (w 0xd040f5819512c2 0x1e2c17e83570e12 0x2ebc00685b3177a 0x2a4a0bac241069a) (w 0xa040ba819186ea 0x207c12083730482 0x21d20bac00d0b66 0x15a407e808504da)) (q (w 0x27f41ba84051526 0x16ac50884b50b76 0x2ebc1a088050b5e 0xa045de878b069a) (w 0x149c4388b53051a 0xd441aa8ac90646 0x16cc0b286ef0482 0x6ac0ba8217801a))) (q (q (w 0xd345d783570e12 0x342d986cf0482 0x5b458a85b482eb 0x2a4c21a8a850e8e) (w 0x17c4440837509ae 0x18bc31a84cd099e 0x206c13a88590962 0x6ac367828102ea)) (q (w 0xd043e4874f1006 0xd5c384834d175e 0x16cc5de878b0482 0x342d987f9001a) (w 0x8fe1d6881682eb 0x2a14322843309a9 0x18d42f8888102da 0x129425183850c5e))))) (q (q (w 0x200c0c8807b05fa 0xa0438487c90e9e 0x2ef43c587f90d9e 0x16cc1ab817517da) (w 0xd345d78341001a 0x17bc26a41918482 0xffc267890100ea 0x21407487470fb6)) (q (w 0x60c2da866f00ee 0x4f40ad815d030a 0x1c243e4874f1006 0x1b3c1408bbd0f16) (w 0xd5c1a68baf17da 0xd441aa8ac9008a 0x16cc0b286ef0482 0x75801a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1982578),(7,1026919682631073939),(8,657604719695413264),(11,14362787926),(13,1288108110657085466),(14,12987016787981637378080),(16,1099010265910526159),(17,846849518089030855946956030024),(18,72846340893923491622494343),(19,12987052816778924843040),(24,549912921612689062071761653171611609776142),(27,8486439136440018600103),(29,29233400303439875901493617949847202666942040473632),(38,931005871429744064899861381174),(39,1121529913985687731),(41,4219246330294658387534535309074577),(42,6936750478822166659216),(43,6494024117452704669832),(44,12987052816778589241376),(46,972895731307823254),(49,6936818042713322913946),(54,62871706577759590912499848),(56,39216363952735839507381492535377657994),(57,10551785325185745502233),(58,479165097434406162726948835009132484952095),(68,86744597003439445391958033),(69,71946493708433412669367604883407241247),(71,70125667467947568205463687),(76,62871780463815627174445190),(77,8523422699330978586766),(78,3579405733429425312275255603168833065829146638),(79,4787223139556616566712033201233967),(81,10552379826725038841878),(83,7711585796857854591121),(84,14508844000472858901004305),(92,708186330525489717430808944659),(94,1121528813870252205),(95,103375628089503363965288518),(96,9187573048774825017497),(99,534854176828936409132123234440),(100,134700644655253),(101,116560246309013),(107,133605830647955),(114,954879131560116373),(117,2271889873848535090615370587144226),(136,1022435325195247754),(139,65289927304997658451706002),(141,1020135437826175646525613670425),(142,1040445326866129038),(145,37887196794271075971447588481408286855),(146,14430150810),(149,11843318655411645177888),(157,123323051700608133906350132),(164,14206428078128464511811598),(166,9187559537975674495115),(175,837756402579759239),(178,16241893401),(182,8296213649545309759541139105619982),(183,10588976082247068614688),(185,15200662100674456518688),(186,16241893464),(200,133053591527441),(201,86871888756769),(210,702645114417979425),(214,105563317993505),(215,8892168412026620747834),(222,7121289975503831335057),(229,194621209395299),(230,91819019944070),(231,1067478468093370536),(232,98416089710726),(233,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,1982691),(250,2089335797133173826439968242941962),(251,10846928735012546469894),(252,10847144907794660253702),(253,11437274089914821189654),(254,1085494517078286505),(259,1044962122311065646),(261,819750800968704134),(262,1035927981531660455),(263,63774084003459423694700566),(266,71946493676246668789299004826024402958),(267,9187568552321016512544),(268,239478555724302879372056982676053456799775627191435274),(271,968389930576674995),(283,1080966172666880043),(284,2170465435547780508135207559380998),(285,12987052816778052313120),(286,842270998464249995),(287,31133049944360135990435854),(288,1982650),(291,7870367244415686452791706793541649),(293,500915584819723041118006952914951292125218),(295,279794095989347741577211330592),(304,11142342363015744405542),(316,117269494288329120636485649),(318,9150449853946866901047),(319,123616834470152191827386402),(320,1425454),(326,1121529364296704078),(333,1080969475564880016),(334,7084382990303170535576),(336,11289920815357093109778),(339,34155991763778151293124625),(342,1094477525801844870),(343,837769598330101906),(345,1089973376486105234),(346,1349350272047792569611518550783156927389179926),(351,7626485626920758319577906935300162),(352,72542633523834856305410182),(356,1482931),(357,1884387),(358,133605831139509),(364,963870386419859479),(365,604148894904734397926891446304),(389,2398324453952576544793),(391,102266997989522),(396,98967590600800),(397,136903694655641),(400,35365286459710967164330002),(423,16174768301),(433,815239504021635225),(462,14794739153262386675778),(466,1121528264047395029),(471,134706483388595),(472,12027736546106405347334),(486,105563720712225),(494,1121528813870096557),(506,279807093454649707523289243680),(513,12617883789),(518,130302598029450),(521,29319698112943136233275424),(523,10551830369978246414353),(526,1085481323207401670),(536,14094409915),(542,136905372664015),(547,160950038534037874867708354574),(548,1085494517279621265),(551,1522279351851835410),(553,133605092925618),(563,19647258394216945615585294),(564,113652751966364216383176756),(566,16617236399593237087901235419493253126),(587,20106601897586841678289148997976522786),(596,23878683279857277890461727),(597,1121521666105204940),(598,1026940026482163865),(600,29319845722916825407553568),(605,75264598406561664846864536),(606,136354006220952),(607,819754099772031030),(613,124808127209626),(616,30226576963107594317611036),(621,15906513073),(622,1117027414004367540),(623,136355885244595),(624,4316799350066922192914),(634,936862535436583047),(635,1042418959786412277015595376678),(636,36573843430029008950460454),(648,2292179709579346624818027962777617),(650,13282160193960348811304),(651,297137347494756763937762803746),(658,75264524628593670587252920),(662,1117024664621465800),(663,1117024664621465768),(664,55616823422433217888854151),(665,74962293182703809685225672),(666,74962256293718157952106630),(667,4888575734109611359928573638164505),(678,131957301805228),(679,34155069282443334821085215),(681,34156139369260888915304480),(686,7564079388915934544008),(687,63174011941252126548869255),(703,133605831123131),(707,1675403390463148084),(709,1121529913046163637),(713,1026932878649581715),(714,8486430102296889712670),(715,837771247731761298),(717,29319698144469983294652438),(722,53199119357155448965939336),(723,9150620988537844391975),(726,12322785372643577421855),(728,9187577559522083152025),(732,65289410679054060817121415),(738,16376103021),(740,14351864145614343323654),(741,1035945575932190859),(743,14315123789751604543522),(744,2312442300355490579888528234397714),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,3449143),(749,75264561522079068555911321),(750,3514655),(751,3547439),(752,19647073926776208520060942),(753,36572404367797585294180384),(754,19647110815764054913835025),(755,968389929703915654),(756,3449113),(757,3514649),(758,3547417),(760,3383583),(763,1121530462063755417),(764,3547423),(765,14499591230488700059682),(767,247606446115881701997610811420),(768,14499591248083033849922),(769,3187015),(770,13892796555),(773,3350823),(774,62871263855890825760309384),(777,3481903),(779,26297162157928485549760526),(780,3186995),(781,111611974221965),(782,282270278373146871828672757766),(783,10588822942266880737311),(784,3383607),(785,864771402066083904),(787,3547447),(789,9150548930945954291766),(790,711649014735487006),(795,3547457),(796,1040449725516685447),(797,125906967576609),(798,3318087),(799,14942313105852063088706),(801,1080944184179867760),(802,15052993570294320398402),(803,47153494035810483368894497),(805,1116972981198831736),(807,8782877627634299040958023794376726),(808,3023183),(810,3481935),(811,3514703),(814,3187027),(816,3383639),(817,3449175),(819,3514711),(821,12618009843414642122777),(822,113813212414094),(823,80273610948714),(827,1085462078800461854),(828,3579064710499651502097),(832,3383655),(833,3449191),(834,3481959),(837,20106358449241106022527410030688550937),(839,1085481323139948679),(841,1026919683100868776),(843,1116998272919207993),(844,1998909),(845,1950094376806252576),(846,1121529911972421813),(848,1801504180029521972),(851,34156139261156903793066016),(853,36574286124867380446691360),(854,4464634531228745654297),(855,9150422813660022513722),(857,7747992842361058353166),(858,23879015370781403396653070),(859,299610809168213914323033251866),(860,3383631),(861,1581102),(862,1522279351851835399),(864,16376529100),(865,16308994229),(871,1982639),(877,869295894763380881),(879,71636418373601597629653014),(884,133053122240658),(890,136353804386393),(892,8296213655892576140887563882962958),(893,14094327955),(899,810742502202245148),(902,1531950),(906,111611974123661),(921,116009685147786),(923,819735405792378934),(925,837749804301860922),(927,80273610948704),(929,2398346975798534291481),(931,14315123807345938333762),(933,9187564043225576104141),(934,9150512907648506642489),(936,1445722007819452472),(938,299615645461891771489036132384),(940,596758433233301074223644999712),(942,972895730905047175),(943,75264635367604908268863694),(944,950373334117474446),(945,8412683685340961161351),(949,123615100291544634567647238),(950,132504909906065),(952,122105197422654854925770786),(953,846764701413171340),(955,133605831155925),(972,1117010367815032890),(975,16309215386),(1003,8486430115490425069607),(1024,614091710584567810178229362838),(1026,1982693),(1028,1080962878159519856),(1033,4665345443835390588589431562035232),(1043,133605160050886),(1044,12322934001327489499206),(1045,1026940026280878283),(1046,7747988333813628657678),(1049,1117019159009239136),(1050,3088695),(1051,1292568830941724704),(1052,3449209),(1053,3894678253593903689401101198688392),(1055,3383599),(1056,12654903332112488210463),(1057,36574286124865180886564896),(1058,12986944725439260139551),(1059,13872496542763753201752),(1060,1292586425275514912),(1061,1589788262728384526),(1062,74962256293719262832951494),(1063,1450157),(1064,16309215434),(1065,8412692695292820635790),(1066,1933429),(1067,1026937277300465809),(1068,11806425149670160719904),(1069,11142297321521979711530),(1070,11806425149669892284448),(1071,11806208971389213605905),(1072,8412683683694915035271),(1073,105563720646689),(1074,11437526296992653131814),(1075,14508844018487257410519054),(1076,18438295676613867996438542),(1078,1080959577744744497),(1080,1121523864993988761),(1081,136905506832562),(1082,19647258394216945615552526),(1083,103914385440826),(1084,1121529914053034196),(1085,1121529914053001416),(1087,6752269527285920596103),(1088,3514721),(1089,1121528813870317737),(1090,13893214362),(1092,1445722008624758840),(1093,2629943),(1095,1292563332980850710),(1096,195611453197918226425913270294),(1097,229),(1098,2810143),(1099,1292581477405999126),(1100,12655011433898922795096),(1101,2547999),(1103,1950085030084919310),(1104,2810191),(1106,1117010367546597430),(1107,1654931),(1108,1116998272918749241),(1109,1876156),(1110,136905506881720),(1111,16309330098),(1112,136905506963634),(1113,19647258394225192422604814),(1114,34155733468823776722681870),(1115,136905507012824),(1117,16376045725),(1118,255042247670909137507758366745),(1119,289712427268365146958739079202),(1120,14094557323),(1121,19647110820264355939139598),(1122,14508844000472858901004302),(1123,132505111175335),(1124,16711983288),(1125,132505715417264),(1126,3481969),(1127,7637771781922016583734),(1128,1040445877024571527),(1130,1116998273120780461),(1131,64987400504012844940984455),(1133,113808983597127),(1135,2028404384168011861222355525255174),(1136,13872496542762679066649),(1137,455616342022563348727372857480),(1138,1116998267818156087),(1139,19647258394225192691040270),(1140,936862532081139847),(1141,87421577379936),(1142,4464580488031405129753),(1143,1441255788969918496),(1144,1116976274834137143),(1145,132505111339181),(1147,1085492868750647503),(1148,13872496542762075086873),(1149,108202661326189092844003375),(1150,11806461178466844147744),(1153,1441216206551318560),(1154,1094493471136735379),(1155,7084261359569871495198),(1156,1117027414004408500),(1157,1445686270402904086),(1158,19647258430258388293386262),(1159,127008760782983),(1160,1540213),(1161,14094393491),(1162,1933493),(1163,1103514963975757970),(1164,1121521663621824680),(1165,1085481323139809415),(1166,1085497268072161446),(1167,282280555201983913344918634514),(1168,16711852220),(1170,133050705985670),(1172,1040449725315760270),(1173,118211594215559),(1174,936862535503896711),(1176,125358889902268),(1177,968389382498336903),(1178,13872496542762007986201),(1179,136905573728361),(1181,12987016787981636993041),(1182,1121528812326559913),(1183,133605160050838),(1184,1094500067468443802),(1185,12986944727638752886809),(1187,136905573990569),(1188,118211594494102),(1190,6715263390866586460175),(1191,6715398548333900587023),(1192,1261651),(1193,1292581477406097430),(1194,26599578134303431016529942),(1197,14094549196),(1198,16926990841650492131688462),(1199,26599578134303431016529945),(1200,36574286084320138514333728),(1201,240186966941167111731060932625),(1204,8523422699330979029146),(1205,10551974491763392094230),(1206,1040449725517127830),(1207,62871780463815627778539664),(1208,13960339595),(1209,26296202859679909463449626),(1210,29319698112917294823981078),(1211,26599578080272879938953242),(1212,1085494518957400233),(1213,133605831123154),(1214,114363102445583),(1215,55616491349509745386070151),(1217,118761685926023),(1218,114363102478471),(1219,136354006221005),(1221,111225344855148633803726895),(1222,10551929453568162258970),(1223,289712427268365160154757873716),(1225,8560329705974532849870),(1226,1040455772629557383),(1227,1121530463808970968),(1229,1040455772696862855),(1230,16712098028),(1231,36574286156395326617550880),(1232,9187573055923261432008),(1233,11437373169657520209951),(1234,1040450275608510671),(1235,1121528814205984976),(1236,279794095952431733781381193750),(1237,1950162546862784544),(1238,1044962122311327951),(1239,14295728282),(1240,12618009843415447429145),(1241,16711639221),(1244,12655011418502538395680),(1245,222109201236019),(1246,1117024663345430617),(1249,1121528263913078984),(1250,1720347),(1251,1654811),(1252,614427),(1254,680011),(1255,118211594018951),(1256,16376537293),(1257,972895731106177177),(1258,132506990543021),(1259,1085494518957662409),(1260,132506990485680),(1261,1441249191900151840),(1262,1085481872358776937),(1264,133605831139541),(1265,1044962120432017577),(1267,133605830877365),(1268,1040442028130115750),(1269,132507057668302),(1270,8892371093253520957623),(1271,14352192925980401221638),(1272,7933036814230610911367),(1273,133605830836341),(1274,127008761258150),(1275,15839223963),(1276,133055269953741),(1277,1117020815256895700),(1278,133055269994698),(1279,968388282986668167),(1280,130305752416427),(1281,113263389130890),(1282,1089988771796598988),(1283,941365585442832528),(1284,133605831139506),(1287,1121523315976560841),(1288,1121521666105114777),(1289,10552483413916058386463),(1290,10551929468962868559903),(1291,8296297843674519892463142905856032),(1292,16308740243),(1294,127008761233513),(1296,65288746528717261354746001),(1297,10551929453568162258958),(1298,113647623771502378138214455),(1299,1121528809910419486),(1300,133605830877331),(1301,1999021),(1302,16308936861),(1303,15906521293),(1304,1121529913180627159),(1305,819750800968704143),(1306,134156727894231),(1307,8966135551548611543186),(1308,8523413684433464967302),(1309,968391031765778567),(1310,1040445877024710791),(1311,34155991763778153507848224),(1312,113804889874447),(1313,1044962121035997319),(1314,1040450824424702118),(1315,13758980284),(1316,1040449725315375251),(1317,1117012018358452376),(1319,1121523315305160857),(1320,5030644245775963120674594247737542),(1321,63169953139549035506647062),(1322,1040455773166624934),(1323,73450766964290252902662348),(1324,69823804979453883109982342),(1325,133605092892873),(1327,1094500067199631499),(1328,13557293213),(1329,1035927976296177703),(1330,1040450824827379878),(1331,927828394320977935),(1332,12617969311018801094687),(1333,16309387477),(1335,26296202859679909463449614),(1337,12322780866295170981919),(1338,837768498281513018),(1339,810742502202261534),(1340,864757654882017344),(1341,8855328947281171587153),(1342,8855364996965891448886),(1343,7600878270131204579382),(1345,1044962118284271751),(1346,123314123386407213708361757),(1347,8486466127797655748697),(1350,12483543070),(1351,945858186933665938),(1353,16241639454),(1355,75264635322574957832405161),(1356,1085492868750647441),(1357,14094393501),(1358,16309305557),(1359,1117010367815549017),(1360,133605160050823),(1361,1117024664621293736),(1362,7896134288640320413774),(1363,117657945587801),(1365,963149692244623915106269544454),(1366,7600878300365559554063),(1367,846764701547470988),(1368,119311374590104),(1369,136905507012792),(1370,7084252339176946802713),(1372,711635267551420446),(1373,124806650757288),(1374,1026919682631073959),(1375,123615100178952994481725446),(1377,7674777890850203615367),(1378,132503769030773),(1379,1121521114201645228),(1380,98967590600810),(1381,100949106358957323512569887),(1382,11437373169657520111647),(1383,11806208974138932191257),(1384,16174915772),(1386,2398328957001978265617),(1387,16711983320),(1388,8855301948225745174700),(1390,12322888959833724805134),(1392,16308986003),(1393,1040445877024596103),(1394,8892357580805170086023),(1395,1121530463808970936),(1398,16712097980),(1399,14362820694),(1400,136904835883177),(1402,122406174417886809864421391),(1403,72846304000435343800713398),(1404,14508844018487257410486286),(1406,70126220910809327057813656),(1407,9150404801458388541468),(1408,96718529974000387191210001),(1409,1085494517682217105),(1411,2398346971400487747601),(1413,15237406969485557424159),(1414,1121528812259319953),(1416,12953559208),(1417,10551893420373096783894),(1419,75263602025642968384438417),(1420,132505111232685),(1421,103916399558752),(1423,8892357563211104788625),(1424,16242032718),(1425,9150404794861318774800),(1426,206716307021912),(1427,11843201539279130247199),(1432,779210707002671249),(1433,55617266144289887205113992),(1434,1085494517749383337),(1437,106691651544554202632413198),(1438,864776900026572833),(1439,1022417731935420554),(1440,113643491624268673533354039),(1441,9150512902143969075257),(1443,1121530463137374361),(1444,8855473044873370263623),(1445,105563720744993),(1446,6862891410292029530143),(1447,102264380407942),(1448,102266662387880),(1449,16242098262),(1450,13825949774),(1451,1121529913180430504),(1452,16174653597),(1453,16644522104),(1454,7600896314764337471503),(1455,136905372803299),(1456,12483739702),(1458,711652310518341665),(1461,9187573048773214306472),(1462,131953878499435),(1463,16107651184),(1464,15436562534),(1465,8523418197380820164758),(1467,279803768576604378913216659487),(1470,1040450275608486038),(1471,9150553451042148909206),(1472,12483493912),(1473,133605092483211),(1477,786491),(1478,1523808),(1479,12987016787981636984849),(1482,7084387477404552478753),(1483,8412683688093565903002),(1484,15975389310328250949664),(1485,12886425664),(1486,1035928528602734689),(1487,12483747904),(1488,1499200),(1489,55616380669045303061651592),(1490,1302574),(1491,7748470262960195641433),(1493,9664159760),(1494,16107626608),(1495,16241918016),(1496,13893066891),(1497,4381475891122172345660233615540360),(1499,8892357582454706020559),(1500,16241590296),(1501,16242229350),(1502,1982647),(1503,945854338441560198),(1504,14094549131),(1505,65289853522512868277403784),(1507,133056813514957),(1508,13758849163),(1510,14429937811),(1511,16309199054),(1512,8375758671996754477194),(1513,614090803558058118686878875786),(1514,1121522214183026840),(1515,534854175943384603354314457224),(1516,118761685377159),(1517,105560230076447),(1518,105563720335393),(1519,8412683683695116361863),(1520,16926990787607296603275286),(1522,1044962120432033961),(1523,8855473083357954695207),(1526,85769021038625),(1529,12618036865013211848726),(1530,4665484102188652763256395961466894),(1531,34230825868731988208249214549339930655),(1532,10551893412126692392977),(1533,10551749296938616537105),(1537,1499182),(1538,936862535235281035),(1539,1067478470241116360),(1543,3894658446553275118810354003574920),(1544,279803768576604364068803043350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b4214816d0c89 0xea45cb8b21010a 0x1c243e4874f1006 0x1b3c1408bbd0f16) (w 0xd5c1a68baf17da 0x201400685b30482 0x1f6c30285e682db 0x123c074810b1626)) (q (w 0x1d4092816d0912 0x64436983751526 0x18d42f886b91102 0x128c1c280170c5e) (w 0xd0417e849b094a 0x1fe41408bbd0f16 0x5d42498bed0d9e 0xd5456481650dde))) (q (q (w 0xd5c1a68baf06a2 0x1d600685b30482 0x70c073810b162d 0x5341ba8bcd0cde) (w 0xe94295822f018e 0x2fb43678871042e 0x20141ab834d175e 0x1d440f8a4f0646)) (q (w 0x9041a883551592 0x342d981650dde 0x131a092c1750926 0x336073815b019a) (w 0xe8c2c885b11385 0xdd40e1414d8742 0x5b61918b17026a 0x18fc59080850061)))) (q (q (q (w 0xdd41ff89f91526 0x1f243a78803074e 0x1264140878b0682 0x3a43fc8b53092a) (w 0x4940a680cd02da 0x2fb43678075103e 0x1bbc0ba8493175e 0xd545648bbd02ca)) (q (w 0x16cc1a6835706a2 0xc64028241001a 0xfec42b808f1249 0x27f450289130386) (w 0x176c02380c706ea 0x5b4018839f0a56 0xc8c092814d019a 0x5d42498075103e))) (q (q (w 0xd5456481650dde 0x9041ab834d06a2 0xc6402800d0b66 0x1d608f81670709) (w 0x2ee434b868b103d 0x9d417b803a811f 0xdcc121828110ba 0x904194881b0a9a)) (q (w 0x342d9878b1006 0xbec03a89428077 0xec1468bb9154e 0x19c41d38a0f1776) (w 0x24842f486130c5e 0x17cc2fa85f1081e 0x3f44c6895b103e 0x2d4c48b8bc70d6e))))) (q (q (q (q (w 0x2ef43c5880503d6 0x1c240ca815b027a 0x170c0ac8a9302a6 0x1fe401885c10482) (w 0x10f201dc00d0b66 0x2edc24540cd8956 0x1bbc286810b0ace 0x1e2c40288e10b3e)) (q (w 0xf0c00685b3177a 0x1dc3b0848a824b 0x4f40c1818501d2 0x18bc4ed8124829b) (w 0x5342f985f11072 0x2a4c0a98709032a 0xc42e0858302b2 0x57433783c30ff2))) (q (q (w 0xbf401d824102b6 0x342d98bbd0f16 0x5bc0398bb8824b 0xbf40928493095a) (w 0x1e2c40280cd103e 0x1c240ca813d177a 0x2a4c00685b302a6 0x33601d824102b2)) (q (w 0x124c25784ad011d 0xdfc5de878b100a 0x54c3848195027a 0x564549800d0b66) (w 0x16e2047c03b0482 0x238416986ef0216 0x4962c1881f09ba 0xdcc17a88130501)))) (q (q (q (w 0x1e2c1208bdf0a4a 0x11441d389d7177a 0x7ac402800d0b66 0x1bbc07485b8829b) (w 0x1ac42fc80730306 0x53426e812505a6 0x27ac22883a7011e 0x1e2c40280cd1642)) (q (w 0x574337813d177a 0x2a4c384819502b6 0x170406485c302b2 0x1fe412081530062) (w 0x23e01d800d0b66 0xe9c5ef803f181d 0xfe5ec898308a2 0x1b4c01f84ab1211))) (q (q (w 0x79414082750a22 0x206c2a68373109e 0x4f41bf8805011e 0x1c240ca815b0cde) (w 0x150c2e081591526 0x57401885c3081a 0x16cc3fc824102a6 0x1a7a01dc03b001a)) (q (w 0x2c8413a898b0116 0x200c1b989850502 0x57433787c90e9e 0x54c384819502b6) (w 0x1fe42a181591526 0x151c40d84070816 0xc412085c30076 0x70201dc00d0b66)))))) (q (q (q (q (q (w 0xfe05880af007a 0x2802047c0911235 0x1ba2066c33f06e6 0x131c26480cd01b2) (w 0xc4120803b0b86 0xda43dc4031977a 0x342d982410062 0xc627581ce801b)) (q (w 0x2bbc24d8b8b0f31 0x2dcc165403b8b32 0xa06cca0908b2 0x540b187390f2a) (w 0x47c197804b024b 0xe140c380b90242 0x19a431b85f90bda 0x3bc0cc89550902))) (q (q (w 0x58c39c8002829b 0x47c197804b002a 0x60c0c380b90242 0x258435885f90bda) (w 0x160c2c48b5b0b42 0x53422683990afa 0x2a340cc800d01de 0x49200ac37106f2)) (q (w 0x48408f8049065e 0x3a40888183030e 0x17e42f680b916fe 0x2d6c2d089610d62) (w 0x114c2be85830b12 0x545778a0908b2 0x2a340068b9b0332 0xbd41b88b8106f2)))) (q (q (q (w 0x74c1e08bc08223 0x241455088270596 0x4960068a0908b2 0x22c42c48a2b158d) (w 0x4442498125153e 0x4461b8800d06d6 0x2e6c07781990dbd 0x14845ab86c115de)) (q (w 0x124c165899d1462 0x2acc45885891192 0xde4546800d115a 0x58e08883711702) (w 0x2a7c00ac3070029 0x2e6c5ad8b8115de 0x5961b8816306d6 0xddc140885d16dd))) (q (q (w 0x160c2d086b10c6e 0x1164092857d0926 0x2e6c0cc830702ca 0x340b18b5b06d6) (w 0xdc45c08379151a 0xe9c1a08a4682c7 0x160c4f68961098a 0x114c27382cb0afa)) (q (w 0x545778a0908b2 0x2a340cc8163001a 0xdc45c0830706f2 0x124c0928a9e802b) (w 0x545cf416586e2 0x561b88b5b02ca 0x545598b5f1161 0x56006811102c6))))) (q (q (q (q (w 0x22ec0748b4b0dbd 0x28ac5ab82f316a2 0x26741d384ff0a42 0x12d425b82cb15de) (w 0x162446485f70926 0xc544568ab31162 0xdc41bc8a8d001a 0x11542be4111802a)) (q (w 0x2d2c10741638b1a 0xfe409e8151098a 0x59627383a714be 0x5b600685710d81) (w 0x2f0404ccc050131 0xe7c1f4851b02da 0x58c1bc8a8d02ca 0xb2c27e800d06e2))) (q (q (w 0x40457781d30076 0xdac0748109021a 0x5427f82f306ee 0xb2c1b8811116b6) (w 0x22cc13a8b6e82cb 0x21428481ed1696 0x102c4b88b550792 0x17042de89d10682)) (q (w 0x54442884c50ae2 0x340028a5f07f2 0x2e6c27382cb151a 0x2a0c179416d8502) (w 0x5d61658b3f03a6 0x27e13a8b6d013d 0x213c04f8b4b1165 0x15840078341010a)))) (q (q (q (w 0x8042c785c316aa 0x28bc1fb840503da 0x229c50c82f30afa 0x5b40ba810108be) (w 0xde454683770502 0xe9c0b282cb002a 0x2e6c006816309ce 0x8da080c37106d6)) (q (w 0x5b6133826504ea 0x2f6c0d085b70f35 0x15c426341759736 0x17740c2813d0d82) (w 0x5b6006816d0c2a 0x26c0c8cbab0d8d 0x1dc03d808516aa 0x1b4a0cac2cb09ce))) (q (q (w 0x22cc13682730892 0x2d520e0c5b710d2 0x135c213842f12de 0x1b1c13982150cf6) (w 0x1e5439c8281151a 0x163c34c41cf8f3a 0x112413681af1166 0xec0b681c1039e)) (q (w 0x7b417880d90a02 0x4041cf8b9b16b6 0x2e34088836b02ea 0xb2c1bb8281032a) (w 0xde4546800d02c6 0xec44b410186e2 0x4341d4818715de 0x404179850901d2))))))) (q (q (q (q (q (q (w 0xde45468175032a 0xdac0b2816316b6 0xa040888371002a 0x40600682cb06ee) (w 0x15942b884050989 0x24741d3884f0b7a 0x436273854905d6 0x2a3c4b080cf174d)) (q (w 0x15c41a08365098e 0x152c2de85c30b06 0xea0b2c4e7074e 0x4445ad8493024a) (w 0x160c360412586e2 0x5941cf82cb021a 0x2d445468175171a 0xc345cd83110612))) (q (q (w 0x58c08082f5002a 0xdc41bc811116b6 0x6c211416d801a 0x131c4ad813d076e) (w 0x109c360816f0ae2 0x5941cf816d1086 0xc345cd8b8d02ea 0x2a340888b5b05ea)) (q (w 0x2d44086812506f2 0x40400a83110612 0x341b881630596 0x6144e484188037) (w 0x19a433285f90caa 0xeb401d810188fe 0x16042268b5b16e2 0x3400d8a0915de)))) (q (q (q (w 0xde454680850222 0x4361bb828106e2 0x4963548a1d0b39 0x25e45a8854913a9) (w 0x2ddc20a8b6f084e 0x61409e84c907e2 0xea409285f10d72 0x21400689e70202)) (q (w 0x160c5ad8b8d0076 0x2bbc2c0844d0af6 0x444006801b1412 0xa041b88379151a) (w 0x2dba086c10d06ee 0x170c42e81658a92 0x2d4435883410c6e 0xbd418885a112c2))) (q (q (w 0x8240ff803682db 0x227a01bc971039a 0x644436867b00f6 0x109c42b88f709ae) (w 0x2a3417981ed006e 0x2e341bb82811736 0x3a40868b550076 0x58c514857b09da)) (q (w 0x6c5048b5b06f2 0xdc4088836b001a 0x2e6c2c189e702da 0x15ec01d83770502) (w 0x6c5048b5b002a 0xdc4088836b001a 0x64443680a8806f 0x2a6140885711ee))))) (q (q (q (q (w 0x2a40b6c10d16a9 0xde454682f303da 0x6c2bd84ed02c6 0xdc41b58b9b001a) (w 0x5b2054c377006e 0xbd456a819110ae 0x58c1bc8a8d0152 0x3400d857b09da)) (q (w 0xdc1b8836b1736 0x732054c3770502 0x1dc17a82f309ea 0x61c2d083a707f6) (w 0x17e435488850992 0x25543348661027a 0x4345aa803b0902 0x2d6c1bc8a8d0152))) (q (q (w 0x13b42c18a2902c6 0x2bbc2c0844d0af6 0xdc4006801b1412 0x61a054c0370222) (w 0x4f42fc896912fa 0x2e7424089550cd2 0x2bbc5ad8b8d0076 0xf94103410d8212)) (q (w 0x17e40928b130792 0x2e7424086690cc2 0x4345aa8b8d0076 0x4360848aef16b6) (w 0x2bbc5c6803b0b35 0x2a40868427024b 0x541bc8a8d006e 0x28240b1811116b6)))) (q (q (q (w 0x15ec276858306e2 0x3400d8581089a 0x541b58174802b 0x561b88379151a) (w 0x2c4400dc53103b1 0xde17a82fd1736 0x15341d388cb10f1 0x224c515840b09b6)) (q (w 0x342c4899d02c6 0x4360b1800c8153 0x2e6c088c36f1519 0x6440d9819f02db) (w 0x1b040e7ca990383 0x2e020f5c40b1126 0x2e6c46a81b1018e 0x8060c78aaf06de))) (q (q (w 0x256c354844d1615 0x64417a88570b42 0x2a340ba819f0726 0x73c2a682590402) (w 0x7ac2c1858f0b76 0xfac52d80170936 0x102c26d83a707ce 0x2e345b0818f001a)) (q (w 0x31a0e7c89316b6 0xd845c080c7863a 0x63c0ba819b1622 0x11344ad41eb971a) (w 0x2e040d286ad10ae 0x63c5888361018e 0x31e1d383eb07ce 0xdec54c809f0501)))))) (q (q (q (q (q (w 0x1ac431b838304da 0xbf40d985a10322 0x7ac54680c71736 0xfa452d80170936) (w 0x341d383e707d6 0x24544498b8d16c2 0x16f42c185c30682 0x1145888326813f)) (q (w 0x12040748133026a 0xdc2d086a90cc2 0x2e04530815701ce 0xde5ad8b610d5a) (w 0x5d40f580451621 0x126c0c78037151a 0x2d843568b81171a 0x55c00d403796b6))) (q (q (w 0x2a345888361063a 0x6440d9819f1736 0x11343568b81006e 0x229c26480170972) (w 0xe7c2028851098a 0x170c2de8583013e 0x63c00681cf122a 0x4345ad8b8d16c2)) (q (w 0x1c2200dc0150152 0x44201bc6ff0b6e 0x27e0d58b9b032e 0x31e147831d0725) (w 0x1b6c306812902f9 0x31c5a8828904b2 0xd842e185c10b1e 0x24c27a4111801a)))) (q (q (q (w 0x1941d383fd03b2 0xb02035c1e300d6 0xa14149808d010e 0x11403580b5015a) (w 0x2cc422a836316a2 0x2a340a58a61098e 0x28640c7811102ea 0x70404f8037001a)) (q (w 0x6c40cd816c808b 0x6c5c680451702 0x170c06684c88037 0x2d2a043c35702a6) (w 0x6c043837506d2 0x27e0df80c68037 0x92063c8c11781 0x6642f041118882))) (q (q (w 0x4d60ce85e48253 0x262075c4e301d5 0x68c03a4099800a 0x5b613b851080eb) (w 0x2720bac1a10d6d 0x129c15a407f80fe 0x1fe0d4807e813b 0x67603d827308cd)) (q (w 0x69624883c70595 0x5c07484591412 0x54006898d0306 0x30441d841a98036) (w 0xb9c27981f90a2a 0x197c301844f018a 0xe743a3860b0d1a 0x133c2318a850c7e))))) (q (q (q (q (w 0x220d9c3d309a6 0xe9a0e0c31d062e 0x2ec19041cf8772 0x47c17182bb08de) (w 0x1284078830111f2 0x1aa433486270bda 0x24442d041eb8cc2 0x39c09b84930403)) (q (w 0x1c52103c105000e 0x5ec09c882b00d6 0x81c0a581b514c2 0x78c0ef8105000e) (w 0x2544c383fc840f 0x6d4530818d0272 0x20e410383670296 0x9b411383890c62))) (q (q (w 0x2d6c082800506fe 0x10bc26b420783be 0xec5aa81910413 0x220404a808d171a) (w 0x52c0da8635031a 0xdfc1a08367070a 0x1aa107c1df020a 0x5ec0c687150142)) (q (w 0x77c0a581b514c2 0x2d54440820880d7 0xe458080950c6a 0x12e402983e30322) (w 0x2d6c0828b8d130e 0x88c1bd828103be 0x12e2029c4930a62 0x6c099805307ce)))) (q (q (q (w 0x434082801516c2 0x18c441c820080a7 0x6441bd82811602 0x39c02981b70076) (w 0x6c103820f00d6 0xbf40868105000e 0x14e00a8b6116b6 0x2204038893b02c9)) (q (w 0x2c0409b8635130e 0x2e3401d819101ce 0x1c00281b7036a 0x1ae12e8b5b020a) (w 0x4c40738403155d 0x1ae082800700d6 0x20e424988550b41 0xe140738631026e))) (q (q (w 0x1c61a0836504ae 0x124c14d8ac50b41 0x2560988137036e 0x25407381b5155d) (w 0x94c1c486311072 0xdec140806b04da 0x14c1938b5100e2 0x1c1bf847d0036)) (q (w 0x2d6c17e810d020a 0x14e00a837516c2 0x27445c6893b16dd 0x18c441c85a10b06) (w 0x2e92035c6351102 0x79c1d3806b1602 0xf4020819116a2 0x43400d80530086)))))))) (q (q (q (q (q (q (q (w 0xec00a8b6105fa 0x14e23e837516b6 0xb6c5b88a3d16a9 0x102c5c68ba50eaa) (w 0xe9c4e88b6f122a 0x545b082fd0036 0x1ae006858f03d2 0xb3c16a81890261)) (q (w 0x342c785c10992 0x142a6868f07fa 0x10c1cf81e5020a 0xec029806b122a) (w 0xdd423e8b5b021a 0x2d542138bd080a7 0x18d4440801d09ae 0x1ae003800510ba))) (q (q (w 0x16244d084b7132d 0x2a45e88b5480e3 0x1c002801b05b6 0x1c45b7837b0502) (w 0x16242be88b10596 0x2aea038c00d115e 0x124c18d8a4f1456 0x16241658b8d00e2)) (q (w 0xdd400680531162 0x1704167829c80a7 0x268457389971196 0xbec24e806b16de) (w 0x2f542c48b611702 0xb2c1bd828106fe 0x16242be8b8d001a 0x14c00d800d1162)))) (q (q (q (w 0xda035c01506ea 0x17b426380750296 0x1aac358844d0c6e 0xbec07889350d5a) (w 0xe1419582e280e3 0x19a40f586370c4e 0x160c2be844d0902 0x2d6c54f8b8d00e2)) (q (w 0x2e0407882fb00d6 0x6c006856b00a6 0x541ba8b6108fa 0x75c3ca863e80a7) (w 0xae4200846b07ae 0x168c0e282130656 0xb8c2698b250b42 0x189c33886a905ca))) (q (q (w 0x49424086690cc2 0x1ae124849b08fa 0x1cec038c9ef0b9d 0x1c433740758e72) (w 0x1c603a85b70e9e 0x63203ac2711749 0x5440da8a6100be 0xd0c1a3873b006e)) (q (w 0x200c2db879c80bf 0xe140358388812b 0xbf424086690c6e 0x16dc3ca406b8936) (w 0x263a054c7c90143 0x135c1e8840108d6 0x220423f85a109a6 0x18c431a86611072))))) (q (q (q (q (w 0x1c2082c49b0c5e 0xe141c4824900ea 0x254006856b020a 0x1240e940718152) (w 0x2dc432285070baa 0xea41e8850d0802 0x134c26b81ed09e6 0x2204170847f0b46)) (q (w 0xaec31086611072 0x18bc31886350b0a 0x75402f838512c2 0x3dc07f8b8100e2) (w 0x117c03580e901e2 0x2a404a800d089a 0x1cea024c49b05fa 0x52c0aa8037068a))) (q (q (w 0x160c4b080c7098e 0x3424d80490afa 0x2d6c17e80530036 0x12600a837516c2) (w 0x2e3202fc9b90901 0x2bb2024c3750092 0x26c4334863711de 0x284417a8b8d1702)) (q (w 0xe7c28f88b71566 0x117c0e9815714be 0x22bc2be82cb089a 0x14c02488b10b12) (w 0x545b0801b001a 0x28ac54b404986ea 0x22c42c48b570596 0x247a029c893001a)))) (q (q (q (w 0xb8c33583d50176 0x189c3308121023e 0x118c35886a90bda 0x210c35585a10802) (w 0x2d6c2be83010b06 0x25400d800d0ad6 0x545b080f10152 0x2d42038c44d093a)) (q (w 0x2e6a03ac31d062e 0x1261ba804906de 0x3fe1b681950501 0x15f42c6800d0b02) (w 0x19845118a69089a 0x135c33d86710bf2 0x109c0298b5b0936 0x124546801b001a))) (q (q (w 0x4165c6801516c2 0x7ac19986271345 0x1c4534895f0cd2 0x2d8400d800d0ad6) (w 0x16640248a8d002a 0xea40588a7a80e3 0x120c03b854904b2 0x170c2fc86611446)) (q (w 0x210c2d086b10d52 0x2e0403a85c10b06 0x3f400d849b00e2 0x545b08049151a) (w 0xe2c17a8105171a 0x14c5ad4075871e 0x3fc511407580ea 0x113453486690bf2)))))) (q (q (q (q (q (w 0x340b1857d0af6 0x2a340298b5b0936 0x6c00a8b610092 0x266c0ec40b1971a) (w 0x4c207fc45f0ae2 0xfdc06783a7008e 0x131c2628a8f0192 0x29a444c8b70808f)) (q (w 0x25c4023844d01fe 0x15945b78c1116aa 0x2c441b085bb071a 0xdb41408583001a) (w 0x11e54680fd0936 0x2dbc03d884b1275 0x27c14880c98322 0xa2414580c881ff))) (q (q (w 0x11c1c980ff16a2 0xdb4140800d0b1e 0x11e54680fd0936 0x2e04038c30100e1) (w 0x2d6c24d80b1008e 0x22bc0b1807500a6 0x345b08b8d020a 0xda4024801b002a)) (q (w 0x1d624d86aa808f 0x168410e86bd0365 0x135c26682790cba 0x1674534848309a6) (w 0x20e42ec86630ce2 0xdc50985f30be2 0x15ac0df81bb0322 0x3f40548095001a)))) (q (q (q (w 0x1c45b040b18936 0x14c5ad849b002a 0x172413c407186d2 0x134c26b8079099a) (w 0x1ce42fc86711446 0x50409f86690cc2 0x3f44aa84810286 0x15f42c180b080f3)) (q (w 0x64401b8079089a 0x1c45c081bf0376 0x11c00d800d0936 0x2a404a801516c2) (w 0x14c5ad8049151a 0x11e1b48b8d06d2 0x2e32029c4a10299 0x3f400d844d00d6))) (q (q (w 0x545b08049151a 0xea035c0471736 0xae446f407188fa 0x30c025801f038a) (w 0x29a424182490426 0x263451182e505c6 0x17e431386610712 0x168435886a90c6e)) (q (w 0x15f42c1807112c2 0x6c00682fd00d6 0x11c5cd80a9012a 0x2d840248a8d01fa) (w 0x745aa406b802a 0x3045c68b6f110a 0x2b3c17a8b8115ce 0x19c42e08341070a))))) (q (q (q (q (w 0x4f433486610c6e 0x162407e89550902 0x95c5a84079801a 0x251c2e0899d059e) (w 0x113403c8493115a 0x1624457857d0596 0x2e6c0358b5b1162 0x540068b61151a)) (q (w 0x1ae02380490036 0x1e61aa83511575 0x16244a380b18b82 0x306035800d1162) (w 0x2c1c36c82930891 0xe9c36083730502 0xd0416584551022 0x22143f040c380f2))) (q (q (w 0x12142ab813d0822 0x17c433088cd131a 0xe1c43a862f0c66 0x9d438640c981fa) (w 0x30c4e888230192 0x1e4407e844d0a86 0x15ec2e085bd0682 0x1efc035801b001a)) (q (w 0x3040248731008e 0x105a061c0150926 0x215c41186d90112 0x226408842711ee) (w 0x13d401680911765 0xfdc1d386f50086 0x2ec43258089130a 0x204423e808701ce)))) (q (q (q (w 0x115422f80fd103e 0x30c1b982810b1e 0x543c880470f7e 0x124c06080490e62) (w 0x39a064c00d00d6 0x4dc09c833f02d2 0xc9c478823306aa 0xa44488149157a)) (q (w 0x2140f682030e66 0x20642858a39000a 0x21430b83a9075a 0x3f43df8811089a) (w 0x1f82014c2810f22 0x15c41b980290192 0x117c22a80c30b1e 0x3424980c10e62))) (q (q (w 0x11c024801b002a 0xee4325402980d6 0x132421183a707f6 0x2c4c3f08089110a) (w 0x288c03b870d1022 0x2554334813d0bf2 0x3f4534845f08aa 0x1cc43c887bf103e)) (q (w 0x12400d8015001a 0xa4226806b008e 0x162429080b08053 0x326576800c8187) (w 0x1e4111832315f9 0x11c40618ab30192 0xa445880c10596 0xa6035847d001a))))))) (q (q (q (q (q (q (w 0x256c0e6802f10a5 0xf8c1cf80c715c2 0x342c082cb0a12 0x2044017c3e307da) (w 0x12e4006858d10e6 0x21cc2be858d00d6 0x306006802908fa 0x27da061c0410461)) (q (w 0x1ac07fc4c7145e 0x20442be858d074e 0x416006802910e6 0x4141cf802912b5) (w 0xe7c4ad4125881e 0x208c0b686d8826f 0x22457b8ae30ffe 0xdcc4fb82810a86))) (q (q (w 0x31c570813d03a6 0x207c00d8015098e 0x160416583b710e6 0x41409287e1001a) (w 0x11c3df806b0182 0x1cc400a879101fa 0x21cc2be858d0092 0xe9a014c00d0052)) (q (w 0x15f4276858d01fe 0x1c5a044c00d00d6 0xae407540c1920e 0x167c2d0838507b6) (w 0x9bc13a88390c5e 0x29bc2f985f1038a 0x21458988911186 0x4dc04440eb81fa)))) (q (q (q (w 0x3f45f94089881e 0xe04045870c81ff 0x139416184968117 0x230c07583850492) (w 0x22440f781c5010a 0x3f458985f10c5e 0x198c534849b0f62 0x185c11f85f3072a)) (q (w 0xe9c0428b1307fe 0x11341b988af0502 0x11c00d80fd08aa 0x34044802900d6) (w 0x41623e88a481d7 0x166408289b908fd 0x210c31b8902824b 0x4de00e842d0cf6))) (q (q (w 0x10142de875914a1 0x61409e84c9080e 0xa0404288a502de 0xea41d6878906e6) (w 0x1e1c3bd83a7024a 0x11f400d801501d6 0xa42cc806b008e 0x340448455089a)) (q (w 0x1b0446389e881d7 0x28e4031857100f2 0x1054002823d084e 0x4f426483f107fa) (w 0xdcc1408085030a 0xe7c207801b002a 0xea41d68789001a 0x5bc4dc86b908fe))))) (q (q (q (q (w 0xa4035801b02e6 0x1dec0758089089a 0x544528047002a 0x18e014859908fa) (w 0x185c03cc0850e19 0x1134035801b024b 0x20ca0a0c0630112 0x166423e89bd0a06)) (q (w 0x5261d4850d0936 0x1ac4051c5f90145 0x15c40a081490b3e 0x6c00686c10b06) (w 0xe7c044802900d6 0x50603180fd01d6 0x224458d81fd0501 0x14242b881ed0b82))) (q (q (w 0xeb43fb851b0a06 0x50409280fd0752 0x224226806b0036 0x126c03180eb001a) (w 0x28c33440eb8052 0x3f407580a394d2 0x1134035801b00c6 0x4dc39140638112)) (q (w 0x2c2075c71b0e5a 0x140c092c2930ae2 0x151c1d3851b0892 0x170209bca990eb2) (w 0x135c2c1867b1356 0x4dc35f842f1086 0xea42ca80eb0e46 0x103c0b9866108fe)))) (q (q (q (w 0x1c6c3938455089a 0x12400d80631572 0x224014806b008e 0xbf40824063801a) (w 0x3d455540eb8b32 0x2fe4123841501f6 0x18dc2fc808b0d72 0x10bc422867b0ce2)) (q (w 0x2c8c075878300fa 0x1e1439a877d0b32 0x4944c9407d85fa 0x22e4fd84b91196) (w 0x163c42782930011 0x2f244e8876d0e6e 0xea40458af7074e 0xdcc14080850202))) (q (q (w 0x117c226840f08fa 0x22e22a87871532 0x1e241d680790201 0x2cea03cc44d0116) (w 0xdcc140808504ea 0x1e43c6842d003a 0x3043c5807d0f06 0x3400d806b0092)) (q (w 0xbf404480470b32 0x229400a802900c6 0x18c2cc847d05fa 0x28a03cc0150052) (w 0x1dec07e87b10936 0x113403180c100f2 0x12400d80150112 0x18e014806b008e)))))) (q (q (q (q (q (w 0x16842ce82ff0365 0x17c441c85d90ce2 0x26344bb80130be6 0x160c380813d0c46) (w 0x15f454d84c7018e 0x1eac00d856b089a 0x543bd80fd0f66 0x1ac57080290936)) (q (w 0x250203cc00d008e 0x1eec311891b110a 0x288c5c783fb00ee 0x4f42fc86710992) (w 0x29a44aa86690cc2 0x6c0068ae100f2 0x1dec07e87b500d6 0x1b2403187ad002a))) (q (q (w 0xa402387b10936 0x11c03c87b080fb 0x1dc27a862280f3 0x250451183fb0886) (w 0x4f42fc88850992 0x6c53489550cd2 0x543bd80fd0f6a 0x1eb40358ae100fa)) (q (w 0x1e4006804700c6 0x1e6014804714f2 0x215c36884170e19 0x6c511807709ea) (w 0x229407e849b00d6 0x11f40148599002a 0xd0406685c280fb 0x1f42f8862f070a)))) (q (q (q (w 0x250422a83fb0e7e 0x6c44284c70992 0x22a40358ae100f2 0x5424d8047001a) (w 0xec203ec0290b32 0x314242408989e6 0x186423482a10112 0x175c2e7863d0d4a)) (q (w 0xae41a4821303ae 0x198c31783850712 0x17cc2f880131072 0x25cc5f0873f0e0a) (w 0x4f40ae8153131a 0x229445480fd00fa 0x15ac00a87f30e92 0xca4023847d0036))) (q (q (w 0x126c03c80630b32 0x1ac5708029093e 0x126c3fa87d3001a 0x285203ec0630052) (w 0x2582044c05f02de 0x12c2c1861d0572 0x288c4d1801f0afa 0x5bc3108483089a)) (q (w 0x5d40b989b900be 0xca400d800d0ad6 0x7e07e802900d6 0x1dfc3e08b430fa6) (w 0x18c0148599002a 0x285a045c07d00f2 0xd1c21a8a850c6e 0x258442180750d62))))) (q (q (q (q (w 0x2b8c39b40758b42 0x109c21c89710d8a 0x1ac41a4869a8147 0x191415f827f0bae) (w 0x135c20084cd086a 0x27cc42340c5804e 0x143c06286731072 0x342b582cb0f12)) (q (w 0x2bfc18283030036 0x1df42cc806b010e 0x543c687850e6a 0x253a062c02905fa) (w 0x19ec10a80770136 0x58c140884504ea 0x1e3406283730146 0x22c570807d0036))) (q (q (w 0x1df4449800d00d6 0x1e417e87850e6a 0x672051c0150052 0x175c55f82810692) (w 0x246c5428b23012e 0x31600983cf011e 0x3362de840b1309 0x6c3c680a300e9)) (q (w 0x1e1439a877d00fa 0x3342c180870dfa 0x221409e81750e6e 0x2b845e4802900f2) (w 0xfdc00a800d00d6 0x5d439b8ae50116 0xfdc5e48885027a 0x1e40868029002a)))) (q (q (q (w 0x34035808b15c2 0xc1406240cd9126 0x1be40ce816f057a 0x19ec0138a85157e) (w 0x25c1408273042a 0x23c48d86c500ee 0x23dc4b887370026 0x1df41e788930b32)) (q (w 0x1d2062c7850e6a 0x1e3405186c10b06 0x1cd43c286fd018a 0xa400d80150efa) (w 0x34570807d00f2 0x3341d3806b010e 0x1d60458893021a 0xbf402f8399003d))) (q (q (w 0xa400d807501fa 0x22200fc07d00f2 0xa400d80fd05fa 0x7c3c1807d00f2) (w 0x222c432401f802a 0xaec279838500bf 0x2fc2c38023068e 0x180c32e86a3089a)) (q (w 0x1d1c31f84d10afa 0x100423583d70b06 0x9c26b85a30b42 0x15ac334867b0d62) (w 0x1c5c031801b001a 0x304392871d0e36 0x540248047003e 0x10ea03ac0290936))))))))) (q (q (q (q (q (q (q (q (w 0x9fc2eb865b10be 0x13342008a850c02 0x1afc3b6872c80f3 0xf3c21b8435074e) (w 0x1c9c01384d700f2 0x126c392871d0e22 0x1384432407984da 0x120401180f709e6)) (q (w 0x193409d844d07a6 0x86c2c185d70afa 0x198441c85a30b42 0xd1c03c86710ce6) (w 0x4340358329001a 0x18c39287110e2e 0xe2412486270936 0x1c6c03a8637070a))) (q (q (w 0x11c014801f0182 0x1c8c00d80150092 0x12400f80870dee 0x11642be401f80d6) (w 0xa62d080238b06 0x5400f80170d52 0xb2c5044047801a 0xb8412f81f909de)) (q (w 0x15ac2fd85d10c0e 0x3400a801f002e 0x163c01885c28093 0x116406c857d04d6) (w 0x12410882710502 0x3a407980f900ee 0x17c43108183030a 0xd1c1a4826d008e)))) (q (q (q (w 0x6c1c283890682 0x3400a801f002e 0x18c441c80288063 0x5400f80170062) (w 0x56c0e94029801a 0xc60d4879f02ba 0x2c9435885f91412 0x7c00b80290f3a)) (q (w 0x2582014c00d002a 0x5c00d83450046 0x8e0068015003e 0x56c023c3c703a5) (w 0x3a43cf849102ba 0x168435885f90306 0x28242be82cb0b06 0x8c014877908b2))) (q (q (w 0x5400f80170036 0x33c0e94029801a 0x295c26384c507f2 0x2824550848d0596) (w 0x5c457845308b2 0x1260068015003e 0x74a014c0290926 0x28240ae815b0352)) (q (w 0x189439c879f0bba 0x1cd43a788650b6e 0x5c01481c9038a 0xa60068015003e) (w 0x2f245e6863903a5 0x282402482cb095a 0x1a5c17e8b6108b2 0x5400f8017115e))))) (q (q (q (q (w 0x18e1bf8599001a 0x12440ae83c70c59 0x12b2035c4590f3e 0x193c36e86bf0eda) (w 0x181c0fc811f04e6 0x17442fd80010176 0xdfc17282e30426 0x9b431385ed0926)) (q (w 0x1aa000c7250e22 0x4074879f02b6 0x13bc2b583750e2e 0x12440aa80468003) (w 0x11e22c8b830f3e 0x84c08f80bb0ba1 0x41c17282e31702 0x2a3439c804701d2))) (q (q (w 0xe240008b61012a 0xd2431b85ed0c4e 0x16844b086b1068e 0xb2c24985830046) (w 0x116450480490afa 0x5c457801b0ad6 0xa40068015003e 0x55c263400180c6)) (q (w 0x8e089810f03a6 0x116450482cb008e 0x3400a801f002e 0x286406381d28053) (w 0x2d8454680370352 0x7c00b8a0908b2 0x1bf2035c00d002a 0x1ac04386f70062)))) (q (q (q (w 0x160c2d086b10bf2 0x2824024857d0926 0x5400f801708b2 0x40148063001a) (w 0xbc60385c28003 0x124457845310a2 0x5400f801708b2 0x11642188029801a)) (q (w 0x3400a801f002e 0x2d5400e8b6e805f 0x20ac1fb838d0ace 0x28bc5c684c50b86) (w 0x16745c0850d095a 0x17c441c867111f2 0x2a340ca81850be6 0xa04249845906de))) (q (q (w 0x2d845cd800d06da 0x1242be8583005e 0x6c00084591412 0x7c00b88af08a6) (w 0x2d6a000c00d002a 0x5c22c88730052 0x10c40068015003e 0x5c22c887316b6)) (q (w 0x40068015003e 0x6e46385088003 0x271400040298a3a 0x5400f801708b2) (w 0xd6c3614001801a 0xbe16584ba802b 0x1a4a018cb950f35 0x95c34940498592)))))) (q (q (q (q (q (w 0x18e4588aed133a 0x1de2035c0c10e61 0xbf4411407584fa 0x112a03cc78d0f76) (w 0x159c2a38a9907c2 0x95c4ce407d8ac6 0x40c5d1408795da 0x159411585608113)) (q (w 0x28e0e188e28117 0x2ee39680850fb9 0x5ca05fc3ad08fd 0x30643282fd0c42) (w 0x1f72062c37910c5 0x3f439440cd9692 0x69c36840d98f12 0x3ae59e87050f62))) (q (q (w 0x22f2079c42d0f49 0x6dc09940f78336 0x845aa40f9807a 0x11428685210aa6) (w 0x2e342058ab316de 0x12d4508832310f6 0x124c4ce8543096e 0xb2434989471462)) (q (w 0x162444980870002 0x14840174021801a 0x1a4c4a38a311566 0x224c04380010592) (w 0x86010800d0b12 0xc4c2cb8a1906cd 0xb243498021063e 0x3457680870002)))) (q (q (q (w 0x29fc06c40219126 0x1654240847f14d2 0x2a84577402f88fe 0x1562022c4930936) (w 0x3662878add0ca2 0x207a026c62b0099 0x4063dc878b11fa 0x41609c82d10265)) (q (w 0x2087c589128d 0x43c5b54125853e 0x4ee13a8556826f 0x50612980ad0535) (w 0x135442284991509 0x3415280008293 0x58e1b88190829b 0x43c56b82cf16d5))) (q (q (w 0x82a0b2caed115a 0x9a422c892b13da 0x146c4658509118e 0x24c456883a70776) (w 0x68c38241699156 0x5be1ec846c82db 0x5ce081810b0c45 0x820bac9d11405)) (q (w 0x11644e7418986e2 0x5960438164832b 0x1220d1c4710265 0x126c23f40499126) (w 0x261c23c81ce834f 0x88443f8a210072 0x2cc0a0829903c6 0xdac048803d0212))))) (q (q (q (q (w 0xdac1bc83cc8283 0x6ce01688e88353 0x218442b855d13e1 0x18ec01e80910786) (w 0x28ec0c7836b06f2 0xdac06241b58212 0x6fe1848b32818b 0x2b442b80e3014d)) (q (w 0x29e2d2806904a2 0xe407183b90971 0x240ff887f1442 0x2d2c31d81bf014e) (w 0x24401e81b506f2 0x6241b5818f018a 0x1e5410a40c58212 0x98c19781c70f3a))) (q (q (w 0x17e40c285df0962 0x124c54684d30cf6 0xcd4196819c81c7 0x8e42a041b5888e) (w 0x168407a84f10606 0x11ac240847f0b3a 0x135c21984d108c6 0x19a433d86910d62)) (q (w 0x1ce43d087a3042a 0x6d43ce87a90f2a 0xf3c577849302c6 0x38c54683770502) (w 0xa6c2b08543171a 0xa0403b809107e2 0xddc27a826d130a 0x12e4521823107ce)))) (q (q (q (w 0x4c1b88ba113f6 0x844062818906d6 0xaca071c31103fe 0x235c1798371032a) (w 0x11e4073816101c6 0x7fc188887f0272 0xde4084800703c2 0x6d622c800c82c7)) (q (w 0xa6a0dfc1091266 0xa6a0e1c091012e 0xfbc42b855f040a 0xee40c4836b0a5e) (w 0x2d6c01d87588393 0x2417a88f704aa 0x42408281390392 0x2e841b88163018a))) (q (q (w 0xfdc1d38189037e 0xa5c12a85608393 0xdac047891b012e 0x25c0e18852812f) (w 0xee40e489fb1056 0x58c1b583f7074e 0x2b0a04bc189037e 0xf9c1dc841d0386)) (q (w 0x7260c4836b0972 0x70c05383770535 0x2f5c0048ae506d6 0x1c04b81c9020a) (w 0x25e0df81630212 0x29e12882550b8d 0x414099800908f6 0x41604b81630212))))))) (q (q (q (q (q (q (w 0x4c418480a70011 0x25c082847908ee 0x68a04bc1630212 0x6543b140a788ea) (w 0x131c09e8536820b 0x113456a8191088a 0x414577805301de 0x2a340cc8307001a)) (q (w 0x78c0f38b5080a7 0xa041bc82ef00a6 0x2e6c5ad8b8106ee 0x3400083710546) (w 0x2752029c18906d6 0x79c2a48a6b11ee 0x23dc04540ef801a 0x28a045c1e314d6))) (q (q (w 0xe9c08880e302c2 0x78c084800706d6 0x2a74149822b0082 0xde41158a430596) (w 0x151c08481e3020a 0x130c4bd40a38116 0xb2c071c941074e 0x26142b38b350a52)) (q (w 0x416045854703c6 0x28c082855b0461 0x3bc5a880410116 0xa8c15482ed05d2) (w 0x14e006800100a6 0xe42bb841b0989 0xfa429683c5132a 0x28e11781ff0312)))) (q (q (q (w 0x4e407381710b85 0x29ac1d383ed0b72 0x28c4c283f70a9a 0x78c02980070212) (w 0xaa45a8822d045e 0x28e00680010546 0x39e249875d153d 0x217431888390b46)) (q (w 0x28c5c083070332 0x2e6c2868379151a 0x2dbc0c48b5b06d6 0x3400082a900a6) (w 0xaa40c480e68147 0x1d52073c00d0002 0x2e0418380e70352 0x6245ad836b1736))) (q (q (w 0x3400082a916de 0xc4406140ef80a6 0x28c5218b7101de 0x2d440ff83770502) (w 0x3400082a30552 0xa6c0dc80968147 0x424091837702be 0xdac0e181ff03c6)) (q (w 0x8ac5218229044e 0x25c0778c02812f 0x8ac521837916e2 0xa8c0298b510146) (w 0x25e00680010552 0x168c0cc8b990d61 0x290c1bc850d151a 0x39c18380ef16e2))))) (q (q (q (q (w 0x2d6c1b58b9b1702 0xa040298b6f0312 0x3400082a906ee 0x26542b98a2a8147) (w 0x30e0068001012e 0x39e1dc804307dd 0x109c5c6803b147d 0x3be5b78b9b04ea)) (q (w 0x39c4c283f701c5 0xa041b5875d01de 0x77c29782cb06ee 0x2d6c0618b710a1e) (w 0x3140298b6f0312 0xaa404b81e70146 0x131a071c00d0002 0x6e40af8a2b09be))) (q (q (w 0xa9c0c88141036e 0x26141fb84ad171a 0x2dc428783770502 0x14c5b7818916b6) (w 0x25c0f380a3018a 0x38c24980010552 0x2e3204bc0c3001a 0x124c04b8427147e)) (q (w 0x2dc428780c501c6 0xa0413a80a30186 0x2e6c5ad8b6f06ee 0xdac00680010552) (w 0x28fa029c0530312 0x28ac1b3409784ea 0xaac00040a38b82 0x340298371169e)))) (q (q (q (w 0xa8c26f80a280a7 0x131426481510002 0xfec1b8802106d6 0x2172029c00d00a6) (w 0x56451b40c38256 0x11e3cf804702aa 0x296451980330ec5 0x8c023403394aa)) (q (w 0x3b4589402388b2 0xc1c2538962808f 0x126c24140c58362 0xc0417240e3875a) (w 0x120c46d84d681cf 0x17cc2f886630ce2 0x2d941ba8b8081df 0x282400641058dd6))) (q (q (w 0x1b941b48b808213 0x108c5334111820a 0x1604006412380ee 0x50622684d90257) (w 0x320acc8730019 0x1c000815f855a 0x414372400b8016 0x58e151800c820b)) (q (w 0x320b8c5790019 0x15cc00641898afa 0x68e2bb800c8333 0x320d4c5890019) (w 0x115400641bf8b1a 0x72622f800c8387 0x320e7c45d0019 0xaa400641d58aea)))))) (q (q (q (q (q (w 0x786155800c83b3 0x320f1c99d0019 0x29ac00641e993c2 0x7fe518800c83f3) (w 0x32100c7770019 0x286400642058afe 0x82651b800c840f 0x32105c2cd0019)) (q (w 0x2504006420f8b16 0x84e458800c8423 0x3210bcaa10019 0x2acc006421b946a) (w 0x8a634e800c843b 0x32115c79f0019 0x12ec006422d9002 0x8c65c1800c845f))) (q (q (w 0x32119c4530019 0x2f3c00640d781ae 0x8f6428800c846f 0x3211fca570019) (w 0x22dc006424189ee 0x91e43d800c8487 0x32027c04f0019 0x15ac0064249875e)) (q (w 0x21e043800c849b 0x3209bc1370019 0x28b40064015802a 0x18e031800c84a7) (w 0x32087c10f0019 0x5a40064045808a 0x22e045800c82d3 0x320b2c1650019)))) (q (q (q (w 0x8c0064255927e 0x360ca800c8047 0x6562ab85170aa9 0x1caa12bc42d0825) (w 0x1dea12cc709032e 0xe7c525425f86d2 0x97e0d0825e84c7 0x256a134c37516c1)) (q (w 0x9ae11e81b5080a 0x1e0c38b825f16c1 0x2a6456c425f84d2 0xaba056c0ab015a) (w 0x9a616485c1066e 0x2d6c5c6803b133d 0x281c28680eb047a 0x158c21388f71532))) (q (q (w 0x9442c189d911e6 0x2d641a78a2b06be 0x15240fc81e70b86 0x6ac3cd41e7810e) (w 0x420fcc7930dfe 0x2912008c73f033e 0x6c40b6425187c6 0x5b455a87b082db)) (q (w 0x254c0c34105820a 0x35e06b822a82db 0x92410d41b18412 0x2342104c1b10212) (w 0x131c09e895b14a6 0x8240da81a484ef 0x269c00e878c834b 0x234451782630efe))))) (q (q (q (q (w 0x25d421382cb04ee 0x60c2f887830ce2 0x3a408581130e2e 0x3410b8493034a) (w 0x131c09e820904be 0x95c3c141a5836a 0xf2c27e85610f1a 0xe9c51783f70efe)) (q (w 0xf8c24984771056 0x124412a81890752 0x69439b80cf01aa 0x8f426383f100c2) (w 0x8240da878704be 0x33e323862280c3 0x1f4a020c0410261 0xbf41c24131954a))) (q (q (w 0x5540ab873a8313 0x1cac5fd86d2834b 0x40ea86c08413 0x6cc33681c311ee) (w 0x34c08c802d006a 0x2e32016c89300a6 0x2104240403586d2 0x5de0dd81768233)) (q (w 0x1b8a008c0110c59 0xb20ddc7190336 0x23dc0d9402d836a 0xde401642579126) (w 0x416482ae84bf 0xb4069837504c7 0x224c1d3402d84be 0x97e44984ac81a7)))) (q (q (q (w 0x214a13bc8931099 0x224c00742799126 0x264498008801f 0x270a13ec8930955) (w 0x224c0ff427f9126 0xa2e449869283ff 0x25a2108c8930421 0x224c47b428d9126)) (q (w 0xa564498930851f 0x2c7a14bc8930a65 0x224c11f42999126 0xa6e4498a98847f) (w 0x215a14ec8930b25 0x224c04d42a19126 0x70644981c08137 0x4da151c8931231))) (q (q (w 0x224c03141379126 0x1f6449807c80c7 0x2b2019c8930065 0x3c407340ad9126) (w 0xa9645489a281cf 0x100408f816f0241 0x26940168b7c82df 0xaae1b480a08553)) (q (w 0x1c72156c3730151 0xace53982b186ea 0x7b428281a3098d 0x19642ef808504ca) (w 0xe5c1ca871d14e6 0x159c14d86ca84cb 0x26bc132826d04e6 0x1eac1ba833d066e)))))))) (q (q (q (w 0x5340f3828b0a3a 0xab414080a90002 0x6a132c2ab0f82 0x14744d7828f051a) (w 0x79c145833d066e 0x9940548001029a 0x69e0d387c284cb 0x9f63a5827d0551)) (q (w 0x1f22155c14f02f1 0x684158426584ca 0xe5c15942b18f8a 0x7cc27d86870cae) (w 0x1f1c1ca839b0eca 0xbf43d542b384ca 0x159c10e82910f9e 0x151c14780d30a52))) (q (w 0xacc3e0808b040a 0x79c170828b05ea 0x189c000814d053e 0x2840f984fb0d12) (w 0x1f2416582ad0eca 0xe6c1ca82650f8e 0x117 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178),(1,163425615864559321056148537350),(4,98967590600839),(5,1532051),(6,14429577351),(7,98967590600851),(8,5829828732011913723937),(10,1581237),(11,14362787926),(13,8892375605649107108009),(14,12987016787981637378080),(15,1458263),(16,2039994),(17,1040456322922234015),(18,72846340893923491622494343),(19,12987052816778924843040),(20,1085494517749563561),(22,14161666199),(23,846820507706706249576388157522),(24,864793393237540897),(25,69823804979453883109982376),(26,1581152),(27,12483526684),(29,117660227412057),(31,4219216619733198971018831429992583),(32,55616823422429918951276679),(34,837743755846754393),(35,86441110935733452277014553),(36,12013895848),(38,7626800098753644282063944331755574),(39,136905305317555),(41,1695927),(42,6936750478822166659216),(43,6494024117452704669832),(44,12987052816778589241376),(46,972895731307823254),(47,11843354666614263267366),(48,14429896758),(49,136904365736104),(53,9150449851754554531870),(54,62871706577759590912499848),(56,102262702284887),(57,10551785325185745502233),(58,9150449853955188408377),(60,9150666030035837517881),(62,8892375595203612434608),(63,53337301812014360908795231627752177681),(67,2039981),(68,64986551913254707258335368),(69,16173785143),(71,1085481323139833991),(74,1523813),(75,279805884528870633537433624608),(76,7674777888649368551563),(77,1040448076047851662),(78,164715609380834053906844411840907626881046),(79,869298093518168209),(80,12483125315),(81,1098983874678390940),(83,7859263322892843270280),(84,1523779),(86,35228436569034580907816840072040382600),(88,134155653832872),(92,708186330525489717430808944659),(93,8855364983772758269967),(94,1121528813870252205),(95,12618036865563303231567),(96,36573252963063721120546848),(97,279803768576604373966018437152),(98,36573585072016539659739153),(99,1720459),(100,2039996),(101,116560246309013),(102,8855473096552094556231),(103,58034195383254618657792033),(105,14228750536),(107,15168364691),(108,299615645461887276137289482254),(113,103367622153040725921095702),(114,954879131560116373),(115,11437526309087280939033),(117,105563586428961),(119,710640149700285549333606301718),(121,8855274878243026100282),(123,255044967790932804961032200217),(124,65287861012938631364616327),(127,103366957998188231465033759),(128,96723216019022085041291296),(130,105563586494497),(132,15168364722),(134,1745074),(135,16711876777),(136,10200817688),(139,65289927304997658451706002),(140,240186967199498103152007438358),(141,1020135437826175646525613670425),(142,1040445326866129038),(145,7674737334260475486223),(146,51),(148,2398324453952106733582),(149,15168323762),(152,963883580156223566),(154,2398328957002448101393),(155,136903694647468),(157,13577312604387119996975),(160,11946188883),(164,555399310875267255700511885950643375169565),(166,1532085),(172,16711827634),(175,102816350814342),(177,12282405043),(178,2040024),(180,8892371094353368219836),(182,26599578134303431016497166),(183,209530010150096005081521412084636491548285924710367238),(184,16376414418),(185,7932964726946336424000),(186,1099010814055235722),(187,7121150362266048299148),(196,11806461178467179749408),(200,12483428368),(201,86871888756769),(202,61146921975065661993044060364001869858),(204,16443531443),(206,19647258389713345988214801),(209,15235440819),(210,837756952268292154),(211,103371053328503228854747203),(212,2040053),(214,105563317993505),(215,8892168412026620747834),(216,124259243868342),(217,114363102060679),(218,1761491),(221,6862900447730471485473),(222,7121289975503831335057),(223,2007253),(224,869296444452053127),(225,1745107),(228,1728659),(229,194621209395299),(230,91819019944070),(231,14430134419),(232,98416089710726),(233,124804368777350),(234,16443400371),(235,14905419600110310195234),(236,12550856883),(237,95117554827398),(238,99515601338502),(240,12282388627),(241,2040044),(243,1974445),(244,15168364757),(245,849263441162063704976221536281),(250,2089335797133173826439968242941962),(251,10846928735012546469894),(252,864793393505976353),(253,11437274089914821189654),(254,1085494517078286505),(255,16711885015),(256,15168381141),(258,15168348347),(259,1286291),(260,86444025922149901821804566),(261,15168364725),(262,1035927981531660455),(263,136904365793461),(264,13691846810),(265,16711958706),(266,71946493676246668789299004826024402958),(267,14497276039),(268,239478555724302879372056982676053456799775627191435274),(269,16376414423),(270,16712007864),(271,968389930576674995),(276,136903292051637),(277,1761434),(278,74962256293712114732130454),(279,9187496479883236024472),(280,14429708427),(281,14430150834),(283,1745102),(284,2170465435547780508135207559380998),(285,12987052816778052313120),(286,1761482),(287,1040450275608527052),(288,127243907094936548807204902),(289,16712007896),(291,136905372631240),(292,16443203763),(293,500915584819723041118006952914951292125218),(294,115),(295,279794095989347741577211330592),(296,127008157278374),(297,1482909),(298,14497276054),(299,1085484072321605767),(300,711654510145839137),(303,119311441690777),(304,11142342363015744405542),(305,12483739794),(308,134152633868434),(309,14430118094),(315,9150666051479267770566),(316,977397681265098894),(318,1121528813870309583),(319,136905305456840),(320,1425454),(325,98968060395688),(326,1040448076048294042),(327,132505379938511),(330,14564335804),(331,9150670554528199868616),(332,1085466478256726161),(333,132505379938449),(334,112163609108627),(336,116562259992721),(337,136901278662824),(338,6288161053426657768778425201737759),(339,34155991763778151293124625),(340,127008090284239),(341,846764701413179539),(343,837769598330101906),(344,102808834023457),(351,7626485626920758319577906935300162),(356,1482931),(357,1884387),(364,963870386419859479),(389,2398324453952576544793),(391,102266997989522),(396,98967590600800),(433,815239504021635225),(462,14794739153262386675778),(486,105563720712225),(494,1121528813870096557),(506,279807093454649707523289243680),(536,14094409915),(542,136905372664015),(548,1085494517279621265),(596,23878683279857277890461727),(606,136354006220952),(607,819754099772031030),(613,124808127209626),(616,30226576963107594317611036),(634,936862535436583047),(636,36573843430029008950460454),(666,74962256293718157952106630),(679,34155069282443334821085215),(686,7564079388915934544008),(722,53199119357155448965939336),(723,9150620988537844391975),(726,12322785372643577421855),(738,16376103021),(741,1035945575932190859),(745,14942159955973048975366),(747,15089887040847405711394),(748,3449143),(750,3514655),(751,3547439),(753,36572404367797585294180384),(756,3449113),(757,3514649),(760,3383583),(764,3547423),(767,247606446115881701997610811420),(770,13892796555),(781,111611974221965),(782,282270278373146871828672757766),(783,10588822942266880737311),(784,3383607),(785,864771402066083904),(787,3547447),(790,711649014735487006),(795,3547457),(799,14942313105852063088706),(801,1080944184179867760),(802,15052993570294320398402),(810,3481935),(811,3514703),(816,3383639),(817,3449175),(819,3514711),(822,113813212414094),(827,1085462078800461854),(828,3579064710499651502097),(832,3383655),(833,3449191),(834,3481959),(843,1116998272919207993),(848,1801504180029521972),(851,34156139261156903793066016),(855,9150422813660022513722),(857,7747992842361058353166),(858,23879015370781403396653070),(860,3383631),(861,1581102),(864,16376529100),(890,136353804386393),(893,14094327955),(899,810742502202245148),(902,1531950),(906,111611974123661),(929,2398346975798534291481),(934,9150512907648506642489),(936,1445722007819452472),(943,75264635367604908268863694),(949,123615100291544634567647238),(950,132504909906065),(952,122105197422654854925770786),(953,846764701413171340),(972,1117010367815032890),(1003,8486430115490425069607),(1028,1080962878159519856),(1044,12322934001327489499206),(1046,7747988333813628657678),(1050,3088695),(1051,1292568830941724704),(1052,3449209),(1053,3894678253593903689401101198688392),(1055,3383599),(1058,12986944725439260139551),(1060,1292586425275514912),(1063,1450157),(1068,11806425149670160719904),(1069,11142297321521979711530),(1070,11806425149669892284448),(1073,105563720646689),(1074,11437526296992653131814),(1075,14508844018487257410519054),(1082,19647258394216945615552526),(1083,103914385440826),(1088,3514721),(1089,1121528813870317737),(1090,13893214362),(1092,1445722008624758840),(1095,1292563332980850710),(1098,2810143),(1101,2547999),(1104,2810191),(1106,1117010367546597430),(1108,1116998272918749241),(1114,34155733468823776722681870),(1119,289712427268365146958739079202),(1121,19647110820264355939139598),(1122,14508844000472858901004302),(1126,3481969),(1127,7637771781922016583734),(1128,1040445877024571527),(1136,13872496542762679066649),(1138,1116998267818156087),(1139,19647258394225192691040270),(1141,87421577379936),(1142,4464580488031405129753),(1148,13872496542762075086873),(1149,108202661326189092844003375),(1157,1445686270402904086),(1158,19647258430258388293386262),(1159,127008760782983),(1172,1040449725315760270),(1174,936862535503896711),(1177,968389382498336903),(1179,136905573728361),(1181,12987016787981636993041),(1182,1121528812326559913),(1188,118211594494102),(1190,6715263390866586460175),(1192,1261651),(1194,26599578134303431016529942),(1198,16926990841650492131688462),(1200,36574286084320138514333728),(1205,10551974491763392094230),(1206,1040449725517127830),(1207,62871780463815627778539664),(1209,26296202859679909463449626),(1210,29319698112917294823981078),(1211,26599578080272879938953242),(1215,55616491349509745386070151),(1217,118761685926023),(1222,10551929453568162258970),(1233,11437373169657520209951),(1236,279794095952431733781381193750),(1238,1044962122311327951),(1239,14295728282),(1240,12618009843415447429145),(1241,16711639221),(1244,12655011418502538395680),(1245,222109201236019),(1250,1720347),(1251,1654811),(1254,680011),(1255,118211594018951),(1257,972895731106177177),(1262,1085481872358776937),(1265,1044962120432017577),(1269,132507057668302),(1274,127008761258150),(1275,15839223963),(1279,968388282986668167),(1297,10551929453568162258958),(1298,113647623771502378138214455),(1299,1121528809910419486),(1310,1040445877024710791),(1312,113804889874447),(1315,13758980284),(1316,1040449725315375251),(1322,1040455773166624934),(1329,1035927976296177703),(1330,1040450824827379878),(1331,927828394320977935),(1332,12617969311018801094687),(1335,26296202859679909463449614),(1337,12322780866295170981919),(1338,837768498281513018),(1339,810742502202261534),(1342,8855364996965891448886),(1347,8486466127797655748697),(1350,12483543070),(1351,945858186933665938),(1357,14094393501),(1361,1117024664621293736),(1366,7600878300365559554063),(1368,119311374590104),(1373,124806650757288),(1375,123615100178952994481725446),(1381,100949106358957323512569887),(1382,11437373169657520111647),(1384,16174915772),(1386,2398328957001978265617),(1393,1040445877024596103),(1395,1121530463808970936),(1399,14362820694),(1400,136904835883177),(1402,122406174417886809864421391),(1403,72846304000435343800713398),(1404,14508844018487257410486286),(1407,9150404801458388541468),(1408,96718529974000387191210001),(1409,1085494517682217105),(1414,1121528812259319953),(1417,10551893420373096783894),(1420,132505111232685),(1427,11843201539279130247199),(1434,1085494517749383337),(1437,106691651544554202632413198),(1440,113643491624268673533354039),(1443,1121530463137374361),(1445,105563720744993),(1446,6862891410292029530143),(1448,102266662387880),(1450,13825949774),(1452,16174653597),(1453,16644522104),(1454,7600896314764337471503),(1456,12483739702),(1463,16107651184),(1464,15436562534),(1471,9150553451042148909206),(1472,12483493912),(1478,1523808),(1485,12886425664),(1486,1035928528602734689),(1490,1302574),(1494,16107626608),(1503,945854338441560198),(1505,65289853522512868277403784),(1513,614090803558058118686878875786),(1515,534854175943384603354314457224),(1516,118761685377159),(1518,105563720335393),(1520,16926990787607296603275286),(1522,1044962120432033961),(1523,8855473083357954695207),(1530,4665484102188652763256395961466894),(1531,34230825868731988208249214549339930655),(1532,10551893412126692392977),(1537,1499182),(1544,279803768576604364068803043350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f2c3d582b110b9 0x1f0411681a684cb 0xe641cb83951052 0x3a43e287cf0f96) (w 0x188435c866105c6 0x9920d3c29f0116 0x166417e81a70c5e 0x1f3a0d3c08b0f56)) (q (w 0x22c00081a7009e 0x15540d48936809f 0xb8429c87cf05ea 0x189c34a885b10ca) (w 0x13ec34486810bbe 0xe5402787c703e6 0x1f2c3d582750736 0x13e000829f0116))) (q (q (w 0x14842438be50439 0xcdc151813702b2 0x1f22045c35506a2 0x2a41b48765009e) (w 0x2027c0a906e6 0x13c3be80a103b2 0x20dc0c2404f8f92 0x2a622d84c68143)) (q (w 0x87209bc44513fd 0xb8a0d3c22f15e2 0x2efa0ecc5d9024a 0x8ac24880d5078e) (w 0x1cb206ac001036a 0x127426b422d86ea 0xb8c44d8182845f 0x56c0ae864284cb)))) (q (q (q (w 0xa4641a85a082b7 0x24e0db80930319 0x8e20dbc361013d 0x13c2e94239809e) (w 0xab602784d08547 0x18fa158c04f0739 0x13c32242b3809e 0xae6027876a856b)) (q (w 0x7d215dc04f057d 0x13c55f41f5809e 0xafe0278af4857b 0x1872001c04f0005) (w 0x13c10a42c1809e 0x276027809c842b 0x1fa10cc04f0431 0x13c0a4407f809e))) (q (q (w 0x13e027816e8293 0x134a0adc15b0455 0x17a4338811f02ce 0x1d0c03985f30be2) (w 0x1ce0d082fb01da 0xa0c142820b1011 0x2ec01f82cb0502 0x131436a882d0812)) (q (w 0xea41e3867904d6 0x97c49984910fba 0x1c2c03986f10216 0x684115813d02a6) (w 0x1fec1b487bb02fe 0x1e3410b8493001a 0x56c11681b506e2 0x1ce24e80f6807f))))) (q (q (q (q (w 0x1cac369819d0f71 0x14c0d885ca8177 0x3de165860502ba 0x64c04d81c3018d) (w 0x18140ab805b02a2 0x574546415b81ee 0x25da0abc60502ae 0x2d840108b5b00e2)) (q (w 0x24a400b815d027a 0x3dc21283a900a6 0x56c302805b07f6 0xf42ae405b82ae) (w 0x19844a8848080e3 0x68438c40f78c5e 0xd940be41578f26 0x10b4359415b80d2))) (q (q (w 0x126c424415d810a 0x5be1498b3482cf 0x2a320cecb4d0e31 0x66e1b7819b06d2) (w 0x442105c3690041 0x6dc01ac0350336 0x37c0ad800e8223 0x5f40968bd8801f)) (q (w 0x6c2096c06903b6 0x4440adc36b1576 0x63c1b08393062e 0x4b42d2419b806a) (w 0x5ea096c1db007a 0x66c034812d02a2 0x63c1b08393006a 0x1a406f82aa80d3)))) (q (q (q (w 0xda40c7803506c2 0x4b6085897e80d3 0x22604480a50ee5 0x2240ee806502f9) (w 0x56c18b80e1025a 0x4440c7803506d2 0x1961b080690512 0x1c1c53b81970631)) (q (w 0x2f5c5e1848c80d3 0x4bc14a806c8113 0x73c246806d84be 0x63c14483930206) (w 0x152c06940a5806a 0x15c05a825b07c2 0x12240ed812700ce 0x1b40da8983091a))) (q (q (w 0xda418780350466 0x2940c782890726 0xd4032809f00d2 0x9540818a8e80af) (w 0xd345464067836a 0x9643fc405780ae 0x2e340cb803680d3 0x541b4805700ca)) (q (w 0x3840f2805480af 0xd402b819306b2 0x1040044055831e 0x42004c10b0382) (w 0x460c98151029e 0x440bb87150991 0xd40c7835d0012 0x10602a80570326)))))) (q (q (q (q (q (w 0x10c015805d01a5 0x24037825f0266 0x5e40be80110216 0x64c01a818f0082) (w 0x2004c05500ae 0x37c1b58369055e 0x15c0c980550012 0x8aa004c36f006a)) (q (w 0x52c07540118316 0x44c008818d0012 0x213c055402b831e 0x224053816b015a) (w 0x244e980f90272 0xac01e818d000e 0x63c089801106f6 0x97c2ae823c800f))) (q (q (w 0x44015803d000e 0x52c0824007831e 0x240c7808d031a 0x1c0d680070226) (w 0x1c412f40078012 0x63c11e83cd10c6 0x3410b80070012 0x2e342db8156800f)) (q (w 0x55c3cd401197ba 0xd60aa80a88057 0x1060a580cf11d5 0x10202ac94901a5) (w 0x2401a822b0462 0x1e0048011000e 0x245a581530455 0x1e0038375000e)))) (q (q (q (w 0x1a4004c20704c5 0xd61b5836f06d2 0x1c241bc83750011 0xd43dc8bdd0356) (w 0x1061b7872a806b 0x6c202bc3690f45 0x176165836b06d2 0x98a032c10b1265)) (q (w 0x1741b580d50206 0xdac004405d86d2 0x1bec131406986d2 0x198c240844d0002) (w 0x1a4384896b0be6 0x1fac07e83690f46 0x1cac1b5878b00ba 0x59440f406986de))) (q (q (w 0x1fac03484930936 0x3a406a405d80ba 0x1b620082ac80d3 0x168c269846b07ae) (w 0x17c441c867111c2 0xc044ba81830be6 0x13a037c0ed094e 0xb9426b84d30032)) (q (w 0x17a42ec86710242 0x129c18085f30be2 0x26bc07281bc8033 0x641048361098e) (w 0x1d3c037813d028e 0xdb414080351006 0x3b4384820b103e 0x1bbc1b5878b0e56))))) (q (q (q (q (w 0x661b7805700ba 0x62020c0ed0081 0x1043c54019802a 0x10602e86ef06d6) (w 0xf7c20082b10d41 0x23e42d180dd01b6 0x47c09084d709a6 0x18842f588810d52)) (q (w 0x93414f82e30c4a 0x13e25383010002 0x82c40f80190082 0xdac3c5805d0dde) (w 0x50200cc803006a 0x7cc47d82e7053e 0x15e0ec86728083 0x86202ec4270235))) (q (q (w 0x1be2f585dd0c5e 0x99a038c2a30ee1 0x1b2044c1c7038a 0x2fe2036c3d108c6) (w 0x288a046c42f02ce 0x35457740a58c3e 0x2aea053c0e901fa 0x278a054cb5904a6)) (q (w 0x94c53a40ab8a3a 0x73452a40ad96b2 0x124c1548798816b 0x36e2a78c02819f) (w 0x2bbc053805700b1 0x37606d87fa80af 0x37e0c481d90c61 0x76419785f31319)))) (q (q (q (w 0x1e6a070c2fd01be 0x1592072c7a9004e 0x3ae0da89eb04d6 0x2a61be81fd0151) (w 0x5fc0b6844d151d 0x2a3c0ea80a281f3 0x5fc000816303c2 0x196421785ac820b)) (q (w 0x9b40d782150322 0x147405583a900fa 0x94c11b80ad010a 0x1ce43ce83770502) (w 0x2b6082879b0f2e 0x6d43598b5d1805 0x852082c79702fe 0xddc140808504ea))) (q (q (w 0x41457780590cf6 0x1e6c05687a5085a 0x2d6c3ce87390f2e 0x112411b80d2815b) (w 0xd1413680bb0eda 0xdc2db84a90286 0x2d540bf83770502 0x147403e80aa8177)) (q (w 0x94c2548b5104da 0x2b405d8b59046e 0x1f61bb828116aa 0x31c0e881d30211) (w 0x2eb2055c1b5040e 0xddc1408b550a9e 0x2e3203ec07d015a 0x1f603e80ad8342))))))) (q (q (q (q (q (q (w 0x2ee06a80d104c5 0x4f410840d18002 0xa1c4c684490eda 0x2340ec86c70be6) (w 0x1d40688aef01fa 0x1f45ad87970ef2 0x2ac1e380a881a3 0x50c13240a98362)) (q (w 0x35401b829f01d2 0xbf40bf80a90002 0x3f407040a980c2 0x4165778b6101c3) (w 0x1f45ad80d10152 0x3461158aee8153 0x1f40bf80a906f9 0x2ac03340a9971a))) (q (q (w 0x19e24980450d5e 0x35433980e903b1 0x1d43bc8067003a 0x1d43d2842d00ae) (w 0x2d6c0bf87970ef2 0x37a00ec0a900fa 0xa7c0748265065e 0x18417e800101aa)) (q (w 0x2d6c00e8057820a 0x5fc0088b8d00fa 0x7141308752803b 0x1f6029801c80cf) (w 0xedc220827915ed 0xd044428211135e 0x29bc06f813d00ee 0x2ec57780fd12e6)))) (q (q (q (w 0x1de403a8001053e 0x15c00e807d16b6 0x2bda02bc07d16b6 0x6ca054c3b70882) (w 0x29244ba81d3084e 0x3a41548493027a 0x6d44b681058456 0x2d82088c05b0362)) (q (w 0x1aa45a0411380fa 0xe2402c86210aa2 0xa7c31886731346 0x3843d2800103b2) (w 0x2bbc08980fd05fa 0x2d6c03e801d0222 0x5fc0088b8d00ae 0xa3c03b88d08023))) (q (q (w 0x7240e1816d0c46 0x2e6a00ec05b089a 0x4545ce40118022 0x1f609e822a80af) (w 0xfc405f88a114e5 0x126c26384c9089a 0x14c3cb83ad027a 0xa043d0807d15de)) (q (w 0x443d4879b06ee 0x17040ea84c681c3 0x3dc0c480010682 0x1ea43cd80fd0936) (w 0x1f4070877915de 0x60407b40e1827a 0x3de09e838711ce 0x426381d502e9))))) (q (q (q (q (w 0x14c09e8b9d000a 0x208a002cb5b171a 0x36e02987e101b6 0x22d421681810231) (w 0x13ec18281f68223 0x195434283851596 0x19a433281cb0c6e 0xa8c05f867f0c12)) (q (w 0x1d4c40a80cd0572 0x3360a281470222 0x3da088c7510709 0xddc0eb828104f6) (w 0xa8c0888303060a 0x1f643ea87410a1e 0x11341f880cd0fba 0x4c57784c70992))) (q (q (w 0x4f45ce822b008a 0x11616e8145028e 0x36c02280dd0fa5 0x14c19a832f0b6e) (w 0x3841268011000a 0x243407e80d0800b 0x162022caff0dfa 0x2402240cd94fa)) (q (w 0x50c199832f000a 0x18c2002c13d01c2 0xa5a022c85d0482 0x5c40e881bf09ea) (w 0x31c0e840d18256 0xea441640c78256 0x2e340da80570922 0x15e0298b5b16aa)))) (q (q (q (w 0x15c06dc08516a9 0x15e1bb828100a6 0xec56589cd017d 0x19545ad8b7116aa) (w 0x6142f985f50cc6 0xddc14080530022 0xa0402b80db15de 0x44002805306ee)) (q (w 0xbf44b98aee80a7 0x45b081b1053e 0x1402982cb16b6 0x271c0c140058022) (w 0x2b40028b9a8023 0x22410a40059736 0x3cc3cb40538bbe 0x226010800480af))) (q (q (w 0x6d40d481ff0ebd 0x2fe1f88a72815b 0x662db80191719 0x42c08180ab151d) (w 0x2ae0bf81b501aa 0x15c23189dd0575 0x120420086c7084e 0x1e64072808d00b2)) (q (w 0xc0437180ab15de 0x1ea43cd81d90476 0x20e433186710032 0xa0458985f30be2) (w 0x2d54053824d06da 0x15e1b58b610042 0x2d82046c1d30169 0x2b8c36240a786d6)))))) (q (q (q (q (q (w 0x5405b82ae8157 0x12c04180030002 0x1ce41b58a23131a 0x1b402c400382c2) (w 0x19c4534848301ca 0xc2f985f10cc6 0x1e7457780fd02c2 0x47410840038f52)) (q (w 0x1ec09e83f70d8e 0x288c4c6801100ee 0x1bec000401181fa 0x1dc53480f9089a) (w 0x3f42f980ef0cc6 0x33c001801100db 0x15c1b682810032 0x465c680a715de))) (q (q (w 0x6d44b6805b0209 0x29c00c879a814f 0x15c1b580110362 0xd43fc40118042) (w 0xabc04f800e806b 0xdfc00a800110ee 0x6ec0ce836b031e 0x1e6c0cf86c702fe)) (q (w 0xb02007c0110032 0x20c17382e5056e 0x61c008c04b03e6 0x562fc86270306) (w 0x120c02c8a41030d 0xc334867b00da 0x1e841b68281002a 0x843cc87a90f36)))) (q (q (q (w 0x9340d88aef01fa 0x643bc800f0596 0x5435d400386d6 0xc3cb80e30cd2) (w 0x843d4879b0f42 0x9340d88aef01fa 0x643bc800f0596 0x240ce400386d6)) (q (w 0xdac00c879b0006 0x8c165400382fe 0x143c476400f8362 0x8e0e985348033) (w 0x25ba025c25d0419 0x97404c405784ba 0xce12e803280db 0xe1b780031519))) (q (q (w 0xb7403a80450f25 0x7cc3d4850f0006 0x216c198824e808b 0x20fc13a81f3008a) (w 0x1c62041c85d0c5e 0x30c3cb4099974a 0x9d4080409f8f4a 0x1404c40b59036)) (q (w 0x3a04cc0030042 0x694049400f85ba 0x109c5c086c7147a 0x164078809f1276) (w 0x220400b879901d2 0x18c431a800f03b2 0x11438c885d0f42 0xb7400287a900ea))))) (q (q (q (q (w 0xc3c987a50132 0x150c0f140458f36 0xd04064407587ea 0x84022407580ea) (w 0x81c1b182ae808b 0x63c16e80010296 0x114015803103f2 0x20c5d2402b8006)) (q (w 0x2dc454682fd006a 0x2e6c5ad8b6f0b6e 0xc600180050056 0x644049815517a5) (w 0x16449d8b81084e 0x220402d80e901e2 0x18c431a8b5503b2 0xec5d280b50186))) (q (q (w 0xbf401a800f002e 0x2e345b785b7151a 0x140188b9b16b6 0x8401582dd0006) (w 0xae0018b9a801f 0x1600180051519 0xb740044031974a 0x7cc01d80c08013)) (q (w 0xb741658b710362 0x414f80310056 0x160c16480a2808b 0xac17e800312c2) (w 0x64458180488107 0x126007800103ce 0x133426784370565 0x7bc013805903ae)))) (q (q (q (w 0x9cc31a85e31102 0xd241a380491602 0x2ec06780170106 0x2545c680310056) (w 0x2401b8001053e 0x12639c82dd008a 0x3a4083804f1701 0xdc04a800501aa)) (q (w 0xa7413140938012 0xb740078ad10892 0x26416482988133 0x160008005001e) (w 0x9cc21780c500fd 0x1e5c00281911602 0x25401580310092 0xec0418341006e))) (q (q (w 0x2e3400480450126 0xec04183450002 0x2401b80450126 0x2d6c0158001171a) (w 0x242db81f8800b 0x1600280350006 0x2611a826f10b5 0x91a007c27d0159)) (q (w 0x7b40ac825108e2 0x90c4d18acd053e 0x5c28c821d05ea 0x12007c2dd001e) (w 0x222002cb610042 0x141bc8a8d0006 0x2f41ee82948007 0x1628c8a270486)))))))) (q (q (q (q (q (q (q (w 0xa010c3290005 0x57c001402b86d2 0xd60a980028063 0xa01bc33b0005) (w 0x1c34001403b86e2 0x1261ba8002808b 0xa03fc33d0005 0x26cc0014083866e)) (q (w 0x24e4fb80028113 0xa04ac2050005 0x2a6c0014099841e 0x28e1148002813f) (w 0x17fa005c00b0005 0x92400140b58042 0x2ee2188002816f 0xa05ec02103d5))) (q (q (w 0x2c400140c5829a 0x22e04580028163 0x42001c03f0005 0x8400a40118042) (w 0x15452384c4802b 0xfe01b80c88043 0x1cc440c80ff0fc1 0x5c01788a50936)) (q (w 0xfe01f8212805f 0x1e0a026c04d0f19 0x2c9c1c24055854a 0x36e074895c819f) (w 0x15202fc05f0311 0x5c2ec8663005e 0x106020848481bb 0x19e0e380670e79)))) (q (q (q (w 0x39c25083010521 0x26b4112803281c3 0xd1c1c2403394aa 0x14c33d40e58606) (w 0x3c6444838881cf 0x38e589889501c5 0x1b9a079caa311a1 0x10207bc7d703f6)) (q (w 0x1cc3704041875a 0x3e64ae8bf50f06 0x3fe37382fb0efd 0x17cc13a81d90f19) (w 0x1140428b131186 0xbec02086ec8203 0x1a0c33185d9008a 0x1b8403987888083))) (q (q (w 0x2c4c2f980410f06 0x7fc34b4041808a 0xa7c10f82e3022e 0x1ce00080c50016) (w 0x11c2f985d901da 0x1b943d6877b0e36 0x2dc1344047808a 0x11c00b801f0016)) (q (w 0x4a43c14047879a 0xc13a80750dd6 0x1d60228085015a 0x35414f80db00c1) (w 0x21403a86970002 0x4944d440ad808a 0x31414c80ea816f 0x1b3405b87dd0002))))) (q (q (q (q (w 0x1dfc07f80ed15aa 0x2b602280ad0dce 0x36e4d1885d0f19 0x69c031c0b100c5) (w 0xd0414a40b18352 0x36c4418227166a 0x2c417a8325070a 0x1e4206dc017008a)) (q (w 0x268c42286e100ba 0x1a5c37a80550202 0x1764317867101b6 0x3142f985f1053e) (w 0x5c0228b13003e 0x112403f821080ab 0x1b343ee82990eda 0x2b5405b801f018a))) (q (q (w 0x154373877f01fe 0x114056801705b2 0x1ca02ac047079a 0x1760228b131136) (w 0x17407481b516fd 0x1d402a82cb03d2 0x17603083cd008e 0x3fc076807d17c1)) (q (w 0x174373877f0fae 0x15402383cd008a 0x7c14f80f880bb 0x5c02280850082) (w 0x204037404185b2 0x3dc05286250c42 0x1dfc3eb80ff0262 0x1043ea87410dce)))) (q (q (q (w 0x15402e801705b2 0x10602383cd008a 0x402ac07f0455 0x1fc4a889b080bb) (w 0x79c33b801f017a 0x5c16c80b70e5a 0x1b74391871700ba 0x9341e680470082)) (q (w 0x106024803b008a 0xa7c17182f50161 0x19ec00f80c50c4e 0x11e37287b1045e) (w 0x1bac3c18069016d 0x1702003c045000e 0x7cc00c405d8332 0x1dec3dd87b70f7e))) (q (q (w 0xafc4dd40198dca 0x120423288c30172 0x2a1c07887290dda 0xb8c17285a703e6) (w 0x20e42f48067009a 0x17c441f86210cc2 0x9d442e862f0c62 0x5c34b801905b2)) (q (w 0x19e04580c8809b 0x1a638d80a70f61 0x108c005800d0119 0x220426b842700da) (w 0x1a442e80070c6a 0xf0402280330006 0xec34b82a90926 0x322003c0670082)))))) (q (q (q (q (q (w 0x6a410d400d8106 0x168a033c0070596 0x5428784a70d62 0x1ec43db87bf01da) (w 0x11438d86e50ef6 0x1b6126803b0d2e 0x18845bf80e905c5 0x18bc14f8061036a)) (q (w 0x114036885d0002 0x7a4033803b0d2e 0x1e00180070596 0x10401d80690065) (w 0xc40004067808a 0x2b5405386d1026e 0x16c022803b0066 0x1a60da896d01d2))) (q (q (w 0x37c1a0805d0001 0x11401980690e62 0x3a401d806104fa 0x1a5c03381b512da) (w 0x104003803b04fa 0x1760ff843c8067 0x42406889cf0061 0xa3c02e805b036a)) (q (w 0xcc16581e901ae 0x9fa003c041000e 0x88c0878a651562 0x10401d80b1064a) (w 0x27a019c0070112 0x13c5348701089a 0x1dec3d887bf017a 0xec38d87b30dca)))) (q (q (q (w 0x68c4e28264809f 0x1e4202ec01f053e 0x1b843c68783013a 0x19e12680450f0a) (w 0x1a636e80b70e59 0x9dc21185231545 0xc41e2890f0a06 0x17600f805b00ba)) (q (w 0x1bd4027806700d2 0x1a5c02282d9002e 0x10401d80070066 0x22143604033849a) (w 0xcc16581a9007e 0xb0c45f403f8082 0x9bc1388a6908ca 0x33c25080bd01c2))) (q (q (w 0x1d4c4118be70616 0x1cb43c686f1100e 0xfc34b8019009a 0x1c00b80450066) (w 0x24f200cc24d0076 0x28c023828b084e 0x5c3bd801d02b2 0x21c0d48ae70076)) (q (w 0x26bc13c401d8082 0x1dc09e83a90682 0x61c0c18483070a 0x18842ee86670c5e) (w 0xc92019c4930c4a 0x3c3628b0d018a 0x2b9c17a803b0066 0x5c00e8ad50352))))) (q (q (q (q (w 0x124c020803b008a 0x140d48ae705ea 0xec00382d9087a 0x432002c0410032) (w 0x3e069821100fe 0x3c2a380931109 0x6425e80a9001f 0x10401d8007000a)) (q (w 0xc94147893c800b 0x10f404c82010162 0x6400380410076 0x9200ec0050596) (w 0x31414580310a52 0xa5c02d81e7003e 0x6400b8095051e 0x10401d80050596))) (q (q (w 0xf3400e8007097a 0x1e21380aa800b 0x1601580490009 0x1eb43df80e30f6d) (w 0x46008898c8033 0x2ab413a8a7d01b1 0x1e443c6877f0f12 0x4200ec77b0f06)) (q (w 0x184430a85d90bba 0x4607e824d008a 0x231400fc2fd0b4d 0x2d1c03140259186) (w 0xce00280890352 0xfe07e822b002d 0x652020c15d0089 0xbdc12285390d3e)))) (q (q (q (w 0x29bc43a8af900a6 0x522023c27501fa 0xbdc2a288810bae 0x2434353863505f2) (w 0xe22026c0fd070e 0x34109404f9216 0x1eb2006c0330596 0x6d40b9804100b6)) (q (w 0x1b22019c00501aa 0x25d407784390122 0x3ca031c0fd131a 0x27d448785030406) (w 0x22144e282110346 0x188c1e28063027a 0x126c60887ad00b6 0x2c019801701fa))) (q (q (w 0x1eec3df80450002 0x16c3a640338f62 0x42c020804f0062 0x3540da827501d2) (w 0xa7c00280450006 0x1d6c04280468007 0x239417e874d101e 0x414f8275009e)) (q (w 0x1e4080404181fa 0x11427780410fba 0x2334125404181fa 0x25d402685f50932) (w 0x27c09e870f131a 0xa8422181c30422 0x234433686d9084e 0x11c13a807700f6))))))) (q (q (q (q (q (q (w 0x1e41e2880f0eb6 0x239417c82f705fa 0x10402d805d0046 0x13bc001801701fa) (w 0x414f800b008a 0x3f406a80168007 0x22a413a804f01d2 0x414f80030ff6)) (q (w 0xe0068033008a 0x1e1455680e70199 0x1a019c78d04ea 0x4ea003c0591276) (w 0x26c21381bf0b8a 0x1dc4a6834111a2 0x18dc02988cd10b2 0x8c003867b0cea))) (q (q (w 0x1e3413a87850016 0x18400b803300b6 0x18445280450f22 0xc00687830ef6) (w 0x1e13a804e8007 0x132a011c0570a11 0x142428283a9017e 0x176432a82e703da)) (q (w 0xa7c58985f30bea 0x10614d816e8067 0xa2023c74d17ed 0x104023828d051e) (w 0x26bc28e80170066 0x20c1458055007e 0x4062829f00fe 0x8fa014c1e7008a)))) (q (q (q (w 0x43405d816915a2 0xa2019c1b500aa 0x12fa014c003001a 0x10414d82991632) (w 0x10bc59d8058808f 0x13e556877f009b 0xa3c146851b0045 0x1b14139804f001e)) (q (w 0x1fc04189af008e 0x1e2c0228001018a 0x1dec0018061002e 0xa400687910f06) (w 0x8e4478b128007 0x3a401f80370041 0x6d402280230053 0x24cc3114037853e))) (q (q (w 0xdc3d6805b02e6 0x1402287b703e6 0x7c4ae4037836a 0x99200fc0850046) (w 0x11400f874d00fa 0xa41658109053e 0xb2c08481e9036a 0x7a406b8109006e)) (q (w 0x8e001800d0596 0x8c02d80650061 0xb2c00281b50212 0xaf44c640238006) (w 0x189415682b50bba 0x4c23183ab0802 0x120c013805905ce 0x19ec14f862314d2))))) (q (q (q (q (w 0x4005805b0cd2 0x6424d81f3002a 0x1ecc3d887bf0f6e 0x3f412680450e7a) (w 0x6624d80c0802b 0x7c3eb87e10fa6 0x3f40228001053e 0x2d409f8238803f)) (q (w 0x24130898d10b2 0x188400885dd0c5e 0x9417c82f70c4a 0x169c13a824f05ce) (w 0x20643ad881f1046 0xa7c07e8045101e 0x254453440098002 0x25cc312813d0cce))) (q (q (w 0x2417e849b1346 0x92004c001053e 0x23c2b3812304da 0xa3c14b85290772) (w 0x240f380950516 0x406280310026 0x16c07e80450596 0x84404787fa8013)) (q (w 0xa7c0188885049e 0x2f8400086d1027a 0x2453188a915aa 0x3f400a801f00b6) (w 0xc0228023002e 0x26e40174009801a 0x18bc07281f48023 0x1bf42f8826f07e6)))) (q (q (q (w 0xd40c280a10d6a 0x11342638785027a 0x22943c5877b0022 0x38c07a83ad155a) (w 0x343c887830efe 0x5c02280030f12 0x7d2008c00900c2 0x61420c826f00a2)) (q (w 0x19a42f9865300a6 0x5c1d6802f01ba 0x219c1f980708027 0x4c22689c50d6a) (w 0x7c400883030472 0x1e2c3bd87850e6a 0x3d407d83ad155a 0x1e443c1877f01c6))) (q (q (w 0x1140018789001a 0xa7c0048061002e 0xa6c2b340118002 0x13e4362850d0532) (w 0x22943c8877b026a 0x2543c4877f075a 0x18400b800d003a 0xc16580450012)) (q (w 0x4e0088001018a 0x195c27d853b0831 0x99c30886150d06 0x4c18283030472) (w 0x1e2c3bd87850022 0x3d407d83ad155a 0x1e443c1877f01c6 0x1140018789001a)))))) (q (q (q (q (w 0x460048061002e 0x4f41dc88850421 0x113401689550072 0x4f407781828027) (w 0x6e430d4015898e 0x8840ef80af0166 0xf4022804b125a 0x4c00a401d800a)) (q (w 0x560ea82688027 0x13141fb809501a5 0x3a401c83b9002a 0x233c01e801d0026) (w 0x25c15384270d8a 0xb2c00280450a1e 0x5c3c487910f06 0xc40058061114a))) (q (q (w 0x20ea009c05b0002 0x89c00a809f0196 0x79c25f85290ace 0x95c14b808f0086) (w 0x4c3c68095051e 0x4062800b0062 0x1dec00182cb000a 0x4402d8009001a)) (q (w 0x1cb407480068007 0x1c5c022803301aa 0x299c139804c800f 0x20c4d780410d7e) (w 0x1cb40f38a7700fe 0x126c022871f0186 0x20e451285088013 0x2174127863103da)))) (q (q (q (w 0x146c220801a8023 0x1cb40f3800f14ee 0x16c31683c50022 0x11400380170012) (w 0x31a003c29f0e2e 0x140da80210216 0x6400b4005812a 0x7cc02f8341000a)) (q (w 0xa7c00382cb0e52 0x11400080c50016 0x1ac38d872b0e2e 0x3400187230e62) (w 0x5426340038076 0x2d2c000800b006a 0xac024803b0006 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h61 h95 h97 h109 h110 h112 h117 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,Z952,(R u34 Z1916 34),Z3493⟩,⟨Z314,Z1202,(R (R Z2193 u47 47) u59 59),Z3784⟩,⟨Z541,Z1404,Z2636,Z3946⟩,⟨Z735,Z1617,(R (R Z2964 u123 123) u125 125),Z4039⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z3572⟩,⟨Z383,Z1260,Z2233,Z3847⟩,⟨Z590,Z1439,Z2682,Z3970⟩,⟨Z787,(R u98 Z1736 98),(R (R Z3094 u59 59) u64 64),Z4059⟩⟩,⟨⟨Z175,(R Z1075 u117 117),Z2043,Z3637⟩,⟨(R u1 Z423 1),(R u18 Z1305 18),(R Z2275 u112 112),Z3899⟩,⟨Z620,Z1500,(R Z2723 u55 55),Z3993⟩,⟨(R Z826 u112 112),Z1789,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4079⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),Z3716⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z671,(R u126 Z1542 126),(R (R Z2906 u119 119) u128 128),Z4018⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z3351,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,(R u98 Z1938 98),Z3505⟩,⟨Z329,Z1222,(R (R Z2217 u111 111) u123 123),Z3792⟩,⟨Z546,Z1423,(R (R Z2645 u119 119) u123 123),(R Z3956 u117 117)⟩,⟨(R u95 Z753 95),(R (R Z1631 u31 31) u64 64),(R u126 Z2992 126),Z4044⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1008 82),Z2013,Z3601⟩,⟨Z399,Z1274,Z2247,Z3858⟩,⟨Z605,Z1447,Z2692,Z3975⟩,⟨Z792,Z1746,(R (R Z3118 u123 123) u128 128),Z4063⟩⟩,⟨⟨Z194,(R u18 Z1087 18),Z2056,Z3644⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3903⟩,⟨(R Z643 u45 45),Z1514,(R u126 Z2794 126),(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u97 97),Z3317,(R Z4093 u117 117)⟩⟩,⟨⟨Z287,(R u95 Z1160 95),(R u34 Z2131 34),Z3724⟩,⟨Z512,(R u95 Z1368 95),(R u98 (R u82 Z2583 82) 98),Z3929⟩,⟨Z698,(R u127 (R u95 Z1583 95) 127),(R Z2911 u128 128),Z4023⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),Z3434,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,Z1965,Z3539⟩,⟨Z333,Z1226,(R (R Z2222 u111 111) u123 123),Z3809⟩,⟨Z554,Z1428,Z2653,Z3961⟩,⟨Z778,Z1643,(R u126 Z3003 126),Z4048⟩⟩,⟨⟨(R u65 Z127 65),Z1021,Z2025,Z3616⟩,⟨Z403,Z1285,Z2258,Z3864⟩,⟨Z612,(R u61 Z1465 61),Z2696,Z3979⟩,⟨Z796,Z1769,(R Z3123 u128 128),(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1113 82),(R u109 Z2091 109),Z3680⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R (R Z2354 u45 45) u62 62),(R Z3909 u112 112)⟩,⟨(R u109 Z653 109),(R u126 Z1533 126),Z2878,(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),Z3324,Z4103⟩⟩,⟨⟨(R Z295 u66 66),Z1187,(R u98 Z2145 98),Z3758⟩,⟨Z522,(R u95 Z1384 95),Z2597,Z3936⟩,⟨Z709,(R u127 (R u95 Z1592 95) 127),Z2946,(R Z4029 u117 117)⟩,⟨Z924,Z1852,Z3460,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z982 18),(R (R Z1984 u47 47) u55 55),Z3553⟩,⟨Z347,Z1230,Z2228,Z3829⟩,⟨Z564,Z1433,Z2678,Z3965⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z3071,Z4054⟩⟩,⟨⟨Z139,Z1039,Z2031,Z3620⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),(R Z2270 u112 112),Z3881⟩,⟨Z616,(R u95 Z1476 95),(R u61 Z2709 61),Z3985⟩,⟨Z814,Z1779,(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1121 82),(R u109 Z2102 109),Z3688⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),Z2488,Z3916⟩,⟨(R u109 Z660 109),Z1538,(R (R Z2884 u55 55) u64 64),Z4012⟩,⟨(R u82 Z901 82),(R u34 Z1812 34),Z3333,Z4108⟩⟩,⟨⟨Z305,Z1196,(R u98 Z2158 98),Z3763⟩,⟨Z529,Z1399,(R (R Z2619 u55 55) u59 59),Z3942⟩,⟨(R Z720 u110 110),(R u127 (R u95 Z1598 95) 127),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨Z940,(R u109 Z1887 109),Z3467,(R (R Z4136 u112 112) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4143 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,(R u34 Z1922 34),Z3495⟩,⟨Z317,Z1211,(R (R Z2195 u47 47) u59 59),Z3787⟩,⟨Z542,Z1407,(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2965,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),Z3575⟩,⟨Z389,Z1265,Z2235,Z3848⟩,⟨Z593,Z1440,Z2683,(R Z3972 u112 112)⟩,⟨Z789,(R u98 Z1739 98),(R (R Z3096 u59 59) u64 64),(R Z4060 u117 117)⟩⟩,⟨⟨Z176,Z1076,Z2044,Z3639⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),(R u109 Z2320 109),Z3900⟩,⟨Z621,Z1501,Z2753,Z3994⟩,⟨(R Z827 u112 112),Z1790,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3719⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z677,(R u126 Z1545 126),(R (R Z2907 u119 119) u128 128),Z4019⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),Z3359,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,(R u98 Z1943 98),Z3506⟩,⟨Z330,Z1223,(R Z2218 u111 111),Z3794⟩,⟨Z547,Z1424,(R (R Z2646 u119 119) u123 123),Z3957⟩,⟨(R u95 Z764 95),(R u95 Z1633 95),Z2995,(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1009 82),Z2016,Z3602⟩,⟨Z400,Z1277,Z2252,Z3860⟩,⟨Z606,(R u61 Z1454 61),Z2693,(R Z3976 u117 117)⟩,⟨Z793,Z1754,(R (R Z3119 u123 123) u128 128),Z4065⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1094 18),(R Z2059 u112 112),Z3649⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3904⟩,⟨(R u109 Z648 109),(R Z1525 u62 62),(R u126 Z2799 126),(R Z4000 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z3318,Z4095⟩⟩,⟨⟨Z288,(R Z1178 u119 119),(R u34 Z2134 34),Z3729⟩,⟨Z513,(R u95 Z1372 95),(R u98 (R u82 Z2586 82) 98),(R Z3931 u112 112)⟩,⟨Z702,(R u127 (R u95 Z1586 95) 127),Z2912,(R Z4025 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1838 98),Z3437,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4153 u117 117),Z88,Z88⟩,(R u18 Z971 18),(R (R Z1979 u47 47) u55 55),Z3540⟩,⟨Z335,Z1227,Z2223,Z3823⟩,⟨Z556,Z1429,Z2664,Z3962⟩,⟨Z779,(R Z1658 u128 128),(R u126 Z3004 126),Z4050⟩⟩,⟨⟨(R u65 Z128 65),Z1023,Z2026,Z3617⟩,⟨Z404,Z1286,Z2259,Z3866⟩,⟨Z613,(R u61 Z1466 61),Z2697,Z3982⟩,⟨Z797,Z1770,(R u63 (R u61 Z3135 61) 63),Z4071⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1114 82),Z2093,Z3683⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),(R (R Z2458 u47 47) u64 64),(R Z3913 u117 117)⟩,⟨(R u109 Z654 109),Z1534,(R (R Z2880 u55 55) u64 64),Z4009⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z3325,(R Z4105 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),Z1190,(R u98 Z2151 98),Z3760⟩,⟨Z524,(R Z1391 u123 123),Z2604,Z3937⟩,⟨Z714,(R u127 (R u95 Z1594 95) 127),Z2947,Z4030⟩,⟨Z935,Z1868,Z3463,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4158 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z983 18),Z1988,Z3559⟩,⟨Z377,Z1232,Z2229,Z3830⟩,⟨Z565,Z1436,Z2679,Z3966⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z3091,(R Z4056 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),Z1048,Z2034,Z3632⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),(R Z2271 u112 112),Z3895⟩,⟨Z617,Z1479,(R u61 Z2717 61),Z3986⟩,⟨Z815,Z1780,(R u126 Z3221 126),Z4075⟩⟩,⟨⟨(R u65 Z231 65),Z1126,(R u109 Z2103 109),Z3690⟩,⟨Z471,Z1337,Z2513,Z3918⟩,⟨(R u109 Z663 109),(R u126 Z1539 126),Z2897,Z4013⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),Z3335,(R Z4109 u117 117)⟩⟩,⟨⟨Z308,Z1197,(R u98 Z2163 98),Z3764⟩,⟨Z530,Z1400,(R (R Z2620 u55 55) u59 59),Z3943⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1599 95) 127),(R (R Z2960 u123 123) u125 125),Z4035⟩,⟨Z949,(R u109 Z1893 109),Z3488,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4144 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u98 Z1932 98),Z3496⟩,⟨Z320,Z1214,(R (R Z2196 u47 47) u59 59),Z3789⟩,⟨Z543,Z1412,(R (R Z2642 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2981,Z4042⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4165,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3578⟩,⟨Z391,Z1268,Z2240,Z3849⟩,⟨Z594,Z1441,Z2690,Z3973⟩,⟨Z790,(R u98 Z1742 98),Z3111,Z4061⟩⟩,⟨⟨Z184,(R u18 Z1081 18),Z2047,Z3641⟩,⟨(R u1 Z426 1),(R u18 Z1308 18),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3901⟩,⟨Z630,Z1503,Z2757,Z3995⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,(R u126 (R (R Z3228 u110 110) u125 125) 126),(R Z4085 u112 112)⟩⟩,⟨⟨Z275,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3721⟩,⟨(R Z509 u66 66),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3925⟩,⟨Z678,(R u126 Z1546 126),(R (R Z2909 u119 119) u128 128),Z4020⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z3395,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,Z965,(R u98 Z1950 98),Z3517⟩,⟨Z331,Z1224,(R (R Z2219 u111 111) u123 123),Z3799⟩,⟨Z548,Z1426,Z2647,Z3958⟩,⟨(R Z772 u111 111),(R u95 Z1634 95),(R u126 Z2997 126),Z4046⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1011 82),Z2019,Z3613⟩,⟨Z401,Z1280,Z2253,Z3861⟩,⟨Z607,(R u61 Z1456 61),Z2694,Z3977⟩,⟨Z794,Z1763,(R (R Z3120 u123 123) u128 128),Z4067⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1095 18),Z2064,Z3651⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),Z2342,Z3906⟩,⟨Z650,(R u126 Z1530 126),(R Z2802 u117 117),Z4004⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),Z3319,Z4097⟩⟩,⟨⟨Z289,Z1182,(R u34 Z2135 34),Z3745⟩,⟨Z518,(R u95 Z1378 95),(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z703,(R u127 (R u95 Z1588 95) 127),(R u61 Z2918 61),Z4027⟩,⟨Z917,(R u98 Z1839 98),Z3439,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4154,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z972 18),(R (R Z1982 u47 47) u55 55),Z3542⟩,⟨Z344,Z1228,Z2224,Z3826⟩,⟨Z558,Z1430,Z2670,Z3963⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),(R u126 Z3010 126),Z4051⟩⟩,⟨⟨(R u65 Z129 65),Z1027,Z2028,Z3618⟩,⟨Z405,Z1287,Z2265,Z3868⟩,⟨Z614,(R u61 Z1467 61),Z2699,Z3983⟩,⟨Z804,Z1777,(R u63 (R u61 Z3137 61) 63),Z4072⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1115 82),(R u109 Z2096 109),Z3684⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),(R (R Z2459 u47 47) u64 64),Z3914⟩,⟨(R u109 Z657 109),(R u126 Z1535 126),(R (R Z2881 u55 55) u64 64),Z4010⟩,⟨(R u18 Z887 18),(R u34 Z1803 34),Z3327,Z4106⟩⟩,⟨⟨(R Z298 u66 66),Z1191,(R u98 Z2152 98),Z3761⟩,⟨Z525,Z1394,(R (R Z2615 u55 55) u59 59),Z3938⟩,⟨Z718,(R u127 (R u95 Z1595 95) 127),Z2948,Z4031⟩,⟨Z936,(R Z1877 u45 45),Z3464,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4159 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3560⟩,⟨Z378,Z1233,Z2230,Z3831⟩,⟨Z574,Z1437,Z2680,Z3967⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),(R (R Z3092 u59 59) u64 64),Z4057⟩⟩,⟨⟨Z172,Z1057,Z2040,Z3633⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),(R Z2272 u112 112),Z3896⟩,⟨Z618,(R u95 Z1485 95),(R u61 Z2718 61),Z3987⟩,⟨Z817,Z1781,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z232 65),Z1129,Z2106,Z3697⟩,⟨Z472,Z1341,(R (R Z2537 u97 97) u117 117),Z3919⟩,⟨(R u109 Z664 109),Z1540,Z2898,Z4014⟩,⟨(R u82 Z903 82),(R u34 Z1814 34),Z3337,Z4110⟩⟩,⟨⟨Z309,Z1199,Z2170,Z3773⟩,⟨Z531,Z1401,Z2623,Z3944⟩,⟨(R Z723 u110 110),(R u95 Z1600 95),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨Z950,(R (R Z1901 u97 97) u117 117),Z3489,(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u98 Z1937 98),Z3500⟩,⟨Z328,Z1218,Z2198,Z3791⟩,⟨Z545,Z1413,(R Z2644 u123 123),Z3954⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R Z2990 u62 62),Z4043⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1007 82),Z2011,Z3579⟩,⟨Z395,Z1271,Z2242,Z3854⟩,⟨Z599,Z1442,Z2691,Z3974⟩,⟨Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3112,Z4062⟩⟩,⟨⟨Z187,(R u18 Z1083 18),Z2053,Z3642⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3902⟩,⟨Z632,Z1512,(R u126 Z2793 126),Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4091⟩⟩,⟨⟨Z276,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3722⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3928⟩,⟨Z690,Z1547,(R (R Z2910 u119 119) u128 128),Z4022⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),Z3397,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z1958,Z3536⟩,⟨Z332,Z1225,(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨Z551,Z1427,Z2652,Z3959⟩,⟨Z777,(R u95 Z1637 95),(R u126 Z2998 126),Z4047⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1012 82),Z2020,Z3614⟩,⟨Z402,Z1282,Z2257,Z3863⟩,⟨Z611,(R u61 Z1457 61),Z2695,Z3978⟩,⟨Z795,Z1768,(R (R Z3122 u123 123) u128 128),Z4068⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1109 82),(R Z2089 u45 45),Z3670⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),Z2344,Z3907⟩,⟨(R u109 Z651 109),Z1532,Z2859,(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,Z3321,Z4099⟩⟩,⟨⟨Z293,Z1184,(R u34 Z2137 34),Z3756⟩,⟨Z519,(R u95 Z1379 95),Z2594,(R Z3935 u117 117)⟩,⟨Z705,(R u127 (R u95 Z1589 95) 127),(R u61 Z2919 61),Z4028⟩,⟨Z922,Z1850,Z3445,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4155,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z973 18),(R (R Z1983 u47 47) u55 55),Z3543⟩,⟨Z345,Z1229,Z2226,Z3828⟩,⟨Z559,Z1432,Z2671,Z3964⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),Z3015,Z4053⟩⟩,⟨⟨(R u65 Z130 65),Z1038,Z2029,Z3619⟩,⟨Z406,(R u18 Z1290 18),Z2269,Z3872⟩,⟨Z615,(R u95 Z1474 95),(R u61 Z2708 61),Z3984⟩,⟨Z808,Z1778,(R u63 (R u61 Z3139 61) 63),Z4073⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1120 82),(R u109 Z2097 109),Z3686⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),(R (R Z2460 u47 47) u64 64),Z3915⟩,⟨(R u109 Z659 109),(R u126 Z1536 126),(R (R Z2883 u55 55) u64 64),Z4011⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z3328,Z4107⟩⟩,⟨⟨Z300,Z1192,(R u98 Z2157 98),Z3762⟩,⟨Z528,Z1395,(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨(R Z719 u110 110),(R u127 (R u95 Z1597 95) 127),Z2958,Z4032⟩,⟨Z938,(R u109 Z1880 109),Z3465,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4160 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z986 18),(R Z2006 u111 111),Z3561⟩,⟨Z382,Z1235,Z2231,Z3832⟩,⟨Z588,Z1438,Z2681,Z3969⟩,⟨Z786,(R u98 Z1735 98),(R (R Z3093 u59 59) u64 64),Z4058⟩⟩,⟨⟨Z174,(R Z1072 u117 117),Z2041,Z3635⟩,⟨(R u1 Z421 1),(R u18 Z1303 18),(R Z2274 u112 112),Z3897⟩,⟨Z619,(R Z1498 u125 125),(R u61 Z2720 61),Z3988⟩,⟨Z820,Z1782,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z233 65),Z1135,(R u109 Z2109 109),Z3703⟩,⟨Z486,Z1349,(R (R Z2539 u97 97) u117 117),Z3922⟩,⟨Z665,(R u126 Z1541 126),Z2901,Z4017⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),Z3339,Z4111⟩⟩,⟨⟨Z310,Z1200,(R (R Z2191 u47 47) u59 59),Z3774⟩,⟨Z532,Z1403,Z2624,Z3945⟩,⟨Z724,Z1606,(R Z2963 u125 125),Z4038⟩,⟨Z951,Z1905,Z3491,(R Z4139 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
