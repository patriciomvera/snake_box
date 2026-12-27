import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2457734 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443187381) (lf 135255501324486) (lf 136352327729216)) (node (lf 14161436819) (lf 7084401006900703232156) (lf 1117027414004367540) (lf 14161436819)) (node (lf 122606352326807) (lf 15101206729) (lf 3309863) (lf 122606352326807)) (node (lf 1532075) (lf 122610379350227) (lf 3342709) (lf 1532075))) (node (node (lf 13355901063) (lf 66524816023607) (lf 15839543498) (lf 13355901063)) (node (lf 118209782145159) (lf 14228750536) (lf 1693419987324829752) (lf 118209782145159)) (node (lf 53328528777233) (lf 1089990970819895442) (lf 3522875) (lf 53328528777233)) (node (lf 15906349229) (lf 68725987057741) (lf 100065222246416) (lf 15906349229))) (node (node (lf 95118293082253) (lf 103916399648939) (lf 15906709681) (lf 95118293082253)) (node (lf 120407194837147) (lf 15638077641) (lf 139104597278908) (lf 120407194837147)) (node (lf 1417385) (lf 1540279456911474710) (lf 3277139) (lf 1417385)) (node (lf 1450157) (lf 139103053717661) (lf 2031736) (lf 1450157))) (node (node (lf 82209907429036952849072140) (lf 68723839311901) (lf 68727597867123) (lf 82209907429036952849072140)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 3178761) (lf 85837127663781805736280084)) (node (lf 2751782921) (lf 123709622509781) (lf 3440993) (lf 2751782921)) (node (lf 133602945179827) (lf 123710025212113) (lf 102266795671606) (lf 133602945179827)))) (node (node (node (lf 9799024774) (lf 1396146674501828646) (lf 135255098441894) (lf 123159932829786)) (node (lf 30238650327059) (lf 35738222010417) (lf 2040055) (lf 30238650327059)) (node (lf 999887088878043286) (lf 1008921229187940496) (lf 3211569) (lf 999887088878043286)) (node (lf 4094009387) (lf 122610245066907) (lf 3449251) (lf 4094009387))) (node (node (lf 1138699) (lf 106115288719529) (lf 15168258218) (lf 1138699)) (node (lf 32437673631771) (lf 5839052807) (lf 1121531563521933496) (lf 32437673631771)) (node (lf 106113677910173) (lf 7852466261) (lf 3440961) (lf 106113677910173)) (node (lf 11879637135) (lf 123709890978005) (lf 123154966773776) (lf 11879637135))) (node (node (lf 17043571204103) (lf 103366643826842) (lf 15839592624) (lf 17043571204103)) (node (lf 120407060603019) (lf 6107537483) (lf 3162371) (lf 120407060603019)) (node (lf 1368103) (lf 119311441748167) (lf 3424599) (lf 1368103)) (node (lf 1581233) (lf 15101321435) (lf 102265050841116) (lf 1581233))) (node (node (lf 7674638256168252850312) (lf 103916399665309) (lf 13724936101522781667380) (lf 7674638256168252850312)) (node (lf 8117288054694580748428) (lf 663623) (lf 3359007) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 136903762043081) (lf 3309923) (lf 12416524455)) (node (lf 102816619585683) (lf 1013431976714764496) (lf 123157516910646) (lf 102816619585683)))) (node (node (node (lf 4764852231) (lf 100617327796375) (lf 1908937) (lf 138553498501216)) (node (lf 47830836371463) (lf 106115490054320) (lf 16577880247) (lf 47830836371463)) (node (lf 1318945) (lf 12470404365078758055954) (lf 3424567) (lf 1318945)) (node (lf 7315365933) (lf 999919527894007962) (lf 3219847) (lf 7315365933))) (node (node (lf 10403045515) (lf 864792845495992488) (lf 1941709) (lf 10403045515)) (node (lf 32437673615371) (lf 5973352521) (lf 1711436585663037500) (lf 32437673615371)) (node (lf 123708011454623) (lf 16443416787) (lf 3547567) (lf 123708011454623)) (node (lf 11812520078) (lf 139103053766869) (lf 1294366) (lf 11812520078))) (node (node (lf 87420906365067) (lf 35738222026805) (lf 1666395641519816786) (lf 87420906365067)) (node (lf 120407194820747) (lf 119860459298954) (lf 3285391) (lf 120407194820747)) (node (lf 12282306727) (lf 9076798002144061571222) (lf 3440987) (lf 12282306727)) (node (lf 11879686289) (lf 14967070879) (lf 136349911810076) (lf 11879686289))) (node (node (lf 3422773267) (lf 139100906021021) (lf 139104664576213) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 581647) (lf 3522847) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 1117015867454570708) (lf 3309933) (lf 15637815465)) (node (lf 1089971177462849682) (lf 1013430876934635680) (lf 117660227125306) (lf 1089971177462849682)))) (node (node (node (lf 10134610055) (lf 1107986125593821334) (lf 16712016073) (lf 10134610055)) (node (lf 118208171532435) (lf 178126521466952) (lf 2039929) (lf 118208171532435)) (node (lf 35736342749201) (lf 120410953375891) (lf 3391803) (lf 35736342749201)) (node (lf 15906218155) (lf 68725987057755) (lf 3383707) (lf 15906218155))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 16980484301) (lf 13624369291)) (node (lf 50031738707979) (lf 14027399367) (lf 139104664527037) (lf 50031738707979)) (node (lf 864779649745649808) (lf 9003002018649834406036) (lf 3293509) (lf 864779649745649808)) (node (lf 35737416572945) (lf 123709890928797) (lf 1753174) (lf 35737416572945))) (node (node (lf 10671480971) (lf 68723570860077) (lf 1108019665061036242) (lf 10671480971)) (node (lf 8043618172539944263818) (lf 14027432139) (lf 3449251) (lf 8043618172539944263818)) (node (lf 1368199) (lf 53332287348821) (lf 3244381) (lf 1368199)) (node (lf 1466419) (lf 1585320401323098192) (lf 119857371365406) (lf 1466419))) (node (node (lf 12013723795) (lf 139101174472877) (lf 139104933028021) (lf 12013723795)) (node (lf 1288047087694594062) (lf 6510223433) (lf 3309861) (lf 1288047087694594062)) (node (lf 12550774955) (lf 1558296054712647754) (lf 3424627) (lf 12550774955)) (node (lf 12416622771) (lf 16577798371) (lf 136351925076026) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 135255501324454) (lf 138551351017536)) (node (lf 117110136283283) (lf 9298010295745849426076) (lf 1135041812513849524) (lf 117110136283283)) (node (lf 122606352326799) (lf 123709085524113) (lf 3244331) (lf 122606352326799)) (node (lf 1400971) (lf 122610379350219) (lf 3252619) (lf 1400971))) (node (node (lf 13356032135) (lf 66524279136297) (lf 15839543466) (lf 13356032135)) (node (lf 963857191810515078) (lf 1630279) (lf 136905641238745) (lf 963857191810515078)) (node (lf 53330676293661) (lf 1089990970954113170) (lf 3350935) (lf 53330676293661)) (node (lf 15906218125) (lf 68725987057693) (lf 102264245534736) (lf 15906218125))) (node (node (lf 918828891648401546) (lf 102816351084699) (lf 15906513073) (lf 918828891648401546)) (node (lf 102814874558611) (lf 14027399305) (lf 139104060407996) (lf 102814874558611)) (node (lf 1482921) (lf 1540279456911376406) (lf 3342675) (lf 1482921)) (node (lf 12953460905) (lf 139103053652125) (lf 2064508) (lf 12953460905))) (node (node (lf 82209907429036952849072136) (lf 106115557187765) (lf 66528306159701) (lf 82209907429036952849072136)) (node (lf 85837127663781805736280076) (lf 14027432077) (lf 3178765) (lf 85837127663781805736280076)) (node (lf 3825606697) (lf 136903762043093) (lf 3490145) (lf 3825606697)) (node (lf 102816485367955) (lf 123710025179345) (lf 105565330604086) (lf 102816485367955)))) (node (node (node (lf 2617319431) (lf 1396146674501828630) (lf 1908841) (lf 136354072559706)) (node (lf 47830836371475) (lf 1441187618913452064) (lf 16712130743) (lf 47830836371475)) (node (lf 999887088878043278) (lf 1728595) (lf 3326259) (lf 999887088878043278)) (node (lf 3020251149) (lf 122610245001371) (lf 3506553) (lf 3020251149))) (node (node (lf 1006739467) (lf 136901614297257) (lf 1941613) (lf 1006739467)) (node (lf 50029859676187) (lf 14430052551) (lf 1121531563521802424) (lf 50029859676187)) (node (lf 123705863954589) (lf 7852433429) (lf 3473729) (lf 123705863954589)) (node (lf 11476983951) (lf 123709890977997) (lf 136349106503696) (lf 11476983951))) (node (node (lf 2080514063) (lf 103366643761306) (lf 15839396016) (lf 2080514063)) (node (lf 102815008776339) (lf 6107521035) (lf 3187075) (lf 102815008776339)) (node (lf 161630893957126) (lf 122610110881991) (lf 3490135) (lf 161630893957126)) (node (lf 1450129) (lf 15101321431) (lf 105563585773596) (lf 1450129))) (node (node (lf 1543675923) (lf 139100906021045) (lf 139104933028083) (lf 1543675923)) (node (lf 8117414157133615939732) (lf 663567) (lf 3408159) (lf 8117414157133615939732)) (node (lf 11342766217) (lf 136904298930389) (lf 3342691) (lf 11342766217)) (node (lf 133602945163411) (lf 1013431976714764448) (lf 136351656640566) (lf 133602945163411)))) (node (node (node (lf 2617434119) (lf 1107986675685277862) (lf 1908905) (lf 138555109113976)) (node (lf 47832447049751) (lf 106115490054304) (lf 2023639) (lf 47832447049751)) (node (lf 18144022470673) (lf 12470512453668838203410) (lf 3506487) (lf 18144022470673)) (node (lf 11879686315) (lf 1810525) (lf 3375485) (lf 11879686315))) (node (node (lf 11476787339) (lf 1116994424628740264) (lf 1941677) (lf 11476787339)) (node (lf 50029859659787) (lf 7047094345) (lf 1711436585662906428) (lf 50029859659787)) (node (lf 106113677893777) (lf 14832836821) (lf 3178821) (lf 106113677893777)) (node (lf 11409866894) (lf 139103053766861) (lf 1490998) (lf 11409866894))) (node (node (lf 87420906365063) (lf 35738222026797) (lf 1666395641519816754) (lf 87420906365063)) (node (lf 120409073868947) (lf 5436448781) (lf 3293443) (lf 120409073868947)) (node (lf 11342766215) (lf 9076798002144061472918) (lf 3490139) (lf 11342766215)) (node (lf 106114751733905) (lf 14967038111) (lf 138548935098396) (lf 106114751733905))) (node (node (lf 5570453523) (lf 106115557138589) (lf 139104664576181) (lf 5570453523)) (node (lf 1302559) (lf 1504246260973486094) (lf 3178789) (lf 1302559)) (node (lf 15637881001) (lf 1117012018962530504) (lf 3482023) (lf 15637881001)) (node (lf 1089973376486105234) (lf 1859683) (lf 119859250413626) (lf 1089973376486105234)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 16712016041) (lf 11208351879)) (node (lf 118209782145171) (lf 1679561) (lf 66528305946681) (lf 118209782145171)) (node (lf 53328528793617) (lf 133605092909203) (lf 3440955) (lf 53328528793617)) (node (lf 12685025453) (lf 53332555816989) (lf 1179664) (lf 12685025453))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 16980484269) (lf 13624500363)) (node (lf 87421711769747) (lf 14564270279) (lf 139104664395965) (lf 87421711769747)) (node (lf 1008911880453062800) (lf 1761367) (lf 3342661) (lf 1008911880453062800)) (node (lf 1369121227708629008) (lf 139103322218701) (lf 1785946) (lf 1369121227708629008))) (node (node (lf 10671480967) (lf 68723570860061) (lf 1108019665061036210) (lf 10671480967)) (node (lf 8043618171440365453450) (lf 14832738507) (lf 3514795) (lf 8043618171440365453450)) (node (lf 12282290311) (lf 66526963769431) (lf 3318163) (lf 12282290311)) (node (lf 63225878470707) (lf 1585320401323098144) (lf 123155906297886) (lf 63225878470707))) (node (node (lf 14161207443) (lf 139101174472861) (lf 136905641074869) (lf 14161207443)) (node (lf 1288047087694561294) (lf 6510223377) (lf 3326245) (lf 1288047087694561294)) (node (lf 1417387) (lf 1558296054712647706) (lf 3506547) (lf 1417387)) (node (lf 12685058227) (lf 15638225063) (lf 138550948364346) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 16443154581) (lf 127558517047462) (lf 119861129461846)) (node (lf 117110136348821) (lf 9298023808193998979228) (lf 1135043461982617780) (lf 117110136348821)) (node (lf 122606218076303) (lf 14027399313) (lf 3309867) (lf 122606218076303)) (node (lf 12550758539) (lf 122610379350171) (lf 3375481) (lf 12550758539))) (node (node (lf 1188989886728839174) (lf 106115288719541) (lf 15839346858) (lf 1188989886728839174)) (node (lf 963870385950048390) (lf 5839069255) (lf 136905641238713) (lf 963870385950048390)) (node (lf 53330676293649) (lf 5973385299) (lf 3375425) (lf 53330676293649)) (node (lf 11879669927) (lf 105180088500219139439820828) (lf 105562780467216) (lf 11879669927))) (node (node (lf 918828892453707914) (lf 846779546229620890) (lf 15638077617) (lf 918828892453707914)) (node (lf 120407060603027) (lf 15638143177) (lf 2023647) (lf 120407060603027)) (node (lf 1482925) (lf 1540278906820018198) (lf 3359063) (lf 1482925)) (node (lf 11879653521) (lf 9298167940976811344076) (lf 86871887822876) (lf 11879653521))) (node (node (lf 6493974569610265067656) (lf 106115557187757) (lf 66528306159669) (lf 6493974569610265067656)) (node (lf 103914654638235) (lf 15906611405) (lf 3457297) (lf 103914654638235)) (node (lf 7046832169) (lf 123709622509769) (lf 3514795) (lf 7046832169)) (node (lf 133603213615283) (lf 123710025113761) (lf 117659958689846) (lf 133603213615283)))) (node (node (node (lf 1543626759) (lf 1396146124410372118) (lf 197919140020264) (lf 138553095848026)) (node (lf 47832446984211) (lf 1441187618913386528) (lf 2023667) (lf 47832446984211)) (node (lf 999887088878010510) (lf 63228026216531) (lf 3359031) (lf 999887088878010510)) (node (lf 7315234859) (lf 999920078253867162) (lf 3539321) (lf 7315234859))) (node (node (lf 2885902347) (lf 136902151184565) (lf 200118431744044) (lf 2885902347)) (node (lf 50031738724379) (lf 14430036103) (lf 1121531562716496056) (lf 50031738724379)) (node (lf 106113677910161) (lf 14564368595) (lf 3506497) (lf 106113677910161)) (node (lf 11812552870) (lf 139103322218715) (lf 138548129792016) (lf 11812552870))) (node (node (lf 2080497675) (lf 102816283967642) (lf 15570960560) (lf 2080497675)) (node (lf 120407194820755) (lf 14698520779) (lf 3195139) (lf 120407194820755)) (node (lf 12282306727) (lf 122609976631495) (lf 3359067) (lf 12282306727)) (node (lf 106114751766673) (lf 15101321375) (lf 119857237147676) (lf 106114751766673))) (node (node (lf 1812127763) (lf 103916399599773) (lf 136905641320661) (lf 1812127763)) (node (lf 8117414157133615939724) (lf 614471) (lf 3440927) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 136904298930377) (lf 3211625) (lf 15637749927)) (node (lf 133603213598867) (lf 1013431976714698912) (lf 138550679928886) (lf 133603213598867)))) (node (node (node (lf 4765048839) (lf 1107986675685277846) (lf 16712016073) (lf 4765048839)) (node (lf 47832446984199) (lf 106115489988768) (lf 2023607) (lf 47832446984199)) (node (lf 35736342749213) (lf 120410953392339) (lf 3522871) (lf 35736342749213)) (node (lf 12684992683) (lf 53332555817045) (lf 3391869) (lf 12684992683))) (node (node (lf 13624270987) (lf 1116998273120764072) (lf 16980484301) (lf 13624270987)) (node (lf 50031738740763) (lf 7047159881) (lf 1711436585126035516) (lf 50031738740763)) (node (lf 123708011454621) (lf 16443449557) (lf 3227973) (lf 123708011454621)) (node (lf 1450033) (lf 139103053766813) (lf 1523770) (lf 1450033))) (node (node (lf 9731956871) (lf 35738222026781) (lf 1666395641519685682) (lf 9731956871)) (node (lf 8043492070650799079562) (lf 7315628109) (lf 3326211) (lf 8043492070650799079562)) (node (lf 12282290311) (lf 9076798001593970114710) (lf 3539291) (lf 12282290311)) (node (lf 12953460905) (lf 1008928926708973726) (lf 100066161770526) (lf 12953460905))) (node (node (lf 12013707411) (lf 139101174472885) (lf 134706483601589) (lf 12013707411)) (node (lf 17044242358287) (lf 1712209) (lf 3195173) (lf 17044242358287)) (node (lf 1400875) (lf 1117015867454570696) (lf 3359091) (lf 1400875)) (node (lf 7852171315) (lf 2900067) (lf 123157785346106) (lf 7852171315)))) (node (node (node (lf 13355835527) (lf 35737953558581) (lf 136904835670185) (lf 13355835527)) (node (lf 100615985488007) (lf 1745097) (lf 1693419988130267192) (lf 100615985488007)) (node (lf 53330676293663) (lf 981902380739747986) (lf 3473723) (lf 53330676293663)) (node (lf 15906250925) (lf 68725718605853) (lf 85771570872336) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 1414163272302936090) (lf 15906480301) (lf 7453250302387237781643)) (node (lf 87421711769739) (lf 15638012103) (lf 139104597410012) (lf 87421711769739)) (node (lf 368681) (lf 48934106587159) (lf 3359055) (lf 368681)) (node (lf 12953460909) (lf 123709890863261) (lf 1835104) (lf 12953460909))) (node (node (lf 711647915559436422) (lf 68723839311925) (lf 1108019114164240562) (lf 711647915559436422)) (node (lf 8043618172539877081226) (lf 15906480331) (lf 3547567) (lf 8043618172539877081226)) (node (lf 3288670247) (lf 66526963769429) (lf 3375457) (lf 3288670247)) (node (lf 11289920813158069854226) (lf 1585320401323032608) (lf 136350046027806) (lf 11289920813158069854226))) (node (node (lf 12013756563) (lf 139100905971869) (lf 139104664330421) (lf 12013756563)) (node (lf 1288046537603203086) (lf 15101206733) (lf 3162407) (lf 1288046537603203086)) (node (lf 12550774955) (lf 1558296054712582170) (lf 3539315) (lf 12550774955)) (node (lf 16443154611) (lf 16577798311) (lf 119859653066816) (lf 16443154611))))) (node (node (node (node (lf 1204363) (lf 1499191) (lf 135255501095078) (lf 138552827412566)) (node (lf 1237015) (lf 1581121) (lf 16712130803) (lf 1237015)) (node (lf 720663361889681550) (lf 15101206673) (lf 3326251) (lf 720663361889681550)) (node (lf 3288703019) (lf 122610245066955) (lf 3424633) (lf 3288703019))) (node (node (lf 109962438189190) (lf 136901614297269) (lf 129757540335786) (lf 109962438189190)) (node (lf 1269787) (lf 4899528711) (lf 1121531563521933528) (lf 1269787)) (node (lf 88521357631633) (lf 6241853525) (lf 3408193) (lf 88521357631633)) (node (lf 11879669903) (lf 105181121531399715324264476) (lf 119856431841296) (lf 11879669903))) (node (node (lf 1171471) (lf 103366643826858) (lf 15839592656) (lf 1171471)) (node (lf 102814874558603) (lf 1663051) (lf 2015454) (lf 102814874558603)) (node (lf 12081004712) (lf 122610110882003) (lf 3408215) (lf 12081004712)) (node (lf 1450153) (lf 8265136760400524181660) (lf 100066027552796) (lf 1450153))) (node (node (lf 7674638256168252850316) (lf 139101174472891) (lf 13724918087124272185396) (lf 7674638256168252850316)) (node (lf 121506840682637) (lf 663627) (lf 3490077) (lf 121506840682637)) (node (lf 11879653543) (lf 136904298930391) (lf 3539297) (lf 11879653543)) (node (lf 133602810945683) (lf 123709890896033) (lf 119858981978166) (lf 133602810945683)))) (node (node (node (lf 2617368583) (lf 101717107957927) (lf 2040041) (lf 136354475212896)) (node (lf 30238650327047) (lf 1441187618644951072) (lf 16577880279) (lf 30238650327047)) (node (lf 999886538786652302) (lf 63227757748243) (lf 3408183) (lf 999886538786652302)) (node (lf 7315267629) (lf 999920078253801626) (lf 3187075) (lf 7315267629))) (node (node (lf 10403029131) (lf 136902151184553) (lf 2072813) (lf 10403029131)) (node (lf 32437673615379) (lf 117661167575174) (lf 2072701) (lf 32437673615379)) (node (lf 123705863954577) (lf 14832804051) (lf 3522881) (lf 123705863954577)) (node (lf 11812552846) (lf 123709890977949) (lf 1277980) (lf 11812552846))) (node (node (lf 2080497671) (lf 1548349) (lf 1990771) (lf 2080497671)) (node (lf 102815008776331) (lf 14698504331) (lf 3227907) (lf 102815008776331)) (node (lf 1384615) (lf 9076798002144061571270) (lf 3391835) (lf 1384615)) (node (lf 12953460909) (lf 14967070935) (lf 123155772080156) (lf 12953460909))) (node (node (lf 3422740499) (lf 139100906021037) (lf 136905641320629) (lf 3422740499)) (node (lf 8117414155484147122316) (lf 614415) (lf 3490079) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 1008925627905638600) (lf 3309929) (lf 12416589993)) (node (lf 837769598330101906) (lf 1013431976446263456) (lf 105565599039546) (lf 837769598330101906)))) (node (node (node (lf 11208302727) (lf 1107986675685179542) (lf 16712016041) (lf 11208302727)) (node (lf 100615985488019) (lf 106115221553312) (lf 16577650871) (lf 100615985488019)) (node (lf 53328528793629) (lf 133605092925651) (lf 3359035) (lf 53328528793629)) (node (lf 11611234445) (lf 53332555817037) (lf 3416479) (lf 11611234445))) (node (node (lf 11476885643) (lf 1531963) (lf 16980484269) (lf 11476885643)) (node (lf 50031738707987) (lf 5973286921) (lf 139104664527069) (lf 50031738707987)) (node (lf 123708011454609) (lf 16443482325) (lf 3260741) (lf 123708011454609)) (node (lf 35737416605713) (lf 139103322218709) (lf 1572928) (lf 35737416605713))) (node (node (lf 10671497359) (lf 68723839311931) (lf 1666395090623021106) (lf 10671497359)) (node (lf 8043618172539944263826) (lf 6241755149) (lf 3350935) (lf 8043618172539944263826)) (node (lf 1499303) (lf 1777753) (lf 3178845) (lf 1499303)) (node (lf 12953460881) (lf 1843297) (lf 105563719991326) (lf 12953460881))) (node (node (lf 10403111059) (lf 106115557073053) (lf 139104933028053) (lf 10403111059)) (node (lf 1288047087694594070) (lf 6510223437) (lf 3227941) (lf 1288047087694594070)) (node (lf 163830185680906) (lf 1794139) (lf 3391859) (lf 163830185680906)) (node (lf 4094107701) (lf 1990883) (lf 133053390143546) (lf 4094107701)))) (node (node (node (lf 11208417415) (lf 66524279136309) (lf 15906660523) (lf 11208417415)) (node (lf 118208171532423) (lf 1745101) (lf 1693419988130136120) (lf 118208171532423)) (node (lf 35736342732817) (lf 1089988771796639890) (lf 3506491) (lf 35736342732817)) (node (lf 12684992653) (lf 68725987057749) (lf 86871082516496) (lf 12684992653))) (node (node (lf 9887797121271134789642) (lf 1414162721943142426) (lf 15906709713) (lf 9887797121271134789642)) (node (lf 102815008792731) (lf 14564335817) (lf 139104597409980) (lf 102815008792731)) (node (lf 160532187676712) (lf 1540279456911474758) (lf 3457359) (lf 160532187676712)) (node (lf 11879686289) (lf 139103322218653) (lf 1982578) (lf 11879686289))) (node (node (lf 1187857) (lf 68723839311917) (lf 2007157) (lf 1187857)) (node (lf 1286173) (lf 14832771277) (lf 3383707) (lf 1286173)) (node (lf 3825541159) (lf 66526963769417) (lf 3408225) (lf 3825541159)) (node (lf 102816619602099) (lf 1585320401054597152) (lf 138549069316126) (lf 102816619602099))) (node (node (lf 14161240211) (lf 139100905906333) (lf 1135043461982863540) (lf 14161240211)) (node (lf 88521357615247) (lf 14027432081) (lf 3211559) (lf 88521357615247)) (node (lf 12550758539) (lf 1558295504352788506) (lf 3309941) (lf 12550758539)) (node (lf 12685090997) (lf 16577749159) (lf 123158187999296) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13a230ac2bf0541 0x185e29284e98b32 0x14ba30cc0b501ed 0x136c296452f89ba) (w 0x161a30dc4ef051e 0x187e294861d8b12 0x1582310c3f70801 0x161e2c386238b12)) (q (w 0xf7a312c49f07be 0x13a42ae4627823a 0x145e2cc85168c53 0x18ae10c81690429) (w 0x162a316c2d90c29 0x1374278462f89b6 0x18c60c081b289e3 0x3e2319c0930c31))) (q (q (w 0xd6c2dc4635816a 0x7b60f680088c6f 0x82231cc12f0219 0x804242463b8442) (w 0x5e00b80268c7b 0x10cc0d780350849 0x7ba31fc17b0382 0x145c292464183f2)) (q (w 0x95c14582390c87 0x10bc2234645823a 0xfb4196862c8c8f 0xf241c7838d07d6) (w 0x15642c185348c5b 0x100a1d2c3a50532 0x185c07d453582ae 0x14dc14c4559851a)))) (q (q (q (w 0x165c2af44d189a2 0x124c26345378b2a 0x192e02c80088c93 0x14b42b1c5650ac5) (w 0x14fa327c3dd0c9b 0xc041f7453f8ae6 0x194e13a81468ca3 0xf7226cc4d90a21)) (q (w 0x165c29345118c52 0x32400446558b2a 0x31c00440c5818a 0x16642a640c78186) (w 0x14622a6c55d0193 0x195e27585198b2e 0x31606380c50be5 0x2232cc0c90b25))) (q (q (w 0x2232dc0bb017a 0xedc150465d8632 0x67414a465f8776 0x6b2330c2790986) (w 0x1c06b466382ae 0x34400440d781b2 0x166428640d9819a 0x18be317849e8a1b)) (q (w 0x1492332c61f093d 0x136c28946678a1a 0x19ae2c485488cd3 0x19be1a1866d89da) (w 0x13b22a2c5990a89 0x18bc2a5467189b2 0x19ce0de82948c5f 0x55c10c467584f2))))) (q (q (q (q (w 0x19e61d982a08cef 0x165233dc5450ab9 0x136c27745958b2e 0x17fc110860e89b7) (w 0xea415044ef8bd2 0x19fe0de81468cfb 0x13ea340c5330531 0x131a26bc13f09ae)) (q (w 0x1ec1c644fb8922 0x1a1602c810a8d07 0x4fa33fc1c30cfd 0x193414644f589ea) (w 0x1a2606580088d0f 0x6040d6468b819e 0x1a3e0c084248d1b 0x108a348c1c90521))) (q (q (w 0x166429e469387ee 0x1a56180865e8a7b 0x101a34bc5970a9d 0x55c0d9469982ae) (w 0x95c12a85d28d37 0x1a7e30d80fa8d3b 0x1a8615f82c50899 0x173c308839d0c11)) (q (w 0x5040a282328d47 0x92c03e81f08d4b 0x16242bc46a7848e 0x16262cc85748af3) (w 0x166625986550515 0x1aa62bb85970a1d 0x22141c1ff0505 0x922355c09f0132)))) (q (q (q (w 0x51a356c1f903fe 0x190c11d46af8326 0x163c26446b18516 0x118e231849e8d67) (w 0x114a2bbc5970aed 0x235ac4df0aea 0x22264c4cb0992 0x1152265c09d012e)) (q (w 0x8842e046b788c2 0x1aee321823c8d73 0x14820f8c1fb03e1 0x118425944dd89ba) (w 0x1af628b85928a43 0x1afe01b80390851 0x112422582c10611 0xcc01a84288d83))) (q (q (w 0x5240ba81b2806b 0x1b160c081ae8d87 0x1302363c26b028d 0x12f2364c45f049e) (w 0x16c00446cb885e 0x19e61d886788d9b 0x1b3e135826f028d 0x1b4626182030979)) (q (w 0x1b4e0ca819b035d 0x130c25e82030901 0x1b5e0ed823a8dab 0x130a36cc411088d) (w 0xeac15046db866e 0x1b7612d85ca8757 0xd961b083650541 0x114236fc36d0541)))))) (q (q (q (q (q (w 0x120a26fc4df0aea 0x15d625384ad0402 0xa521d5c3a90755 0x14ca370c29703fe) (w 0x14ce14c80010d66 0xa54149816f0465 0x1b8e18082a08d67 0xfaa028c0510215)) (q (w 0xa7c1b983ef05be 0xcd425e46e58536 0x1a1e34383da8dcf 0x22374c33708b1) (w 0x12aa375c0310036 0xe32376c4a702e6 0x13aa377c39105b6 0x195c07c45978b2e))) (q (q (w 0x1bc612b81190476 0x1bce16482cb0a65 0x1bd616082b9080d 0x1bde105867101f5) (w 0x1792332c6650515 0xf441e985e7061a 0x1be60ea84488bcb 0x153a37dc40f0899)) (q (w 0x1224254454f8b2e 0x1b7e1b586de8b2f 0x91a371c2fd0dc5 0xf7a37ec1fd0406) (w 0xbec07c86ff8c52 0x2a407b47018096 0x166c08985ae8e07 0x1c1e05d80088e0b)))) (q (q (q (w 0x1c261bd854d07b5 0x152a385c0c10215 0x93c12546698cd2 0x1c3e338820a8e1b) (w 0xf6a388c22f028d 0x3da2a4c5490c46 0x19bc07b46238dfe 0x1bfe20984028cdf)) (q (w 0xbe41ef471382a2 0x14ee29d82988e2b 0x54e0a381530dfd 0x152a32ac6550969) (w 0x14c428a454b8aca 0x14c612d823a8a2b 0x18a61ee862901f1 0x3da1b3c36707d1))) (q (q (w 0x8ac0a346ff8126 0x14e42ad857e8e2f 0x85a234c29908d2 0x8410c457f82de) (w 0x5a425640218812 0x116a38cc4170806 0xaba38dc46f03c2 0xaba38ec2d10006)) (q (w 0x100438fc4030046 0x1c8e12081ee8e43 0xa62392c40f094d 0x7f424242998a72) (w 0x112a242c45908ba 0x15942a9453985fe 0x1c9e049820a8aa7 0xb421d8c3b10979))))) (q (q (q (q (w 0xee21184210076 0x1ca623883b70979 0xfba395c24f0521 0x22396c3ed0666) (w 0x103c223472f80f2 0x1cce02580f88e63 0x1a6200bc16b002d 0x1224392416b892a)) (q (w 0xd9e1e583668d33 0x238cc4890e31 0x135400044d389a6 0x1336266800089ab) (w 0x4fa000c4cf0001 0x13dc09f44cf89e6 0x4fe27c813e89e7 0x139a272c57309c9))) (q (q (w 0x163c27e44e78aca 0x13362c884cc89ef 0x227ac59109e9 0x160c27940018b06) (w 0x134e2ad84d289e7 0x141a14cc55b0531 0x148c28544f98a46 0x135629184d489fb)) (q (w 0x14c2283c11b0e01 0x954145450b815a 0x14c6172844a8a47 0x11722adc32f0dd1) (w 0x9222b2c45b0662 0x22c26a4573817e 0x135a2c1c0fb0122 0x11b434c458f84be)))) (q (q (q (w 0x1ba613b82948b23 0xc72380c6550519 0x187c25047258102 0x111c0da840b051e) (w 0x105c0a347358896 0x1ce600280da8e6f 0x113421581b50e01 0x1caa215c40f088e)) (q (w 0xdac2c847018436 0x1cae20981468b23 0x1c4232cc65906f5 0x19642594711845a) (w 0xa2a32cc25b015a 0xa94379473b8c2e 0x1bce2bb8450854b 0x131a39ec42f0075))) (q (q (w 0xa642b8473f892a 0x15b4206442d885a 0x14c086456d89ea 0x396072813880a7) (w 0xdea09cc39d0cb1 0xd522b8c0ab073a 0xb6c2104659803a 0xf041e182a08e83)) (q (w 0x1b9e19986e68783 0xd4c1a7807b0641 0x1d0e2088400869f 0x114a3a2c1d70529) (w 0xaac200474787ea 0xaf415c84468e93 0x112c16084488e97 0x12341fb84848e9b))))))) (q (q (q (q (q (q (w 0x1d3e1fb8420890b 0x114c22880730621 0x10c4166842080e7 0x12cc29b83da8ea3) (w 0x1d4e0fe81468a6f 0x100a3aac5010295 0x1d523abc409057a 0xb6c01d475589a6)) (q (w 0xd4a3a7c3f70e9e 0x92a3acc493055a 0x191a0f8c24d03e2 0xfb23adc2bf058a) (w 0x1234263475d8dc6 0x188624686208ebf 0xf2c3ae836107d5 0x124c155834e86c3))) (q (q (w 0x1044323434f853a 0x86c22f85968ec3 0x14bc2ca828b0966 0xbd41ee85670abe) (w 0x140c0bb442b8856 0x13ce0c384f30a07 0x7ca215c40f0855 0x7ce10c821703f2)) (q (w 0xa823b1c489098d 0xd8c15047658832 0x10543a4436386d2 0xaec39043698912) (w 0xcdc2ba47498802 0x1d9e20784890d32 0x185619982df0c29 0xa823b4c431088d)))) (q (q (q (w 0x95c145476b886a 0x1dbe12b828c8edb 0x130a3b8c2030905 0x12b23b9c43704fe) (w 0x8ae24484170456 0x11243bac16f0959 0x51a3bbc42f0836 0x5460a8877983be)) (q (w 0x10aa3b4c6e30ed1 0x684260442b84ae 0xa6c14f836e8ef7 0x1dfe21d84be8efb) (w 0x1c9622c872508b5 0xa821b4c3f706d1 0x13d428447818862 0xfcc26f41bb8376))) (q (q (w 0x14262c383da89bf 0x3ea3c1c2790ca5 0x11b422c47858126 0x1d6c37382a08f0f) (w 0x5bc2264789885e 0x1e3609482948f17 0x140a37cc4130df1 0xd6c1ef40018002)) (q (w 0xc8619683208a07 0x1e3e14f84390da9 0xcfa3c8c30d0681 0x1184332433f861a) (w 0x1e4e38882928ccb 0x197a3cac4790955 0xdb61f783ed06da 0x1c423cbc4730981))))) (q (q (q (q (w 0x8bc25647998876 0x1e7610082928f37 0x120a3cfc263028d 0x6041264483866a) (w 0x1e8e1fb84288f43 0x93232ac6550edd 0x9a40a347a5830a 0x2c426a47a784da)) (q (w 0x1aec3b747a9815e 0xee415046bb84ae 0x7ec12643b9877a 0x7240d6424d8496) (w 0x1eb61cd87088f57 0x11621fec3fd0359 0x6c2196c335065a 0x9dc0a347af80aa))) (q (q (w 0x604125427384e6 0x1ece1fb832c8f63 0x1ed61fd84450361 0x13023dbc1c1035d) (w 0x12343d947b983f6 0x1eee1cc83d88f67 0x1b7a3dec14f028d 0x100a3b4c36b0ed2)) (q (w 0x15341bc47bf829e 0xb74168454d87b6 0xdd23e0c4290846 0x1ba21b8c371053a) (w 0xb1415041cd839a 0x794237845a86eb 0x1f0e0a781ac8dd3 0x91a3cfc2650f3d)))) (q (q (q (w 0x112a03ec24b00fa 0x67c02147c58336 0x1712074c0e901d6 0x19e41c6419f8242) (w 0xa84199838c8f8f 0x1f2e0fd82848f93 0x4ea190c32106a5 0x7f40f7413b8392)) (q (w 0x51a3e6c45d08b2 0x5fc0f841998332 0x1bbe37787c883e3 0xa323e4c157042d) (w 0x4223e7c255023e 0x76c22a47d18132 0x1f4e0ed820888ab 0x1dc201ec0e70079))) (q (q (w 0xa2c2db40e78976 0x6c00e84088977 0xd4415586ee8ee3 0x1c052435586aa) (w 0x27439740a58006 0xc7a04ec2170426 0x1184306431f865e 0x1bbe3508780865f)) (q (w 0xdd632083750951 0xb6c0fd8723084d 0x109e21a84bd097e 0x130221ac387098d) (w 0x10a412084c70702 0x1c942548641086a 0x109c1508363058a 0x11ac22d84590102)))))) (q (q (q (q (q (w 0x12fa120c487065a 0x7e40a3843704de 0x90425586ed0c82 0x11ac22d84590102) (w 0xb742144241890e 0x24c1a042dd8846 0x109e1cc85c28703 0x12a221ac3a307b5)) (q (w 0xa8420e86a102de 0x10a4374817d028e 0x1c943a8838706ea 0x20419684c7068e) (w 0xd1e243845b08b2 0x5f41bac4330845 0x1bb40fc8147083b 0x116c04084ab0c82))) (q (q (w 0xd1e2438459068e 0x43221bc0930ded 0x158c2bd464180b6 0x6bc37581ac8dd3) (w 0x1c8e067824a8dd7 0x1e06125807d0dd5 0x159431e47d582f2 0x164366463d88b6)) (q (w 0x4e623081388d9b 0xaba284c509093d 0xfdc20447d78eae 0x1f6e1fb84028fb3) (w 0x6b23eec1ff048d 0x10223efc16f02d2 0x9bc35347e18546 0x120636d84808d4f)))) (q (q (q (w 0x92a36dc17b0365 0x1f72369c1790da6 0x120423f47dd83f2 0xe641cd85d288ff) (w 0x1f8e371844c8903 0x1f962fa839b0b91 0x131a3f3c42f0891 0x2ec3e847e9891e)) (q (w 0x27c02d810e8177 0x55410c47d187a6 0xe8c3064155892e 0x1e42240c4810b9a) (w 0xb8c02245498a92 0x1702171c06500d2 0x1f0231bc3d30c6e 0x1f7c0a347eb8302))) (q (q (w 0x98e13282630fdb 0xa5a132c4810d45 0x5640d846a3845e 0x6c23f8c7710fdf) (w 0x1cbc3f9c019003e 0x131410b82130feb 0x71c0e081468fef 0x197c33c83c68ff3)) (q (w 0x1fee19b83c105be 0x923fec17b06e9 0xc22005c2b70016 0x10bc3684025853e) (w 0x12fc3fd84c2856f 0x1ffe20784488ff7 0xa82400c42f097d 0x9f42604803860a))))) (q (q (q (q (w 0xb1415d8620900b 0x100e20b84028577 0x201e15780050639 0x202621884110541) (w 0x16f2405c3cd0b61 0x16e4406c5c106b6 0x20460fe8212901f 0xa4204dc09b0011)) (q (w 0x6b2409c1bd04f2 0x1bba019c1b10066 0x1bbe25684a9066a 0x20560b8816d0361) (w 0x203a40bc48708b9 0x18b240cc357095a 0x11f4150462d875e 0x206e14084c288fb))) (q (q (w 0x2a073c33701cd 0x11c41d8400b82c2 0xec61e8870a82c3 0x552385c17b0f6d) (w 0x1c0f840a18142 0x7c61e7835482ab 0x16621aac0190cb1 0x1184317465984c2)) (q (w 0xfdc38f462f867e 0x51a38fc621091a 0xc39c47b7902a 0x207635282908e73) (w 0x167240fc2fb0b59 0xa6c00b482185f6 0x209616c82d09047 0x86238bc2270e2d)))) (q (q (q (w 0x1baa04bc09703d6 0x132c10c4037806e 0x209e10184a883d7 0x85231cc0570c71) (w 0x20a624584a903fa 0x10223e4c4950f91 0xadc30147d78fae 0x20b60bd81ac9057)) (q (w 0x172417c24f0d21 0x1dc12448318062 0x20d620f84489067 0x1dfa41bc43b0985) (w 0xd9241cc43b08fe 0x6043c04365877a 0x20ee0e581ae877b 0x12fa02ac0550365))) (q (q (w 0x28404d447f88fe 0xb0415f84ac8137 0xafe0ab82128143 0x125410a8151042d) (w 0xb060e187c282a3 0x12b2069c0d30dd5 0x122420b85970906 0x604160422f845e)) (q (w 0x20f60ed820a8907 0x17323eec7dd0fd9 0x3e431a87ed8152 0x20fe3c186908c6b) (w 0x1f9a420c57909d9 0x20fe41f81d50836 0x20fa3f6c0b50fd9 0x1c4441f47998f32)))))))) (q (q (q (q (q (q (q (w 0x5240ba81ac9087 0x1124252877e908b 0x210c13c81cf107e 0x24c2dc44a58f32) (w 0x1e6610081468eff 0x10a090c1210b35 0x10e07880eb005e 0x20fe05680b50b89)) (q (w 0x16ca421c0ab0b91 0x6408448478efe 0x8ec01681769093 0x105c3cd484b8472) (w 0x213626282be8f37 0x160222ac30d08a9 0x7d40ee846709fa 0x119e02b883a83bb))) (q (q (w 0x163a27ec39f0531 0xe7c29d458184ba 0xb3c214458f8742 0x1c561af87149077) (w 0x52a27ec3a109f9 0x87c26b484f8026 0x15c085421f8446 0x88e37484528217)) (q (w 0x163a26bc7710fad 0x2f402846e989aa 0x214605884c880a3 0x100a2cbc40f0b2d) (w 0x112a201c3f7029e 0xc4422b48539012 0x11742b2831c8623 0x5de27c817690ab)))) (q (q (q (w 0x132227cc65701f9 0xac42994857811e 0xac195806b001a 0xf6c1ee84b305a6) (w 0x38c07080f901ee 0x139c26d85630b26 0xe8c11d851f0a2e 0x1a42006c25b0152)) (q (w 0x1f9a015c1fb03f2 0x13dc267406b8826 0x38e1e4838c81c3 0xac63ae836b07d5) (w 0x36e03b80a501b5 0xb4e29285170dad 0x1b5a195c1730fcd 0xa821b5c56709ba))) (q (q (w 0x139e22586a105ca 0x215a27bc0af10a1 0xd7c1ec45338112 0x51c11682928d23) (w 0x1a94141427384e6 0x9061fb82408507 0x4fc1fa846508a5 0x2040f7413f8ad2)) (q (w 0x7be217844a8103 0xc1c1f64465860e 0x197c1f5475d825e 0x215e1fb87d690a3) (w 0x109238dc48b0e35 0x1d9242cc193033a 0x10f6225844d087a 0x10f417fc2ff1005))))) (q (q (q (q (w 0x15be27e856e887b 0x1f2410980330fe9 0x7fc25f476582ae 0xcae0e3832a8feb) (w 0x51c3fac2010fe9 0x1fde01987f69007 0x216e225874d0ff5 0x113242ec3050db1)) (q (w 0x1c4a182c411060a 0x7fc1094713892a 0x139c1f7485f83f6 0x1cc2273c3ed0e5a) (w 0x1bbc224472d8dc6 0x218623085d28ddf 0x182a431c2210b8d 0xf72432c6130732))) (q (q (w 0x1c3c37f486785f6 0x60402a470f8126 0x6840cd87fe80ab 0xf6c1ad85aa90d3) (w 0x2084281486790ce 0x207c281486b8ba2 0x219c43583a30c26 0xccc162836e90cf)) (q (w 0x16ca162c4ab0952 0x1ae42db43338d72 0x211e42385b08d73 0x5340d8433b8676) (w 0xbd40f7486b838a 0x20de137883690db 0x21be2d582210b41 0x179a438c40f0959)))) (q (q (q (w 0x3b2302c6050126 0x1406a40418082 0x16042c740d58006 0xc00280dc81db) (w 0x21ce05a85e08b03 0x163a020c27f0081 0x131426b48758f52 0x17541e885e689af)) (q (w 0x11fc0fe84be90ef 0x1a4617c869090f3 0x174229cc4310a71 0xc3422b486390c6) (w 0x20422d487b83b6 0x134a040c4c508b2 0x68421140b98172 0x2de05b80b890fb))) (q (q (w 0x172a05cc1490fc1 0x10e439847e1822e 0x22060d0844890ff 0x20e2357c1710d5d) (w 0x46c2ce488384f2 0x80c22d4885822e 0x167a22dc4c503f6 0x173a0cfc885033e)) (q (w 0xb14260459f8226 0x221608e85b6858b 0x16ba443c11d0b61 0x1be2444c5b1022e) (w 0xbec2cd488b885e 0x4842d7488d87ba 0x109e213888c8243 0x74e0e981330d45)))))) (q (q (q (q (q (w 0x223e2cd811b0b61 0x1862441c1451105 0x16ea448c7910cda 0x2d43064427884e) (w 0x4cc0e648938bf6 0x1f963f285f2839b 0x225638186190b99 0x73e0e788810529)) (q (w 0x19403382c3004d 0x1962ae8426804f 0x1e6a033c2770ce5 0x81c19d42778912) (w 0xcee1e6875c8587 0x220a201c4890805 0x49c0284673894a 0x1d76113882880a3))) (q (q (w 0x8ba03cc0791065 0x51441c422f8286 0x7c624981f08f37 0x1162006c1170019) (w 0x18e208bc3f7091a 0x125429a4639879a 0x1d9624a87648a6b 0x920e8c1d10879)) (q (w 0x741904025853a 0x2b43d6432186aa 0x10f60c6823886ab 0xe762f9839d0b91) (w 0xfb2382c7050b61 0xd6c2fa4829875a 0x167c2ed45f18be2 0x51a0cfc19f0b52)))) (q (q (q (w 0x20ce0e4859f8dc2 0x181e308835b0c0d 0x8ea41cc39907b5 0x8e2440c25b0152) (w 0x17e244bc24f02ea 0x1fb42ec45f18be2 0x65c01345d9907e 0x221c2eb4197835e)) (q (w 0xe6c2a44885910a 0x1f863f085d68a93 0x171241dc1831075 0x4763f08123023a) (w 0x51a2e2c3b50ba1 0x118429b46d38da6 0x1ee60fe87b88a6f 0x14da032c4e900c9))) (q (q (w 0x4942cd47e184b6 0xc8600283209133 0x14a08fc11f0b35 0x47c2d74053813e) (w 0x9842308598823f 0x1a7634e85b484c3 0xa0e14b82830529 0xdea2f1c6b90bc5)) (q (w 0x12c2d6489b816a 0x223e44785bc913b 0x1dba442c8850b79 0xa741e2489f8a5e) (w 0x11bc34c43c58536 0x226644c85bc9143 0x1cca0eac1d50d45 0x14c2351c2fb0a22))))) (q (q (q (q (w 0xb6e16d885905be 0x166a16fc1d70dc1 0xc0c1f745318232 0xfbe08a85ae8607) (w 0x17fc2e781150bb5 0x72c0d8411d823a 0xc160e583048e67 0x16f242cc3d30b61)) (q (w 0x10bc3a648a38796 0x229e44c85b6914b 0x16c2181c1370605 0x1eba1f7c5b707de) (w 0xf2c32447af82b2 0xab40ac84089153 0x6d41278780855b 0xd3a455c28f0516))) (q (q (w 0x14821a7c3b906ca 0x18a235ec23b0d7a 0xf72177c2ef05ce 0x13c42ae80f905d6) (w 0xbbc1be85550192 0x125c04d821885df 0x86c0ec86b08137 0x125e0ab87c90432)) (q (w 0x84400480190365 0x22840a341e983d2 0x1ac633683448c53 0x22b617e843f0075) (w 0x22be1a2830d0b75 0x210e07b86191085 0x13aa458c04b01f5 0x6419046f38de6)))) (q (q (q (w 0xd3e1d7834e8643 0x21fa459c2010461 0x185c07c487f85fa 0xf723e7c0a90f9e) (w 0x3ba45ac2f7072e 0x2a407c40ef8346 0x89c40885968347 0xc00380a29023)) (q (w 0x28e21d87c48007 0x1bea3e2c4770d31 0x1ffa45bc731033a 0x33c3d248b98866) (w 0x22ee17084248f4b 0x102201bc007006d 0x82204c157092a 0x3f2010c4c502b6))) (q (q (w 0x2e41a248bd8d62 0x131426c866b041a 0x12b4050836e8173 0x131420d844902de) (w 0x19a633483428143 0x130245fc30d06fd 0x11e425588c183fe 0xf8c3ba44ab898a)) (q (w 0x131420d84470892 0x230e2a7837e8eeb 0x51a368c6d1028d 0x1a2c125470b8e16) (w 0xd063368340918b 0x8f2336c00701d1 0x178a0c8c191031a 0xeec3c745e38666))))))) (q (q (q (q (q (q (w 0xefc09583ea8777 0x21463288850918f 0xf9e32f83e70ec1 0x1cb2464c4890eed) (w 0x195c11e472d8f8a 0x17d429185ce847b 0x210c2f947c58bfe 0x10bc3fd4843912a)) (q (w 0x108416c803a8ff7 0x1f560e087d4912b 0x100639082b90801 0x16ea465c67f0361) (w 0x4d433048cd8792 0x83c25643bf877e 0x83e26284150eae 0xa5a330c17b10f9))) (q (q (w 0x6040e4878104c6 0x11141fd81ac84c7 0x1e06209844c888b 0xaba0ffc1ff104d) (w 0x22cc256401d803a 0xe2418e4827894e 0x92422e856500fe 0x22aa0f2c1e508b6)) (q (w 0xe6c1be43898302 0x9ac37e84be90fb 0xedc20887e29157 0x5942b643b78cbe) (w 0x101415c801c8adb 0x104c0a787810362 0x11fc30a88c8803b 0x191c0a1842f0986)))) (q (q (q (w 0x1a9440946158826 0x1bac065805c8d4b 0x115201bc1af006e 0x24c1c0883d0936) (w 0x15e433585550a2a 0x21f21c0c30d0aa2 0x10bc36a4555815a 0x21f61fb87c09027)) (q (w 0x7a233bc4950ced 0xc610881b30062 0x7a62fc82210bdd 0x1f0a108c48910e1) (w 0x12343ed4871838e 0x220405484f88fb7 0x20f4333876c89f3 0xd1419283128ccf))) (q (q (w 0xbc41a143138686 0x7bc0b88646864b 0x6bc0b386308c8f 0x8842f348b38302) (w 0x15ce1388572919f 0x114a0c2c1850e45 0xb6445d47238af2 0x53411487f685b3)) (q (w 0x1f220a6c1470386 0xac4264229810e 0x20b20a6c14d044a 0x5360a681bd02ae) (w 0x223a0dec35b0869 0x1b6a112c11105be 0xb7e0ab87d70ee2 0xcd435086e306dd))))) (q (q (q (q (w 0xcd62cb82110df6 0x104c3e1841f0809 0x51a1b7c6f9029e 0x149425d440590d2) (w 0x51435344bb89d2 0x1a9e0ac87568d43 0x1f1a36dc35b07b5 0x43a18ac29d062a)) (q (w 0x804359407980f2 0xab624982ac8d67 0x1e3a15fc495057d 0xf4c32443b38766) (w 0x1f5e1e488288f8f 0x792245c48b1021 0x46c35141e5898a 0x45608a87ce8d47))) (q (q (w 0xb7a018c2430061 0x1dd40504243892a 0x760e3801c8143 0x231a0cbc141032d) (w 0xf3c18a42df879a 0x65e0df8196862b 0x1bba0dfc495092d 0x2b42e74497881e)) (q (w 0x5360a6873e8ddf 0xbf63eb82fd0f11 0x1e5a3bac1350b5d 0x12c2cd479784ea) (w 0x1f5e0d185b48f9f 0x17222efc89d0bbd 0xe4c1d1838f018a 0x72424b40c586ee)))) (q (q (q (w 0x1fde0a685b6892f 0xb72408c8890b79 0x100c150814702f6 0x11b4237836907ee) (w 0x100e3dc814686d3 0x240c188090d25 0xc5c15687b98c42 0x45c1fb831b069a)) (q (w 0xc6c1a687b89013 0xab423a8473090a 0x104c3df42ad87ee 0xfdc18dc7fd028e) (w 0xfdc156831a869b 0x2022156c48f1012 0x2094212436986d2 0x5ec31f81c10896))) (q (q (w 0xda4156448f8866 0xdec2a780f8855b 0x112c357844686d3 0xdee16e8431112a) (w 0x37406b802f01e1 0x35e3bd84bc805f 0x3763f6823d0c69 0x15fa078c17b10f9)) (q (w 0x1c02e423d82ce 0x7a42f0405d800a 0x153e1bd873c83d3 0x1db22bfc1cd111d) (w 0x5c422346358442 0x11cc40241718896 0xbe01780ea888f 0xc7e1c7831f0721)))))) (q (q (q (q (q (w 0x10a21c8c2570ca9 0x180a0ccc4210332 0x10861c983990d96 0xfcc22b81d90ced) (w 0x11ce36f84ac8853 0x18fe1fb87190331 0x11be237871b068d 0xf6c1ef82f90b1d)) (q (w 0x8e401684f28b1f 0xb541d244f38476 0xe960a685b285ab 0x2ae055883f0b91) (w 0x17dc025830d06d1 0x2ac2f943698b46 0x1d8432f40ab8fda 0x10ec36c45f787c2))) (q (q (w 0xadc217881a8cab 0x1abe1e485f7091e 0x20720b8c6e302e1 0x17dc261814d033a) (w 0xf940b9844c833b 0x6740a382950522 0x17dc357879708d6 0x1e5c0ce81470386)) (q (w 0x676357846b0bee 0x9e425c8171028d 0x1abc3cb8471033a 0xfdc04041718bee) (w 0x1abc3cb8171029a 0x1c0436b40818bee 0x13642758519107a 0x1194382417189da)))) (q (q (q (w 0x16cc2df81711086 0xf24040880b0156 0xf2c1e6814d108e 0x1abc0e185b50d5e) (w 0x1b5c36484548103 0x130a0cec5770a32 0x2042fb8783085e 0x1dc07540818d5e)) (q (w 0x8041028215005e 0x51c201827d0982 0x1042c08196805f 0x11c2cd886b005e) (w 0x186407e81110232 0x5342db85bb016a 0x1061768344805f 0x13b434b866b06fe))) (q (q (w 0x2d4186802f09d6 0x13142dd85b30b7e 0xf2404083cd0bee 0x153a017c3cb0b72) (w 0x3ae2bd82b70852 0xc9c0e1c2ed067d 0xb2c2648557074e 0x154c1bf889b0592)) (q (w 0x2d418680eb0a96 0x24404585bb0b7e 0x12bc0178087108e 0x37c1e685f707ae) (w 0xf2c2dc83c90102 0x18aa017c3cd0b62 0x1b8c323408b898a 0x2462fb86cb08e2))))) (q (q (q (q (w 0x111c0488773028d 0xbe04085f7005e 0x37e04085f70ee5 0x111c06f8091028d) (w 0x143a048c0810bee 0x16fc05a883d033a 0x24435c85f70b76 0xbc1e585b90586)) (q (w 0xf342d883cd0792 0xa4c35984c08123 0x17dc048827b026a 0x24601782070102) (w 0xefc13d81350f25 0x81c195823081bf 0x24423b876a81d7 0x11ca0cec5f70986))) (q (q (w 0x3ac0ce829b0832 0x20406f802f098a 0x1cb20cec09108f2 0x67425c887f0dbe) (w 0x3ac2cb419d8122 0x17dc0ce84c104fa 0xbc040809101be 0x4642d3402f8b6a)) (q (w 0x21cc2f340818bfa 0x37e0e3806a8123 0x17dc06f82b7028d 0xbe2fb802f106e) (w 0x189a075c2011181 0x13b4335834305d2 0x108a08cc4e90aba 0x676224844b088a)))) (q (q (q (w 0x8163ff82e10df5 0x176c2ff81150be9 0x1d441bd42158b9e 0x16f409185b68587) (w 0xecc3c442c98b5e 0xdee24687d8868b 0xdfe21787410e79 0x1ec40c088710f4d)) (q (w 0xefe29885b6874f 0x100e18683811135 0xa82222c46108a9 0x1fba15dc7b30576) (w 0x21241d8444780b6 0x20aa1d8c0c107a2 0xcba232c3930732 0xcbe22b8453061a))) (q (q (w 0x1862238c3bf0b61 0x1ec2239c76d0c2e 0x109225cc7a10f96 0x162435b44258866) (w 0xcf63338525067a 0x1db2264c2ad0fd1 0x4d41b045318c9a 0x106c3c584ac8aaf)) (q (w 0x4be097810a8af7 0x2ea2c0c1e110a9 0x4a439c40bb87a6 0xf4c04f810d021e) (w 0x43e09480ba813f 0x3ec07b804909ed 0xe4c15b88648093 0x14405d800889ef))))))))) (q (q (q (q (q (q (q (q (w 0x2f4342405180a6 0x6c4399813a80a7 0x7c00c86308177 0x1cc40d282d8803f) (w 0x131a05ec431040a 0x68a09dc7fd07fe 0x1bf216cc8810cae 0x22943fd44318302)) (q (w 0x21c420988348bb7 0x103c20045f7803a 0x71c2fb4617916e 0x189e0fc86768bef) (w 0x722edc5db03dd 0x1e9c1de462b883e 0x1560ac80548c8f 0x108a32bc19b0fb9))) (q (q (w 0xc4a1fdc44907f6 0x195c12343138a86 0x195e0ab81ad057e 0xafc3b281e10ff1) (w 0x1abe05685ca8cef 0x1ace2d78135052d 0x16fa35cc0df028d 0x1b9c1b946938d26)) (q (w 0x8e21b9c42f0eb6 0x145426e87d3108a 0x72c3f946c983b6 0x15c08680770012) (w 0xea03bc0530216 0x1c82085c43f0f6a 0x1a4085c10b106a 0x72c3998539002e)))) (q (q (q (w 0xf4c02b830508ce 0x5e03b84c507a2 0x1a61ab88271019 0x41a03bc37b0b7d) (w 0xe5c34041078cb6 0x5c164410d872a 0x22642de8887050e 0x73413942878222)) (q (w 0x7241de41cd83a6 0x12c2d041d384ce 0x9ce02585aa84cf 0xbf601782fd10a1) (w 0x16e21bdc75f0b7d 0x11742df443f9152 0x5c60b880f688bb 0x10fa29cc8170b7d))) (q (q (w 0x1d3c2df443f8e1e 0x21ec42080fc8b43 0x1a1232dc093016a 0x22cc369468581a2) (w 0xce2369c181049a 0x20c12686fd00fe 0x18a645b86288107 0x13c42a283250f09)) (q (w 0x1b7e04985670aba 0x20540a381e10041 0x14d4121885709ae 0xfdc15684c502ae) (w 0xa7c220803a8043 0x5643e687db063a 0xab426280050fe2 0x11040d7424387ee))))) (q (q (q (q (w 0xa7c0c180350076 0x7f40f387250012 0xab426283f7069a 0x1c940fe831a806b) (w 0xfdc01a871f053a 0x214a0fec2ad098a 0x21f40d287e3115a 0x7f42b28855000e)) (q (w 0xab4262824310ae 0x1caa0fec3f70792 0xfdc15681e5083a 0x10040b387808487) (w 0x107412181470fb6 0xab426281fd03ca 0x16da010c02107ee 0x7344474167850e))) (q (q (w 0x7361eb81111112 0x123a01cc0391049 0x17dc0a341e58792 0x7961e581e503fb) (w 0x5be0b4816f0d19 0xf8c0f282010d31 0x90c1f182108487 0x100617688bc8487)) (q (w 0xce4191807f0cd9 0x51404280430406 0xf240f28043853e 0x1b8c1f283e307c2) (w 0x100445f40858796 0x16741c080930096 0xc3405a81390b8e 0x24c0ed84f883cb)))) (q (q (q (w 0x7942f585d104e6 0x16e412185bf010a 0x1c7a042c80b0796 0x2120f2c3f7115a) (w 0x13e42e640858042 0x51c2df804303b6 0x12c24785f703ca 0x2142d385e70c0a)) (q (w 0xf8c1f083cb0792 0x202c371829d07ca 0x196c1f980b8810b 0x16fc276830d03b6) (w 0x794049804b01fa 0x17b42d6860d1126 0x16e401783c9010a 0x202c371829d0796))) (q (q (w 0xe740898368810b 0x51c02180ab0b92 0x168c24785f703ca 0xf841e685fb0be6) (w 0xf2c2dc83e507c6 0x1b8c14e83c9005e 0x10445f40b99016 0x13ac27686970cd6)) (q (w 0xfbc0df80871086 0x17dc12b81470086 0xf941f183e10fee 0x202c05a8085029a) (w 0x16e42df830d0172 0xf24371848f0796 0x6b2020c021079a 0x37408a8175036a)))))) (q (q (q (q (q (w 0x7940a380430b9a 0x123c12b81570bee 0x169c2fe80810096 0xf8c1f083cb0082) (w 0x1b8c14e83c907ca 0x2e4042814d1016 0x1a3a020c02f0b86 0x93437584430072)) (q (w 0xf8c1f083c90106 0x1b8c24781fd0302 0xc1c02083cb0792 0x121423a81168073) (w 0x76c10e84f28083 0x704416404382c6 0xbec28888b08103 0x2161fb846e8107))) (q (q (w 0x16fa05cc4910b7d 0x7842df40dd890e 0x44e0f385be81fb 0x16fa08bc4590b7d) (w 0x7b42df41e187ee 0x79e23585be83cb 0x16fa0f6c3170b7d 0x11b42df4203891a)) (q (w 0xc5e22785748487 0x16fa191c4fb0b7d 0x12142df43398e52 0xe0622786d486d3) (w 0x16fa1cec5910b7d 0x156c2df43e18c42 0xf962b285be87c7 0x1d9a0b0c1610b7d)))) (q (q (q (w 0x1c942df43f7889e 0x1076227878e8803 0x7ca196c32d0b7d 0xd1c2df41f3889e) (w 0x5562278154868f 0x16fa073c44f01cd 0x1c7c2df44438c7a 0x11ae227879a88b3)) (q (w 0x8ba236c44f08fd 0x21542df422f889e 0x90612085be88df 0x16fa23ac7a30b7d) (w 0x113c43c445b88b6 0x1216227888288ff 0xeca243c44f0ce5 0x113c19043b3889e))) (q (q (w 0x123645085be8643 0x204a1ddc44f0775 0x113c30a4491889e 0x13e622786a089e7) (w 0xc7a27dc7870b7d 0x3c42df431f889e 0x144631f85be81e3 0x16fa1a6c34d0b7d)) (q (w 0x13242df42ad855a 0x14d62c085be8993 0xd1215dc2bb0b7d 0x25c2df4345889e) (w 0xd3e227834e812f 0x16fa227c6770b7d 0xd42df455b8c52 0x8601085be806b))))) (q (q (q (q (w 0x16fa020c0410b7d 0x21bc2d24085810a 0x8043a982128acb 0x50e0a28143098a) (w 0x158c11c88670be9 0xa2c292852d0a2e 0xa6c1e280e90d3a 0x40c2dc82af1132)) (q (w 0x5d402e87c7079a 0x3a6094805280bb 0x9821e2c1c90d89 0xc640f842618442) (w 0xf41c741f1819a 0x143441e403d859e 0x60c34d43198a4a 0x10e423e405980b2))) (q (q (w 0x1a6221cc4c30982 0x86c417447d86c6 0x15d633d833e8983 0x16061cd835b0db6) (w 0x118429082d50961 0x71402b81b085ab 0x7043a641c5829e 0x1a4a2c8c6790876)) (q (w 0x1644261859d832a 0xf6c2de45a58876 0x181643484c28b7f 0x12ea2c8c43b0b22) (w 0x6540ce44bb8bc6 0x1644235819b0876 0x9bc236419d8b4a 0xfe42634145828a)))) (q (q (q (w 0x66c0ca87e70846 0xb221fcc43b08d6 0xfe4017846b04fe 0x216a1fcc1110cea) (w 0x112a2c8c43b0382 0x10ec19c844b8dc6 0x9fc13c819b0592 0x17d213cc3f90b22)) (q (w 0x48e2f785c90246 0x444158869506d9 0x9e425281668563 0xb2401782b08593) (w 0x7043ff427984f2 0x1d2c3a142b18876 0x9fe13f85908593 0xdb610384a50d49))) (q (q (w 0x17d21fcc6af0bf9 0x12f41c983b707ba 0x18742b1849d08be 0x17bc14585290a5a) (w 0x112420585f903d2 0xf7437786088817 0x14b428b85630dae 0x2b41b544a58a4a)) (q (w 0x1f142fe85cb07ba 0x182a1b5c4a50516 0xfe44318221015a 0xf742b384dd0dae) (w 0xedc103836b09de 0x28c17a840b0726 0x514235824f0336 0xdb40ce827f0562))))))) (q (q (q (q (q (q (w 0xdae103843b04f2 0xede24e861f0515 0x65401783fd098d 0xac4235819b0892) (w 0xfcc39143f98876 0x176436b873d0a36 0x76c0ca802508ce 0x66c05182f50816)) (q (w 0xdb40a2846b049e 0x107421d838104f2 0x81c0ce827f0562 0xfe41b580d708be) (w 0x51611083b68147 0x28c21d859d10b5 0xcdc16d83c6832b 0x66c261819d097e))) (q (q (w 0x65613f843b032a 0x1b8c0ca86550cbd 0x28c0ca843b0672 0x130c0cd844a84f3) (w 0x65421d833904f2 0x7242ed41958146 0x82c427820884f3 0x1461e980508413)) (q (w 0xa8213fc34101f5 0x80c21781610592 0x31a0b0c1e10ea2 0x72c10240c780aa) (w 0x8b424484968563 0x121c3de88ca8593 0x9d413c42db8206 0x219c2de42db85b6)))) (q (q (q (w 0x1c0411c43378ac6 0xcdc289851f0fa6 0xcde2dc85b503b6 0x17942f483550b8d) (w 0xcdc2f0833990ee 0x2ec0d7814902ea 0x5341e680f30392 0x4b4094811107a6)) (q (w 0xb6c08183c50206 0x51c0bd81ae8177 0xb2411783378cfe 0x2ee16d81030176) (w 0x203c13b82c9066d 0x40c1e980bb06ae 0x120c11940bb879a 0x72414b86e10506))) (q (q (w 0x167a13bc0bb029a 0x9dc11781c9091e 0x16f2117c3d10176 0xf4c2fb4277879a) (w 0x2ec11780671066 0x9ec0e4878c80cf 0xc344078708845f 0x8b41cd80ad0242)) (q (w 0x16f42dd85b50e8a 0x51c13a82930b5e 0xf3411784871116 0x74c05d85b907a2) (w 0xf62033c3d300ce 0x19ac2ae833f05d2 0x1eea056c5510192 0xde417382ed0aea))))) (q (q (q (q (w 0x7f2056c30d015a 0x10ac40740bb891e 0x16f42dd8399015a 0xf340b385b70b86) (w 0xf4c2dc806707a2 0xcac40141218b6a 0x176a0e9c48f085e 0xf440e941fd880a)) (q (w 0x20b40a341218242 0x6043e141d382ae 0xe4c0758264845f 0xd5c34c880e81d7) (w 0x29c05f80eb0e12 0xf341e982010d5a 0x209421240bf87a2 0x22dc434818502fa))) (q (q (w 0x51c11a80eb87a2 0x16e418680bf02de 0x4840b385bd0b76 0x19c1e883cd07a6) (w 0x170c2408536817f 0x1f54127826f04da 0x59c075880f0b82 0xf441e685bd00ce)) (q (w 0xe6405640eb87a6 0xd5c108880e815b 0x16ec2de85c3015a 0x1e5439b41218b72) (w 0x9b61ab881902fb 0x5f6262817d0959 0xb1423c84f3028d 0x1eb42d7426f898a)))) (q (q (q (w 0x9261248573014e 0x203c124842f08fd 0x16ec18685bd04de 0x59c09080eb0b72) (w 0xf4c1e680bf00ce 0x178c231424987a2 0xaa40a8861d054a 0x1604043806d0ac2)) (q (w 0x152438483db0a9a 0xc340b3880f0b82 0x5462de839b0b72 0x1d242ae845f09bd) (w 0x5f420b83db0952 0x51c1cd815104da 0x924138826b0b5e 0x16e418680eb0242))) (q (q (w 0x13140b385bd0b76 0x19c1e883cd07a6 0x15140e140eb817e 0xc341ed854d0aba) (w 0x33e06781548243 0x17d409187e50241 0x16c0ac81b28243 0xc341aa85ae8247)) (q (w 0x16e445385bd0b76 0x94464831682a3 0x203c20786fb00d2 0x5442da40698b72) (w 0xf4c07584c500d2 0x5461e6806707a2 0x89c01281fd062d 0x8ac108840f0df6)))))) (q (q (q (q (q (w 0xcc0fc81ea82fb 0x70e26281570eca 0x5ac140846d00b9 0x5cc0b781d900ea) (w 0x51c0458009083e 0x16c08284d70386 0x6c4416821b0996 0x55c3b286630066)) (q (w 0x19c3fb83d307a2 0x544262817d02a2 0x70c0e94033879a 0x176a02ec3d30bee) (w 0x170c051814704fa 0x16ec2d980ad0bee 0xf4426280690b72 0x1741e98033079a))) (q (q (w 0xce1e685bd00ce 0xcc1b880bf0669 0x1a62019c3cd07a6 0x71c0e082110f32) (w 0xf341ab880f00bb 0x169a034c03307a6 0xf7c17d82e9067e 0x149429685450ac6)) (q (w 0x2b42e1408b851e 0x165c2dd814708f2 0x16dc045821b0bc6 0x272045c8a70b7a) (w 0x2fc262815700b2 0x19c1e8808b00b3 0x71c03481b5079a 0xf4c2dc80330382)))) (q (q (q (w 0x41a034c1cb0067 0x16fa045c057024e 0x4842f9409d8ac6 0xf7c43682648147) (w 0x144c2b1809d0b7a 0x203c2f180a30fa6 0x1bea04ec1670b72 0x6bc26282b10216)) (q (w 0xce405140bf860a 0xf44079880f013a 0x15c0d881490b72 0x1ebc04583cd02ce) (w 0x19c1e9803300d2 0xf4403480bf01d6 0x19e019805707a6 0x9c17188230089))) (q (q (w 0x72c3d781b1032e 0x40401981c500ae 0x9e1e98067014a 0x9c0338101002d) (w 0x219430740178066 0x5e02c8016804f 0x48c00440338e7e 0x1f40d58078808b)) (q (w 0x2436380598196 0x5c0a78159019e 0x71c36740678066 0x48c004818100fa) (w 0xcc067868d0302 0x884145403380ce 0x11602c804480cf 0x72414a80ff0f61))))) (q (q (q (q (w 0x164241879e80b3 0x16c4624059878a 0xa12034c68d034e 0xcc345824d074e) (w 0x604034805b00b2 0x9140f186cc80d3 0x1e60d5805b0d16 0x1e43d380370971)) (q (w 0x53c0d581a9028e 0xcc02d805700d2 0x48c344403780b2 0x7ec0c087a50972) (w 0x22cc0a3405784d2 0x614022405780ae 0x5c02b81810c62 0xce0198059006e))) (q (q (w 0x180a01bc2fb07bd 0xa3a022c69d0dba 0x2d446140578c9a 0x1a742f740598c32) (w 0x20d43df4045808a 0x16e26284130f86 0x72424b88b90e21 0x6d412785da80d3)) (q (w 0x1e6110828f00ce 0x6c203ec02f06f5 0x56403b408b838e 0x28e01083e8813b) (w 0x80c0f0803508dd 0x44c1f28852806b 0x3c43e08147034a 0xdec01c8035000e)))) (q (q (q (w 0x5b40f082030992 0xd604e807707c2 0x1de01784b707d1 0x1dc1b487190ab5) (w 0xb442008007063a 0x80c15082b90556 0xb7415d84750d26 0xe7403bc03503c2)) (q (w 0x11d40f6871c813b 0x1dc14e803505ba 0x132415740a583c2 0xa7401a837502a6) (w 0x1040f0820300ee 0x131a020c09d014a 0x1061018041005e 0x116203bc349100d))) (q (q (w 0x45c1b483670946 0xd40f0820300ee 0xa6c03bc0a300fa 0x78444a803b0b42) (w 0x1f414f803a80fb 0x11040d8403b83c2 0xabc22c87710046 0xa7401a83e9055a)) (q (w 0x78419683e30076 0xe426340238406 0x1da011c2030046 0xec15082e505c2) (w 0x6943f1403b8046 0x7841018757057a 0xec0118041006a 0x1c426a83128047)))))))) (q (q (q (q (q (q (q (w 0x24c178804d009e 0x16c437f87850e4e 0x1bc1ac81dc806b 0x10d41d186590e06) (w 0x17842f485c7001a 0x158c2d880350bda 0x14b4274850d0a8a 0x16dc1f7828b0a4a)) (q (w 0x3e2006c5b9008a 0x22a01ac04d0166 0x49c028403b829e 0x14615683d48083) (w 0x3e2037c73b01ed 0xc438640718c36 0x14941098217051a 0x3e403884e90436))) (q (q (w 0x18c40d68047036a 0x12540ab87f70302 0x1de05a85ba8063 0x1d2438c407d82e2) (w 0x106c15684c503c2 0x8c3be82ba8117 0xb84050409d855a 0x1bd2050c4c50af6)) (q (w 0x28425682a102d2 0x90c156841b0af6 0x27604e84c50dda 0x2861cb839508d1) (w 0xada051c0c10c59 0x21418d40a586fe 0x5c31b84c503c2 0x3bc00640bf84ee)))) (q (q (q (w 0x198410d80750846 0x12b40f2800902f6 0x14e420a86a70ea6 0xe1c1c582430542) (w 0xd1c41d82cd0706 0x131412081e10a22 0x55c040400d855a 0x1bec012831680eb)) (q (w 0x16c402587d6804b 0xf240cf80cb8b5e 0x1c5c11840cf87a2 0x1a42fb88b908f2) (w 0x1a64108805d0b86 0xf7c1ee83570746 0x157426285bd05f6 0xf3c0cf80cf09d2))) (q (q (w 0x33e2d783d10792 0x32a075c3a30fc1 0xf440cf856709e2 0xdc2de40cb8792) (w 0xf3c067880f0196 0x166c1e483d1033e 0x32e299810c806f 0x33e3f586bf02a9)) (q (w 0x1b4a052c0a50a9d 0x1e1437f8047014e 0x82c33880f681df 0x3fe18c852281e3) (w 0x158c2aa82e707b9 0x40636b851f0aa6 0x115204bc157012d 0xacc05041058aee))))) (q (q (q (q (w 0x12841ed883903ea 0x13a430e855d093e 0x3dc31180f109da 0x2ae07980aa8143) (w 0x2142083c3cd025d 0x37427d410b805e 0x20e08d808281bb 0xd3a034c48900d1)) (q (w 0x2e404b410d8796 0x2e605c8534812f 0xa0a089c13b0101 0x80c1a64117829a) (w 0x24c35886fe8237 0x48e0ab848a8243 0x207c092805707bd 0x174012405780be))) (q (q (w 0x82012c40f0912 0x1400c801b03e6 0xbc2e14005898a 0x6d423886ba8033) (w 0x1ccc0d981b102ea 0x2d40ad814d0fee 0x642d88005079a 0x1646685b5079a)) (q (w 0x7c10c81df0ff1 0x56c00284c50d1a 0x8e4016823a800b 0x6e169828c8033) (w 0x7e12c81910969 0xb0437c841f0f7d 0xa5c370823302e6 0x8ca016c1c90926)))) (q (q (q (w 0xa5c370844d02e6 0xf241f641258392 0x4be0f08442824f 0x8cc3ef862b0df1) (w 0x1a414b86e1005a 0x1a60a681110392 0x2640f8413b82ce 0x546102847c829f)) (q (w 0x54e10283630421 0x22e40aac05b028d 0x5460a981510402 0x54e0c9819b0495) (w 0x56e0a381810499 0xd2c1b180bd080d 0x54420784c500ba 0x21c03280f6817b))) (q (q (w 0x1964518859079e 0x159a0a8c6270f91 0x1942138893113e 0x217c0a1880102a2) (w 0xf3c26287f702ae 0x19611b88a310b2 0x18ec031800b07bd 0x138428684e50ac6)) (q (w 0x14cc292852b0a5a 0x8840ed86f7051e 0x169c2f382fb0096 0x2d4058860b0bfa) (w 0x18ec361823e8017 0x11c139826703b6 0x13a4286851701f2 0x50e11085ec80c7)))))) (q (q (q (q (q (w 0x1a8c1c984f7056e 0x14943b7828f0aca 0x1194177406380c6 0x19400580630bfa) (w 0xf2c1e983cf00a2 0x51c45180bd10b2 0x7040e381c90396 0x190c033400b836a)) (q (w 0xadc2e140638dae 0xe4c247805b028e 0xd438a80ca80b7 0x16a032c4db0ac6) (w 0x1dc2dd82ef0732 0x228c1e788590016 0x5fc3bc809a8017 0x16e331815702f2))) (q (q (w 0xbbc053848f0971 0x1de1de879f0c8e 0x17342fe82610c19 0x1b3c13280770bce) (w 0xef42e086470f3e 0x2f442c805b045e 0xf4c028822f1146 0x3ea028c3cf0796)) (q (w 0xf7434082eb0a66 0x16e26d8563116a 0x162c147856d0939 0x17ea03bc05b0a5a) (w 0x26e1c98399056e 0x14600580510b69 0x54429781e9051d 0x20c1ee80870ace)))) (q (q (q (w 0x17bc2d1809b05f6 0x71c0e481cb028e 0x20e0da85f30382 0x29c0a981c702b5) (w 0x228c005808305de 0x1441e78859017a 0x93405386a28197 0x72c0c081470b4e)) (q (w 0x20c06581c1038e 0x2f4451800b00a2 0x1c2065c3cf10b2 0x12c0538031119e) (w 0x51c2d385fd049a 0x71c0e581c90302 0x5460da860b0382 0x29c018814300e1))) (q (q (w 0xadc12684210bbe 0xe4c0c084f70862 0x72c0e481470732 0x6d41e981c1038e) (w 0x2c04181510196 0x216405e80511146 0xf0421c400b879e 0x444016403184fa)) (q (w 0x22140a688a3039a 0x2e1e5800b07a6 0x1322016c8a90b79 0x14600584930642) (w 0x1a603488a902cd 0x662041c1db0419 0xde422882c707e6 0x2c2dc85bb061a))))) (q (q (q (q (w 0xf742ae85890192 0x54c01b40bd8b7a 0x2f442d8385076a 0x11e422f839301ce) (w 0x121c0b3843b0282 0x7442cd82fb03ce 0x16f4005880f08ee 0x170c407843b0c0a)) (q (w 0x2fc1ea40378016 0x13143bb40bd8016 0x51c005880f06ae 0x170c4078479006e) (w 0x2c1ea40378016 0x12ac06b8146817f 0x19e2065c4c50dda 0x129c06580bd0832))) (q (q (w 0xd5c26285c3006e 0xbfa01bc00b101e 0x1a6445c814708f6 0x17437d85f7004a) (w 0x12bc005880f06ae 0x22e40a34025806e 0x9402e808b091a 0x96005880f06ae)) (q (w 0x1cbc109821b00dd 0x6fc0ab80870006 0x170c2db80b504ae 0x13140a680050b76) (w 0x16c42da83c9005e 0xe01283cd0016 0x2d402c82ed0241 0x1112002c60b061a)))) (q (q (q (w 0x16ec2e186331082 0xc2d98847000a 0xf242da85b90b62 0x2c01283cd005e) (w 0x77c0c086568007 0x3bc1f986f2806f 0x170c1868461019e 0x16e42d885c10b76)) (q (w 0xbc00180370b66 0x2c01283c9079a 0x941e4800b0176 0xc02e86fa8007) (w 0xe012803906ae 0x5341dc830508e1 0x100c09c85b30b5e 0xde18685b10726))) (q (q (w 0x9341f780c708e1 0xdc2da818104c6 0xfdc2fb81470b82 0xfc42dd85c3091e) (w 0x2c00181110b72 0xbc01c83c906ae 0x92001c025079a 0x1cd2001c0030042)) (q (w 0x95c332402185ea 0xde2988838804b 0x2c04b80b90235 0x3f4097405983c2) (w 0x131403a844f028e 0x292037c1e10e26 0x40c14b407583c2 0x9d43c187b702e6))))))) (q (q (q (q (q (q (w 0x72424782790fce 0x16242148408812f 0xcca052c5850546 0x127c0ec821b057e) (w 0x15142bb85850d6e 0xc343c884610a8e 0x2e62dd85c10046 0x86c31780a5093d)) (q (w 0xc18684610f92 0x170c00585b90b82 0x2e404388470046 0x16ec05f802f0b86) (w 0x16dc00585b90006 0x11c399859a814b 0x46407d88b102ae 0x16f400585b90006))) (q (q (w 0xbac1ef40b9850e 0x2ee08c86df01f6 0xc05d80b90b65 0x16f42d8800b0b72) (w 0x16dc05283c9050e 0x2c11488468173 0x8d411e806a817b 0x131421780bd0fea)) (q (w 0x2c05c8847010e 0x2fe10d87c8817b 0x31e2da852f0711 0x199424f82570b1a) (w 0x17040018461017e 0x2f42e1806f050e 0xf2405c8087108e 0x1be2db800b014a)))) (q (q (q (w 0x1bc00b83d100e9 0x5c1e88058814b 0x31c2b3405980de 0x2942e18839006e) (w 0xa1c2dd80590bc6 0x1bc1e683d10b7a 0xf5201bc0030b6e 0xbc0058037012e)) (q (w 0x222c3298278805f 0xdc0178161090a 0x4942b88774805f 0xc343c885470d2e) (w 0x211c1ea80390046 0x2c2dc80030b62 0x16ec2e18037029a 0x110c1484059805e))) (q (q (w 0x7840a3845b0056 0x5c0e4848f0bee 0xdc00584c500b2 0x4cc2cd402b805e) (w 0xbd417d85af024a 0x170436f83df037a 0x1662d8814d0b66 0x223c11281d702a9)) (q (w 0x16f402c88110afe 0x16e401785c30792 0xac1e880030016 0x83c150402b806e) (w 0xde091802a805f 0x37422e802f0019 0x66416683870576 0x1264262808b03c2))))) (q (q (q (q (w 0x185a006c3c906ee 0xb24015402f83c2 0x21c3ae884680b3 0x16ca037c02b0016) (w 0x103c03780bb006e 0x16e42db802b0006 0xe00b85b10016 0x17dc0a381c11171)) (q (w 0xc00bc02b0016 0x214001c1670b7a 0xbc0a340378056 0x27400584c5006e) (w 0xaa005c02b0006 0x34015402f810a 0xc005802f07a2 0xc02c80168007))) (q (q (w 0x1bec3b4805c8007 0xc01c802b081e 0x2e14480428007 0x24c2f880bb0bdd) (w 0x5e0498082801b 0x17cc2f880ad0bf5 0x24c448402b8b72 0x24c00285f8805f)) (q (w 0x95c03185b2800b 0x177437885aa806f 0x38410440398bf2 0x1663b986d08087) (w 0xc8a02ec06b085e 0xc40a3406b8006 0x184c12b86d68063 0x1cfa037c6010bd6)))) (q (q (q (w 0x9c17740838006 0xd7402d40278c1e 0x158c1ed8691006a 0x1494296809b09d2) (w 0x65406f8079028e 0xd7c1ae8076806b 0x142412e825f0166 0x11841cc859905de)) (q (w 0x17840f480350bf6 0xd62fa85ef0bf2 0x1640a381950b8d 0xbbc1c9839b056e) (w 0x2d406f85bd085e 0x10a02cc083006a 0x144c14787d302ba 0x94c12880650a5a))) (q (q (w 0x76c110806301e2 0x2d417783990bda 0x16e12b80628087 0x2d402186110bd2) (w 0x1961cc82ee8087 0x10c03bc5ff0c06 0xd405a8059004e 0xd607988850106)) (q (w 0x1e2415b83e70215 0x37c0ca83bb028e 0x17b202cc5b30087 0xde05a8221006e) (w 0xdc2d981db087d 0x1642db85c1016a 0xde01a80830b6a 0xefc18381cb09cd)))))) (q (q (q (q (q (w 0xc01a80370222 0x17d400685b8806b 0xde01a8074801b 0x1962f480650bd9) (w 0x184405084c90c0d 0x24c26485b880eb 0x2142398074810b 0x19403b8221016a)) (q (w 0x16d405a8037004e 0xd4011803500d6 0x9c0118884804f 0x9e2dd80f3006a) (w 0x124c01ac003098d 0x13ac24d8104806f 0xbe01786330e1e 0xf72035c00306f5))) (q (q (w 0xe0203ac2f70742 0x1c5443a4077862a 0x13a42b183dd01ee 0x149429682eb009e) (w 0x21612b876f0ab2 0xf72039c3f500e5 0x51c2b182b70726 0x1e406f819d0a5a)) (q (w 0xbcc16380c48117 0x14f42b182a307ba 0x1494296875906a6 0x124c34f828f010e) (w 0x161c24e40978006 0x974076856d07ba 0x103204dc62506be 0x26c0a285990ade)))) (q (q (q (w 0xd7c04b81b70372 0x1184312800d06ae 0x17842fc80270bf6 0x17d417d804b03d2) (w 0x17d42d182fb0116 0x20c01385f90bc2 0x4542e282b6801b 0x22e2d58273028e)) (q (w 0x171c410864f00f1 0x9542618393076a 0xc204bc42f049e 0xc617a88210db2) (w 0x140c1c980770b71 0x68c053803107ba 0x3d4105403181f2 0x99c0ed822100c6))) (q (q (w 0x13a428685630062 0x25c14685250a5a 0xada018c08b085e 0x51c0258215076a) (w 0x37c0e080310b52 0x6d4006808301e6 0x9c1d9842f0d82 0x138c0c5803e8063)) (q (w 0x14cc11c806100ea 0x2c428b84e50ac6 0x1564292852b0a5a 0x45412b876f0072) (w 0x9cc30981db05f6 0xfe07985eb0b56 0x14ec03082d707b9 0xd743d484e50ac6))))) (q (q (q (q (w 0x23c295852d06be 0x1c434f828f00ae 0x17b42d6881f0442 0x160c2b4807280af) (w 0x134429d82990a82 0x1d438a80b1073e 0x16542b180f90a42 0x149c29684e90b12)) (q (w 0x95c230876f0a4a 0x3d4042405780ae 0x15c13385df00b6 0x9c1bb80f3007e) (w 0x136c2998048807f 0x2c10e851f099e 0x2024c1b9036e 0x199c3228001811e))) (q (q (w 0xe405880af0092 0x9cc30981db036e 0xe607985eb0b56 0x140409f86a90411) (w 0x1d6432e83508093 0xa4058850706ae 0x23c249804909a6 0x1bdc2dc80870112)) (q (w 0x8840db81b9086e 0xc2f685ad03b6 0x15e04185b28053 0xad40c384fd0091) (w 0x1914332859902ca 0x15c0ed8221028a 0x9c014825708c2 0x34018803f0072)))) (q (q (q (w 0x3d433340298106 0x99c2ef822100b6 0xfc01c80f30052 0xa6041800d0062) (w 0xc9c15a859505a9 0x16640a280398a4e 0x76c31a82d90cca 0x13bc025825708c2)) (q (w 0x183c2d486110bd2 0xddc00680310052 0x1ae2006c083004e 0x217433c82b7033a) (w 0xa9c1794029885e 0x134c27e804f05f2 0xb1c22b83f50ad2 0xe4c1c6838f0616))) (q (q (w 0xbe421640318006 0xe441ee8329031a 0x1d401886870966 0x16242ca85630472) (w 0x2c405785170a7a 0x1494293852d014e 0x95c0ed876f0036 0x63c01884b48037)) (q (w 0x6ec29f85790b26 0x87428e851b0a2e 0x95c0ed81630016 0x2e05780b1014e) (w 0x191433381870001 0x76c05880af0016 0xfd418840018036 0xf742b58543073e)))))))))) (q (q (q (q (w 0x13c175808909aa 0x3e407b86ff009a 0x146c26d85630af2 0xddc000806f0a3e) (w 0x62f581db0c26 0x2bc047835f0dd1 0x199c33285990162 0x170c12b846100b6)) (q (w 0xa400085b30442 0x20c006805f0b6a 0x2a401c4001804e 0x18d433281450b32) (w 0x13bc12b846100b6 0x430786110bd2 0x20c00685b50052 0x16dc035802706ee))) (q (q (w 0x174c05480628003 0x165429085fb0bda 0x1f8c0da828d0a4e 0xebc1d68411008a) (w 0x2e1c983ab0752 0xcc418380e501c5 0x124436584c307d2 0xc17e842f068a)) (q (w 0x1dfc33385c2801b 0x16d400685b30bc6 0x401b85c10016 0x1ac04180f3004e) (w 0x1dcc35c40018b6e 0x2214000400b856e 0xc1c093400d81e6 0xfbc1d78111077e)))) (q (q (w 0x9c000800d01e6 0x14ec1ae858e8003 0x1d8a006c0750e2a 0x57c3aa401b8006) (w 0xfac18183aa804f 0x832014c003026e 0x76c41e80af004e 0xc610d86b2804f)) (q (w 0x3c00886690419 0x7dc0c484f4801f 0x13340588019047e 0x540af814b09fe) (w 0x136433580170686 0x13ac276830f0a32 0x24c3c2827f0dee 0x1183b6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136352328269855),(1,223),(2,5030577379782221039558510847983647),(5,16980344989),(6,15054128499943426236448),(7,26599578012716136078106631),(8,284752808613668196510836449294),(12,1414163272303001611),(13,249),(14,15168356521),(15,114859537981668596111482906),(16,71331087865690260811218976),(17,15101280370),(18,309521584070535900715809177632),(19,6287831721174738589677196406767622),(20,1013430327178698897),(21,5111781306087596138159010994724922),(22,1761376),(23,20106906138682655983248190103999471642),(24,1013416030842069020),(25,102815881224307),(26,246),(27,215),(29,1384590),(30,549711572403950893925779226763),(32,118208171581585),(33,1139547060267016247),(34,1135012671697158205),(40,119861197004935),(41,999887088878067851),(42,12550545543),(44,1139547060267565171),(45,309521584070432314625576140826),(46,139102986305693),(49,299616248522722925113529073690),(50,623989486360754777868271345690),(51,11806461178467179749408),(52,1761313),(53,114),(55,6369300612286909530330409959120922),(60,11807055684404653776928),(62,4422043191648207389129865458606102),(64,1417382),(65,183),(72,8043618185727237677083),(79,65894390138245978464043143),(81,1013430323420323997),(85,981886983817388059),(91,1824007880823758854),(100,3383643),(105,986391134543888539),(106,981871590655615111),(108,120407194820742),(109,65894353213230434428870807),(116,999905230819926155),(117,309521584070576445756839034909),(127,284745856257174233466464870422),(128,19109620060948192389804584231946657818),(131,123705729695889),(134,1013431426622922867),(135,968380033428332691),(137,1818797),(139,76171477090079192420450460),(142,1008911880251736097),(143,85771571175457),(157,1835041),(166,1581239),(167,120410952949907),(179,15033958433),(184,3914940843157395123115444261830678),(187,224853081022474),(202,16979959863),(231,127556302250144),(234,136902151053472),(240,1859698),(247,16980246704),(255,1121531562716274869),(260,11438305414780385902632),(271,1842038771873669164),(273,1589834447854518322),(294,102816485294234),(305,12953542816),(306,1135030266030686301),(307,819734300642762767),(316,16980123836),(347,16980345013),(352,12953403561),(353,15168282804),(367,1139534415279677597),(375,3579082731495297900570),(386,1646737),(399,67103463626397585247453299),(400,74357129242571347149774963),(402,1540279456910983183),(407,916151799441142539984130727986),(413,123709823377553),(414,3579439765654531617179110517549393493321203744),(432,123709823836320),(434,1013431426757615773),(439,108864604602537),(441,139104865689814),(445,1818738),(452,1441254689458290720),(466,1581110),(472,986376289995956359),(476,123709890822301),(509,129754184630439),(531,12987642854854053601312),(539,26296202859679909463449614),(542,11585046203638290464813),(546,916113412467674390415538610231),(547,11812462727),(568,105563720646689),(605,10589548096582201081888),(608,12952510521),(617,222652312666118),(622,3547451),(627,1013431975909130400),(632,3547423),(636,9334894774494520754291),(641,12987052816778589241376),(644,36574286124867380446691360),(645,11585118278274758623261),(646,3383607),(650,3547447),(651,3383611),(652,3416379),(663,3547457),(667,309521584070576447957808676896),(677,3514711),(683,1013430876867403933),(689,3514721),(699,3416435),(708,3383667),(714,3416445),(753,136352328237113),(760,9150593984536695742522),(792,12550717582),(794,96718677800160054364004384),(796,123705729663121),(800,999887088878010503),(804,1818839),(805,87420973473926),(806,2892097),(808,1013431976446206112),(819,309519768837001462063827255318),(823,26599578080260235488083990),(830,1013431426891743432),(833,8191345281051921670291),(834,999919524538212491),(853,118208171532426),(858,1860050425496748082),(862,309521584070553912365539541018),(863,15167873163),(868,130872713745144500380434487),(880,106115020226720),(882,9150598492536249622688),(885,96768433021074),(891,16926990841650492131688462),(895,10551929453568162258970),(899,716158662817693830),(901,12080971918),(903,26296202859679909463449626),(926,139103389302988),(931,1666526483470770226),(945,2040030),(961,139101174472872),(974,1103488024195801248),(981,12953403558),(999,9663930383),(1000,118208171556999),(1001,11437499272096421175334),(1013,124259445203082),(1017,11812397191),(1020,1474737),(1024,16980541628),(1030,136354474958935),(1031,136354475982937),(1048,711653962940539014),(1054,11437499272096421175318),(1061,11585897383967863488556),(1072,9297861641219789971484),(1080,1392809),(1085,111829881506892948957519927),(1093,16980123817),(1094,1585346240181927968),(1099,1414234198319259698),(1106,16980189360),(1109,1139540460647653546),(1111,12618554794363857715222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457734,get4 s2457734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x9c289854b0649 0x24c0ed800f0162 0x3c178866e801f 0x10da007c0110126) (w 0x203401480310f9e 0xd5c0e481710152 0xe9404981db001e 0x88a007c5b50b72)) (q (w 0x362b5800d07ea 0x165412c843d0961 0x1bdc275821f0a32 0x15dc3a3401181f6) (w 0x3ec00884eb0ad6 0xdc007401183b6 0x4342ab400f80d6 0x1834230860a802b))) (q (q (w 0x72403e401788a6 0x1742e340278126 0x72403283930736 0x5342f3809105de) (w 0x19242dc402987ae 0xc0078029004e 0x9e001837b0b6a 0xbc00240298b7a)) (q (w 0x1c2a017c0b503b6 0x4d402386e10076 0x5c423080ab0022 0xbc02181c90c1a) (w 0xa40078093000a 0x9c0164005874a 0x162da80050b72 0x9c00280230b79)))) (q (q (q (w 0x160018763001e 0x6b40a381a107f5 0x146411c81750582 0x93c10d883d0a1e) (w 0x72414a86e1052e 0x16cc049811103b6 0x1403485b9029a 0x16001837b0b6a)) (q (w 0x3e29b84c10a11 0x16c2008c1c9022d 0x190406c4005800a 0x1a12011c0030212) (w 0x1e7440040278006 0x6544458783028e 0x1eac44b82948053 0xb3c18f402d8392))) (q (q (w 0x1e001800701a2 0x1fcc00480d90d05 0x3c0e480230726 0x17ec2fc85f108c2) (w 0x524016400f8006 0x159c28a84dd041a 0x1ec1c6839307b6 0x240668109010e)) (q (w 0x8e00181db101e 0x3c01183b10021 0x19243b18005000e 0x1e2de80030052) (w 0x3e0018321013d 0x5e0ed887b002d 0x9942e6825b0d79 0x24084810f014e))))) (q (q (q (q (w 0xc305860d0d56 0xa5412781008047 0x43c0e480a70ba6 0xc35580090212) (w 0xb2c0bb800c805b 0xdf400f85d110c2 0x3242ca850b047e 0x159c2ae855f09ba)) (q (w 0x9940ed802d07b6 0x29c03f835106ae 0x2408780990212 0x3600181db0046) (w 0x16d400680e90021 0xa40028493001e 0x111a006c003000e 0x74119400f8392))) (q (q (w 0x1b242be801707e6 0x1b8414a821b049e 0x16e401581c9052e 0xa4003814d001a) (w 0x8b40ff8292800f 0x75420781cf028e 0x1c2de400d8912 0x16cc001837b001a)) (q (w 0xb0c1844007829a 0x72413a81ef114a 0x76c35a400d84f2 0x117c44685b50aba) (w 0xfcc15b88010726 0x222c00681470f06 0xdec003812d032a 0x1702006c003000a)))) (q (q (q (w 0x203c2e185af01d6 0x1c09485b50c92 0xc002837b001a 0x422003c0030ec6) (w 0xc372400d8006 0x7e0018650803b 0x14a011c0030225 0xc273402b8006)) (q (w 0xbe001803c805b 0x16f2001c0030c81 0x7c1dc4007800e 0x16e200fc36106ca) (w 0x4ec003403180d2 0xfcc43d81e0800f 0x53400385b28073 0x54157836e800f))) (q (q (w 0xb418080110466 0x72400782970dc2 0xa40038131029a 0x1ac00380050262) (w 0x16dc002c3a50036 0xd6c0108502800f 0x4ac00f8372801f 0x21c006401185be)) (q (w 0x1400085b0802b 0x7e09580a28003 0x41a001c0030e0d 0x1a408f863901b6) (w 0x16e4326800e8043 0x82409e884a801f 0xa626985010a0a 0x10bc03c8037001d)))))) (q (q (q (q (q (w 0x182401c873c801f 0x16e41da83c30b12 0xdc007800b0a4a 0xba005c22100f2) (w 0x2432580270306 0x53c06087d10182 0x14b42b184268013 0x16f400485c30c6a)) (q (w 0x942e140098082 0x92013c22106b6 0x9c3088635067a 0x76c00580090b72) (w 0x23401440098442 0x95407f8019012a 0x16e42e7850d0a2e 0x1e401b800f0a4a))) (q (q (w 0xa2005c22103b6 0x20f400c801300da 0x149428685170fa6 0x114007c06700c6) (w 0x1411080090016 0x1c00085b503b6 0x1e00281670b82 0x16c33380a70029)) (q (w 0x16dc2e0812b0b86 0x2610380110bc6 0x1142db8221001d 0x16d400481db0086) (w 0x17040028001000e 0x21c001800c8013 0x11142dd40038056 0xaa405b400b8b86)))) (q (q (q (w 0x1bc1fa860b0ad2 0x15dc45780170016 0x144c287854b0a32 0x178c00f8003107a) (w 0xc1433e4003840e 0x47c010801d0676 0x16dc00180690222 0x44401885b500b2)) (q (w 0x81c00080070012 0x600d806b000a 0xe18381cb0059 0x11c2000c0010b65) (w 0x20c00040038006 0x2002c2690003 0x30c00040078302 0x2e12380008013))) (q (q (w 0x2006c7eb0001 0x34c000400f8c62 0x4e45580008023 0x200ac2630001) (w 0x13e400040178712 0x7602a80008033 0x200fc24d0001 0x1afc00640018066)) (q (w 0x5e1108016801b 0x8607c86ff04cd 0xfea001c1110005 0x51c3fc80810866) (w 0x7e0038871003e 0x3c012c3ff0069 0x10bc0098146801f 0x9e12784ba8027))))) (q (q (q (w 0x7642d985e30e1d 0x16c401080270016 0x7240e580370b72 0x1c00f80a70022) (w 0x4e00c80128023 0x4400680250359 0x3a00cc01f000e 0x3400c81cb1062)) (q (w 0x175a007c01f0022 0x13c401085d5002e 0x764197857d0a5e 0x51c2dc80050016) (w 0x6cc04085c100a2 0x740ac80d50f56 0x341f98013001e 0x21c400f80a70022))) (q (q (w 0x243754005800e 0xc238811d0396 0x7c0028111002a 0x6c041806b000e) (w 0xc01180008007 0xd6 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h95 h103 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u39 := (R (R (R Z3928 u12 12) u76 76) u103 103)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have u87 := (R (R (R Z3922 u12 12) u23 23) u76 76)
  have u115 := (R (R (R Z3934 u12 12) u51 51) u76 76)
  have u117 := (R (R (R Z3935 u12 12) u53 53) u76 76)
  have u120 := (R (R (R Z3936 u12 12) u56 56) u76 76)
  have good : Claims4 f s2457734 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1329 82),(R (R u115 Z2641 115) u119 119),Z4077⟩,⟨(R u65 Z452 65),Z1547,(R Z3015 u114 114),(R u65 Z452 65)⟩,⟨Z757,(R u120 Z2054 120),Z3505,Z757⟩,⟨(R u117 (R u87 Z1064 87) 117),Z2303,Z3849,(R u117 (R u87 Z1064 87) 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1401,(R (R (R u117 Z2747 117) u119 119) u125 125),(R u65 Z129 65)⟩,⟨Z558,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3096 u59 59) u64 64),Z558⟩,⟨Z792,(R Z2115 u97 97),Z3596,Z792⟩,⟨(R u82 Z1120 82),Z2343,Z3901,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1478,(R u120 Z2898 120),Z287⟩,⟨Z648,(R u98 Z1837 98),(R (R Z3226 u125 125) u128 128),Z648⟩,⟨(R u82 Z906 82),(R (R Z2193 u47 47) u59 59),Z3703,(R u82 Z906 82)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2374,(R (R Z3938 u12 12) u76 76),(R u120 (R u87 Z1212 87) 120)⟩⟩,⟨⟨Z377,Z1516,Z2966,Z377⟩,⟨Z694,(R u98 Z1943 98),Z3351,Z694⟩,⟨(R u18 Z973 18),Z2250,Z3760,(R u18 Z973 18)⟩,⟨Z1265,Z2463,Z4034,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1363 u31 31) u59 59),(R (R u115 Z2646 115) u119 119),Z4124⟩,⟨Z524,Z1617,(R u127 (R u115 Z3049 115) 127),Z524⟩,⟨(R Z773 u95 95),(R Z2059 u103 103),Z3546,(R Z773 u95 95)⟩,⟨(R u18 Z1081 18),Z2315,Z3861,(R u18 Z1081 18)⟩⟩,⟨⟨Z194,Z1425,(R (R (R u117 Z2752 117) u119 119) u125 125),Z194⟩,⟨Z621,(R u39 Z1764 39),(R Z3119 u128 128),Z621⟩,⟨Z806,(R u34 Z2131 34),Z3616,Z806⟩,⟨(R u87 Z1161 87),Z2356,Z3909,(R u87 Z1161 87)⟩⟩,⟨⟨Z305,(R (R Z1496 u95 95) u125 125),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z305⟩,⟨Z653,(R u39 Z1854 39),Z3317,Z653⟩,⟨Z917,Z2198,Z3719,Z917⟩,⟨(R u120 (R u87 Z1217 87) 120),(R u127 Z2411 127),Z3945,(R u120 (R u87 Z1217 87) 120)⟩⟩,⟨⟨Z404,Z1532,(R Z2990 u50 50),Z404⟩,⟨Z719,(R u55 (R u39 Z1964 39) 55),Z3460,Z719⟩,⟨(R u82 Z998 82),Z2257,Z3773,(R u82 Z998 82)⟩,⟨Z1273,(R Z2482 u128 128),Z4041,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1381,(R u120 (R u115 Z2679 115) 120),Z4140⟩,⟨Z530,(R (R Z1654 u95 95) u128 128),(R u127 Z3057 127),Z530⟩,⟨Z777,(R Z2086 u33 33),Z3575,Z777⟩,⟨(R u18 Z1094 18),(R Z2328 u125 125),Z3868,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1441 u76 76),(R u120 (R u117 Z2782 117) 120),(R u65 Z231 65)⟩,⟨Z632,(R u34 Z1810 34),(R (R Z3199 u61 61) u64 64),Z632⟩,⟨Z813,(R u98 Z2151 98),Z3620,Z813⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2361,(R (R Z3919 u12 12) u76 76),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨Z328,Z1501,(R (R Z2933 u59 59) u61 61),Z328⟩,⟨Z659,(R (R Z1900 u97 97) u103 103),Z3324,Z659⟩,⟨(R u115 Z952 115),Z2219,Z3737,(R u115 Z952 115)⟩,⟨(R u120 Z1224 120),(R u127 Z2424 127),Z3959,(R u120 Z1224 120)⟩⟩,⟨⟨(R u1 Z423 1),Z1536,Z2997,(R u1 Z423 1)⟩,⟨Z723,(R u55 (R u39 Z1977 39) 55),Z3467,Z723⟩,⟨(R u82 Z1009 82),(R Z2272 u76 76),Z3816,(R u82 Z1009 82)⟩,⟨(R Z1285 u81 81),(R Z2487 u128 128),Z4054,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1393 u95 95),(R u120 Z2690 120),(R u65 Z125 65)⟩,⟨Z551,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3071,Z551⟩,⟨Z785,Z2103,Z3591,Z785⟩,⟨(R u82 Z1109 82),Z2332,Z3881,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),(R u120 Z2793 120),(R u65 Z238 65)⟩,⟨Z638,(R u98 Z1826 98),Z3221,Z638⟩,⟨(R Z824 u76 76),Z2166,Z3639,(R Z824 u76 76)⟩,⟨Z1199,Z2368,(R (R Z3929 u12 12) u76 76),Z1199⟩⟩,⟨⟨(R u87 Z340 87),Z1509,(R Z2959 u125 125),(R u87 Z340 87)⟩,⟨Z668,(R u98 Z1932 98),Z3333,Z668⟩,⟨(R u115 (R u87 Z962 87) 115),Z2224,Z3745,(R u115 (R u87 Z962 87) 115)⟩,⟨Z1235,(R (R Z2456 u47 47) u64 64),Z3971,Z1235⟩⟩,⟨⟨(R u65 Z446 65),Z1541,Z3004,(R u65 Z446 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R u39 Z2016 39),Z3495,(R (R Z748 u31 31) u47 47)⟩,⟨(R u87 Z1051 87),(R (R Z2297 u47 47) u61 61),Z3837,(R u87 Z1051 87)⟩,⟨(R u82 Z1316 82),(R u115 Z2622 115),Z4063,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R (R u115 Z2642 115) u119 119),Z4078⟩,⟨Z495,Z1551,(R Z3016 u114 114),Z495⟩,⟨Z759,Z2055,Z3521,Z759⟩,⟨(R u117 (R u87 Z1065 87) 117),Z2304,Z3854,(R u117 (R u87 Z1065 87) 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1403,(R (R (R u117 Z2748 117) u119 119) u125 125),(R u65 Z130 65)⟩,⟨(R Z560 u76 76),Z1746,Z3111,(R Z560 u76 76)⟩,⟨Z793,(R Z2116 u97 97),Z3613,Z793⟩,⟨(R u82 Z1121 82),Z2345,Z3902,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1490,(R u120 Z2901 120),(R Z296 u66 66)⟩,⟨Z650,(R u98 Z1838 98),(R (R Z3227 u125 125) u128 128),Z650⟩,⟨(R u82 Z907 82),(R (R Z2195 u47 47) u59 59),Z3706,(R u82 Z907 82)⟩,⟨(R u87 Z1213 87),Z2375,(R (R Z3939 u12 12) u76 76),(R u87 Z1213 87)⟩⟩,⟨⟨Z378,Z1527,Z2968,Z378⟩,⟨Z695,(R u98 Z1944 98),Z3372,Z695⟩,⟨(R u18 Z981 18),Z2252,Z3762,(R u18 Z981 18)⟩,⟨Z1267,Z2466,Z4035,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1364 u31 31) u59 59),Z2647,Z4131⟩,⟨Z525,(R (R Z1629 u31 31) u64 64),(R u127 Z3051 127),Z525⟩,⟨(R Z774 u95 95),Z2064,Z3561,(R Z774 u95 95)⟩,⟨(R u18 Z1082 18),Z2317,Z3863,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1429,Z2753,(R u1 Z195 1)⟩,⟨Z622,(R u115 Z1780 115),(R Z3120 u128 128),Z622⟩,⟨Z807,(R u34 Z2137 34),Z3617,Z807⟩,⟨(R u87 Z1167 87),Z2357,Z3916,(R u87 Z1167 87)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1497 u95 95) u125 125),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u39 Z309 39)⟩,⟨Z656,(R u39 Z1867 39),Z3318,Z656⟩,⟨(R (R (R Z940 u17 17) u23 23) u51 51),Z2201,Z3722,(R (R (R Z940 u17 17) u23 23) u51 51)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R u127 Z2414 127),Z3946,(R u120 (R u87 Z1218 87) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z1533,Z2992,(R u1 Z408 1)⟩,⟨Z720,(R u55 (R u39 Z1968 39) 55),Z3462,Z720⟩,⟨(R u82 Z999 82),Z2261,Z3774,(R u82 Z999 82)⟩,⟨Z1277,(R Z2484 u128 128),Z4048,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1389 u95 95),(R u120 (R u115 Z2680 115) 120),Z4167⟩,⟨Z531,(R (R Z1655 u95 95) u128 128),(R u127 (R u115 Z3061 115) 127),Z531⟩,⟨Z779,(R Z2089 u33 33),Z3578,Z779⟩,⟨(R u82 Z1103 82),Z2329,Z3873,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1444 u76 76),(R u120 (R u117 Z2783 117) 120),(R u65 Z232 65)⟩,⟨Z633,(R u34 Z1811 34),(R (R Z3200 u61 61) u64 64),Z633⟩,⟨Z817,(R u98 Z2154 98),Z3632,Z817⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2363,(R (R Z3923 u12 12) u76 76),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨Z331,Z1502,(R (R Z2934 u59 59) u61 61),Z331⟩,⟨Z663,(R u34 Z1918 34),Z3325,Z663⟩,⟨(R u115 Z953 115),Z2221,Z3739,(R u115 Z953 115)⟩,⟨Z1225,(R u127 Z2427 127),Z3960,Z1225⟩⟩,⟨⟨(R u1 Z426 1),Z1538,Z2998,(R u1 Z426 1)⟩,⟨Z724,(R (R u39 Z1980 39) u47 47),Z3488,Z724⟩,⟨(R u82 Z1011 82),(R Z2273 u76 76),Z3830,(R u82 Z1011 82)⟩,⟨(R Z1286 u81 81),Z2488,Z4055,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,(R u120 Z2691 120),(R u65 Z126 65)⟩,⟨Z554,(R u98 Z1735 98),Z3087,Z554⟩,⟨Z786,Z2106,Z3593,Z786⟩,⟨(R u82 Z1113 82),Z2333,(R (R Z3895 u12 12) u76 76),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),(R u120 Z2794 120),(R u65 Z239 65)⟩,⟨Z645,(R u98 Z1827 98),Z3222,Z645⟩,⟨(R Z829 u76 76),Z2170,Z3641,(R Z829 u76 76)⟩,⟨(R (R Z1205 u23 23) u56 56),Z2369,(R (R Z3930 u12 12) u76 76),(R (R Z1205 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z343 87),Z1510,(R Z2960 u125 125),(R u87 Z343 87)⟩,⟨Z669,(R u98 Z1936 98),Z3337,Z669⟩,⟨(R u115 Z963 115),Z2229,Z3756,(R u115 Z963 115)⟩,⟨Z1248,(R (R Z2458 u47 47) u64 64),Z3972,Z1248⟩⟩,⟨⟨(R u65 Z447 65),Z1542,Z3007,(R u65 Z447 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R u39 Z2020 39),Z3496,(R (R Z749 u31 31) u47 47)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z2299 u47 47) u61 61),Z3840,(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u82 Z1319 82),(R u115 Z2624 115),Z4064,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1334 82),(R (R u115 Z2643 115) u119 119),Z4114⟩,⟨Z504,Z1552,(R Z3017 u114 114),Z504⟩,⟨Z765,(R u120 Z2056 120),Z3524,Z765⟩,⟨(R u117 Z1069 117),Z2306,Z3858,(R u117 Z1069 117)⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1421,(R (R (R u117 Z2750 117) u119 119) u125 125),(R (R Z165 u2 2) u12 12)⟩,⟨(R Z562 u76 76),(R u39 Z1751 39),Z3112,(R Z562 u76 76)⟩,⟨Z797,(R u34 Z2119 34),Z3614,Z797⟩,⟨(R u87 Z1156 87),Z2351,Z3903,(R u87 Z1156 87)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1494 u95 95),(R u120 Z2904 120),(R Z298 u66 66)⟩,⟨Z651,(R u98 Z1839 98),(R u127 Z3258 127),Z651⟩,⟨(R u82 Z910 82),(R (R Z2196 u47 47) u59 59),Z3716,(R u82 Z910 82)⟩,⟨(R u87 Z1214 87),Z2376,Z3940,(R u87 Z1214 87)⟩⟩,⟨⟨Z400,Z1528,Z2969,Z400⟩,⟨Z700,(R u98 Z1948 98),Z3395,Z700⟩,⟨(R u18 Z983 18),Z2254,Z3763,(R u18 Z983 18)⟩,⟨Z1268,Z2470,Z4039,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u59 59),(R (R (R Z2670 u50 50) u51 51) u56 56),Z4132⟩,⟨Z528,(R (R Z1630 u31 31) u64 64),(R u127 (R u115 Z3055 115) 127),Z528⟩,⟨(R Z775 u95 95),Z2076,Z3572,(R Z775 u95 95)⟩,⟨(R u18 Z1083 18),(R Z2325 u125 125),Z3864,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1433,(R (R (R Z2776 u50 50) u53 53) u56 56),(R u1 Z211 1)⟩,⟨Z628,(R u115 Z1792 115),(R Z3122 u128 128),Z628⟩,⟨Z811,(R u98 Z2145 98),Z3618,Z811⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2358,Z3917,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1499 u95 95) u125 125),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u39 Z315 39)⟩,⟨Z657,(R u117 Z1886 117),Z3319,Z657⟩,⟨(R u87 Z948 87),Z2207,Z3733,(R u87 Z948 87)⟩,⟨Z1222,(R u127 Z2418 127),Z3951,Z1222⟩⟩,⟨⟨(R u1 Z417 1),Z1534,Z2994,(R u1 Z417 1)⟩,⟨Z721,(R u55 (R u39 Z1970 39) 55),Z3463,Z721⟩,⟨(R u82 Z1000 82),Z2266,Z3794,(R u82 Z1000 82)⟩,⟨Z1280,(R Z2485 u128 128),Z4049,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1390 u95 95),(R u115 Z2681 115),(R u1 Z104 1)⟩,⟨Z532,(R (R Z1656 u95 95) u128 128),(R u127 (R u115 Z3062 115) 127),Z532⟩,⟨Z780,Z2091,Z3579,Z780⟩,⟨(R u82 Z1107 82),Z2330,Z3874,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1446 u76 76),(R u117 Z2787 117),(R u65 Z233 65)⟩,⟨Z634,(R u34 Z1813 34),(R (R Z3201 u61 61) u64 64),Z634⟩,⟨Z819,(R u98 Z2157 98),Z3635,Z819⟩,⟨Z1182,Z2365,(R (R Z3924 u12 12) u76 76),Z1182⟩⟩,⟨⟨(R u87 Z332 87),Z1503,(R (R Z2935 u59 59) u61 61),(R u87 Z332 87)⟩,⟨Z666,(R u34 Z1922 34),Z3327,Z666⟩,⟨(R u87 Z960 87),Z2222,Z3741,(R u87 Z960 87)⟩,⟨(R u120 Z1226 120),(R Z2430 u103 103),Z3964,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z440 65),Z1539,Z3001,(R u65 Z440 65)⟩,⟨Z735,Z2011,Z3489,Z735⟩,⟨Z1023,(R Z2274 u76 76),Z3833,Z1023⟩,⟨(R u18 Z1297 18),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z4056,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1395,Z2693,(R u65 Z127 65)⟩,⟨Z555,(R u98 Z1736 98),(R (R Z3093 u59 59) u64 64),Z555⟩,⟨Z787,(R Z2112 u97 97),Z3594,Z787⟩,⟨(R u82 Z1115 82),Z2339,Z3896,(R u82 Z1115 82)⟩⟩,⟨⟨Z244,(R (R Z1471 u31 31) u61 61),(R u120 Z2795 120),Z244⟩,⟨Z646,(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),Z646⟩,⟨(R u18 Z890 18),Z2174,Z3680,(R u18 Z890 18)⟩,⟨(R u87 Z1210 87),Z2370,(R (R Z3931 u12 12) u76 76),(R u87 Z1210 87)⟩⟩,⟨⟨(R Z348 u103 103),Z1513,(R Z2964 u125 125),(R Z348 u103 103)⟩,⟨Z670,(R u98 Z1937 98),Z3339,Z670⟩,⟨(R u18 Z971 18),Z2235,Z3758,(R u18 Z971 18)⟩,⟨(R Z1259 u17 17),(R (R Z2459 u47 47) u64 64),Z3979,(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z449 65),Z1545,Z3010,(R u65 Z449 65)⟩,⟨(R (R Z750 u31 31) u47 47),(R u120 Z2051 120),Z3498,(R (R Z750 u31 31) u47 47)⟩,⟨(R u117 Z1058 117),(R (R Z2300 u47 47) u61 61),Z3841,(R u117 Z1058 117)⟩,⟨(R u82 Z1323 82),(R u115 Z2629 115),Z4069,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1341,(R (R u115 Z2645 115) u119 119),Z4123⟩,⟨Z512,Z1606,(R u127 Z3045 127),Z512⟩,⟨(R Z771 u95 95),(R u120 Z2057 120),Z3525,(R Z771 u95 95)⟩,⟨(R u18 Z1077 18),Z2313,Z3860,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1424,(R (R u117 Z2751 117) u125 125),(R (R Z191 u66 66) u76 76)⟩,⟨Z618,(R u39 Z1753 39),(R Z3118 u128 128),Z618⟩,⟨Z805,(R u34 Z2128 34),Z3615,Z805⟩,⟨(R u87 Z1158 87),Z2355,Z3908,(R u87 Z1158 87)⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z300⟩,⟨Z652,Z1852,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z652⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2197,Z3718,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z2377,Z3944,(R u120 (R u87 Z1215 87) 120)⟩⟩,⟨⟨Z403,Z1530,(R Z2989 u50 50),Z403⟩,⟨Z712,(R u55 (R u39 Z1961 39) 55),Z3456,Z712⟩,⟨(R u82 Z997 82),Z2255,Z3764,(R u82 Z997 82)⟩,⟨Z1271,Z2476,Z4040,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1369,(R u120 (R u115 Z2678 115) 120),Z4139⟩,⟨Z529,(R (R Z1631 u31 31) u64 64),(R u127 Z3056 127),Z529⟩,⟨(R Z776 u95 95),Z2080,Z3574,(R Z776 u95 95)⟩,⟨(R u18 Z1089 18),(R Z2326 u125 125),Z3866,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1438,(R u120 (R u117 Z2781 117) 120),(R u65 Z225 65)⟩,⟨Z630,(R (R Z1794 u97 97) u103 103),Z3177,Z630⟩,⟨Z812,(R u98 Z2148 98),Z3619,Z812⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2359,(R (R Z3918 u12 12) u76 76),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z318 39),Z1500,Z2912,(R u39 Z318 39)⟩,⟨Z658,(R u117 Z1898 117),Z3321,Z658⟩,⟨(R u115 (R u87 Z950 87) 115),Z2217,Z3735,(R u115 (R u87 Z950 87) 115)⟩,⟨(R u120 Z1223 120),(R u127 Z2420 127),Z3952,(R u120 Z1223 120)⟩⟩,⟨⟨(R u1 Z420 1),Z1535,Z2995,(R u1 Z420 1)⟩,⟨Z722,(R u55 (R u39 Z1974 39) 55),Z3465,Z722⟩,⟨(R u82 Z1007 82),(R Z2271 u76 76),Z3799,(R u82 Z1007 82)⟩,⟨(R Z1282 u81 81),(R Z2486 u128 128),Z4050,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1392 u95 95),(R u115 Z2682 115),(R u65 Z117 65)⟩,⟨Z550,(R (R Z1657 u95 95) u128 128),(R u127 Z3063 127),Z550⟩,⟨Z781,Z2093,Z3589,Z781⟩,⟨(R u82 Z1108 82),Z2331,Z3875,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,(R u117 Z2788 117),(R u65 Z237 65)⟩,⟨Z637,(R u34 Z1814 34),Z3220,Z637⟩,⟨Z823,(R u98 Z2160 98),Z3637,Z823⟩,⟨Z1196,Z2367,(R (R Z3925 u12 12) u76 76),Z1196⟩⟩,⟨⟨(R u87 Z334 87),Z1504,(R (R Z2938 u59 59) u61 61),(R u87 Z334 87)⟩,⟨Z667,(R u34 Z1923 34),Z3328,Z667⟩,⟨(R u115 (R u87 Z961 87) 115),Z2223,Z3742,(R u115 (R u87 Z961 87) 115)⟩,⟨(R u120 Z1228 120),Z2435,Z3966,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z443 65),Z1540,Z3003,(R u65 Z443 65)⟩,⟨(R (R Z747 u31 31) u47 47),(R u39 Z2013 39),Z3491,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z2276,Z3835,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨(R u18 Z1299 18),(R u117 (R u115 Z2525 115) 117),Z4062,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1398,(R u117 Z2733 117),(R u65 Z128 65)⟩,⟨Z556,(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),Z556⟩,⟨Z791,(R Z2114 u97 97),Z3595,Z791⟩,⟨(R u82 Z1119 82),Z2341,Z3897,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1473 u31 31) u61 61),(R u120 Z2897 120),(R Z272 u2 2)⟩,⟨Z647,(R u98 Z1836 98),(R (R Z3225 u125 125) u128 128),Z647⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2191 u47 47) u59 59),Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1211 87),Z2371,(R (R Z3937 u12 12) u76 76),(R u87 Z1211 87)⟩⟩,⟨⟨Z353,Z1515,Z2965,Z353⟩,⟨Z671,(R u98 Z1942 98),Z3341,Z671⟩,⟨(R u18 Z972 18),Z2240,Z3759,(R u18 Z972 18)⟩,⟨Z1262,(R (R Z2460 u47 47) u64 64),Z3980,Z1262⟩⟩,⟨⟨(R u65 Z450 65),Z1546,(R Z3013 u114 114),(R u65 Z450 65)⟩,⟨Z752,(R u120 Z2053 120),Z3500,Z752⟩,⟨(R u87 Z1063 87),(R (R Z2302 u47 47) u61 61),Z3848,(R u87 Z1063 87)⟩,⟨(R u82 Z1325 82),(R u115 Z2635 115),Z4070,(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
