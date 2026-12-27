import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 133056342933606) (lf 155659) (lf 155659)) (lf 4094009387) (lf 16309199059) (lf 3522871)) (node (lf 113810124955783) (lf 4094074901) (lf 1745053) (lf 3375481)) (node (lf 87421711769739) (lf 1581243) (lf 129758144512170) (lf 113260301500446)) (node (lf 1400995) (lf 13893214411) (lf 1121530463204868280) (lf 12483076154))) (node (node (lf 9597689991) (lf 1360112928808026126) (lf 1745045) (lf 3162443)) (node (lf 1812111379) (lf 12282388631) (lf 1089997568963535010) (lf 105562780467216)) (node (lf 1302559) (lf 12953526449) (lf 62129722695761) (lf 12483584058)) (node (lf 30239724216359) (lf 1712333) (lf 3293443) (lf 131954281152576))) (node (node (lf 2885804043) (lf 132503030849709) (lf 53332287348821) (lf 3539287)) (node (lf 1237015) (lf 66524816023577) (lf 128108608643271) (lf 12482723864)) (node (lf 35736342749213) (lf 56630687948871) (lf 63228563054643) (lf 105564793733166)) (node (lf 8486285992611741450374) (lf 1712209) (lf 3522845) (lf 13825253454))) (node (node (lf 43432789811215) (lf 92487031319405306755432466) (lf 136904298930391) (lf 3506535)) (node (lf 118209782145159) (lf 12550758555) (lf 136904835915977) (lf 102265050841116)) (node (lf 53330676293657) (lf 7047028807) (lf 136905641074869) (lf 113261912113206)) (node (lf 15637881001) (lf 123709085573265) (lf 3162411) (lf 126458870415456)))) (node (node (node (node (lf 1138823) (lf 133056611369066) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 133605092909203) (lf 3440961)) (node (lf 7600842271574514024582) (lf 16443154611) (lf 123159531061404) (lf 3187075)) (node (lf 12550643867) (lf 1532087) (lf 1941613) (lf 15369224222)) (node (lf 10773348927599370633250) (lf 13893197963) (lf 1024059) (lf 131953878499386))) (node (node (lf 11208351879) (lf 792729753094504590) (lf 1540279456911474710) (lf 3440975)) (node (lf 5570224147) (lf 1515577) (lf 893029) (lf 123154966773776)) (node (lf 1288047087694594070) (lf 581699) (lf 1657386792527724592) (lf 13825064995)) (node (lf 56628003266567) (lf 15906480269) (lf 3482023) (lf 13825065027))) (node (node (lf 11476770955) (lf 132504104607917) (lf 66526963769431) (lf 3473761)) (node (lf 47830836387863) (lf 136902151184553) (lf 127558852591782) (lf 14362001432)) (node (lf 53328528793625) (lf 113812943986823) (lf 134156727894226) (lf 123156980039726)) (node (lf 3825541159) (lf 62128917192783) (lf 3473695) (lf 133054732320846))) (node (node (lf 43433863536651) (lf 133603213631667) (lf 9150593986187843240136) (lf 3342697)) (node (lf 963870386419851398) (lf 35738222026805) (lf 132506789159081) (lf 126454307012636)) (node (lf 123708011454623) (lf 14564270279) (lf 66528306077785) (lf 15369420854)) (node (lf 90068884532266470469812234) (lf 132505178579089) (lf 3440943) (lf 136354475212896)))) (node (node (node (node (lf 1335435) (lf 136355548954736) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 7852433491) (lf 3547567)) (node (lf 88520417992841) (lf 1396146674501828646) (lf 193520556703776) (lf 3383707)) (node (lf 12550627475) (lf 1499295) (lf 110016824868412175078228012) (lf 133051511095326)) (node (lf 1417385) (lf 1679437) (lf 8389566573) (lf 12885450816))) (node (node (lf 13356032135) (lf 35737416622121) (lf 118211661586583) (lf 3162451)) (node (lf 10403111059) (lf 35737953558569) (lf 1941733) (lf 133050571571216)) (node (lf 88521357615255) (lf 696397) (lf 132506990739632) (lf 15704809578)) (node (lf 88859811120682653817520134) (lf 1504246261309030414) (lf 3293449) (lf 15435874371))) (node (node (lf 11476885643) (lf 132504104607889) (lf 66526963769429) (lf 3162467)) (node (lf 47830836371475) (lf 4094124075) (lf 62129454243881) (lf 15704342552)) (node (lf 18143888220177) (lf 127008023109831) (lf 2007157) (lf 128654538260526)) (node (lf 7046897705) (lf 62128917192721) (lf 3195173) (lf 14362124374))) (node (node (lf 87420906365067) (lf 8929043885775664726162) (lf 1728715) (lf 3441009)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 9150666052578913616040) (lf 10469998620)) (node (lf 123708011454609) (lf 15638077641) (lf 1693419988130136120) (lf 133053121708086)) (node (lf 129204227498123) (lf 132506252353681) (lf 3162419) (lf 15705350250)))) (node (node (node (node (lf 1006706695) (lf 16644014200) (lf 1006706695) (lf 1006706695)) (lf 26941189316623) (lf 16443416787) (lf 3260741)) (node (lf 7674638247921714299016) (lf 12416639155) (lf 1859683) (lf 10939924496)) (node (lf 33537051025429) (lf 1441187618913452080) (lf 132507057627309) (lf 11678277678)) (node (lf 1876141) (lf 7315529805) (lf 3162371) (lf 12885729344))) (node (node (lf 109962438189190) (lf 62125695688721) (lf 972895731106496662) (lf 3359063)) (node (lf 14161240211) (lf 66524279136297) (lf 1612345848116297798) (lf 10603446296)) (node (lf 720663361889681550) (lf 1876169) (lf 7852679219) (lf 1015843)) (node (lf 127005875364007) (lf 936862535504150670) (lf 3522841) (lf 16643981379))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 66526963769369) (lf 3342691)) (node (lf 118208171532435) (lf 3959775259) (lf 108807751488355205353373736) (lf 1015832)) (node (lf 53328528777233) (lf 963883583378350214) (lf 112434676543674628493180980) (lf 11677958190)) (node (lf 15637749927) (lf 123709085573321) (lf 3326245) (lf 131955757547606))) (node (node (lf 113810124972175) (lf 3557187605) (lf 14094516378) (lf 3539313)) (node (lf 32437673631771) (lf 68723839311917) (lf 130307900334251) (lf 100066161770526)) (node (lf 352291) (lf 15638012041) (lf 136905641107641) (lf 12482797626)) (node (lf 6862972516324592599178) (lf 47834460741651) (lf 3359031) (lf 1015909))))) (node (node (node (node (node (lf 548875) (lf 136354877866086) (lf 548875) (lf 548875)) (lf 3020251149) (lf 133604958691475) (lf 3350935)) (node (lf 113811198697607) (lf 7852236853) (lf 1679517) (lf 3424633)) (node (lf 10671595675) (lf 1581239) (lf 129758144315562) (lf 117658348077086)) (node (lf 1466531) (lf 129206509478091) (lf 136904768684216) (lf 15369453626))) (node (node (lf 11208302727) (lf 11879702699) (lf 1761367) (lf 3244363)) (node (lf 5570207763) (lf 100617327796375) (lf 1089999767986790562) (lf 9664225296)) (node (lf 18144022454287) (lf 12953526433) (lf 62129454063665) (lf 12885426211)) (node (lf 56628003282983) (lf 15906513101) (lf 3326211) (lf 133053792796736))) (node (node (lf 5033287691) (lf 132504104607919) (lf 66526426882133) (lf 3318163)) (node (lf 17044108140563) (lf 136901614297269) (lf 127008828350631) (lf 12885426200)) (node (lf 53328528793629) (lf 98531217821732469624815622) (lf 134706483716307) (lf 11677491246)) (node (lf 8486322021408760414342) (lf 53331750412365) (lf 3359007) (lf 126457662455886))) (node (node (lf 43433863553039) (lf 133602945179827) (lf 136903762043081) (lf 3539303)) (node (lf 819742003734659206) (lf 102816351084699) (lf 136904835915945) (lf 105563585773596)) (node (lf 53330676293649) (lf 5973352521) (lf 1103514964915290292) (lf 117659958689846)) (node (lf 15637749897) (lf 132505178595473) (lf 3244331) (lf 128657893703776)))) (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 16309182611) (lf 3473729)) (node (lf 1187857) (lf 16443187381) (lf 1843297) (lf 3219847)) (node (lf 10671579283) (lf 1532079) (lf 68727060930667) (lf 126454441230366)) (node (lf 1384611) (lf 129206509461643) (lf 942187) (lf 133053390143546))) (node (node (lf 13355835527) (lf 1450033) (lf 1540279456911376406) (lf 3457359)) (node (lf 3422773267) (lf 35737953558581) (lf 958565) (lf 126453501706256)) (node (lf 1288047087694594062) (lf 614467) (lf 1657386792259289136) (lf 14362001443)) (node (lf 56628540137479) (lf 1695823) (lf 3514795) (lf 14362001475))) (node (node (lf 10403045515) (lf 132503030833297) (lf 53332287348761) (lf 3490145)) (node (lf 30238247673863) (lf 864792845495992488) (lf 127008761233574) (lf 15033171992)) (node (lf 35736342749201) (lf 127008023060679) (lf 134156727894194) (lf 11677769774)) (node (lf 3825606697) (lf 53331750412305) (lf 3490079) (lf 136353267253326))) (node (node (lf 25840603750407) (lf 133602945163411) (lf 1008925627905638600) (lf 3244397)) (node (lf 48930482233367) (lf 35738222026797) (lf 136904835670185) (lf 128653330300956)) (node (lf 106113677893777) (lf 15638012103) (lf 66527500640313) (lf 126456051843126)) (node (lf 129204361732267) (lf 132506252353737) (lf 3457327) (lf 15033401440)))) (node (node (node (node (lf 1335443) (lf 16107143280) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 7852466261) (lf 3178821)) (node (lf 97317584773263) (lf 1396146674501828630) (lf 1585320401054597152) (lf 9663873040)) (node (lf 12550627467) (lf 1433759) (lf 132507057873101) (lf 136350046027806)) (node (lf 1482921) (lf 5436448843) (lf 8389566525) (lf 113262583201856))) (node (node (lf 9740205152083120300038) (lf 62125695688745) (lf 118761685926086) (lf 3277139)) (node (lf 12013723795) (lf 35737953558553) (lf 2007269) (lf 136349106503696)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 132506990543024) (lf 16107044899)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 3457297) (lf 15704342595))) (node (node (lf 13624369291) (lf 7084346957107568115856) (lf 53332287332377) (lf 3228003)) (node (lf 30238650327047) (lf 4094124059) (lf 66528037642281) (lf 16107044888)) (node (lf 35736342732825) (lf 118211393151111) (lf 68727597867093) (lf 131953073193006)) (node (lf 11879653543) (lf 123709085573325) (lf 3227941) (lf 15369683030))) (node (node (lf 113809185431691) (lf 1482805) (lf 1728667) (lf 3457393)) (node (lf 1269787) (lf 35738221977629) (lf 1925227) (lf 10603487262)) (node (lf 864779649745649808) (lf 14027399305) (lf 1693419987324829752) (lf 136351656640566)) (node (lf 129205167055019) (lf 8855446076609906966728) (lf 3277107) (lf 16107044965)))) (node (node (node (lf 1543626759) (lf 1360113478899417126) (lf 1777877) (lf 3293509)) (node (lf 7674638256168252850316) (lf 101717107957911) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 10478020867438799962132) (lf 1441187618913452064) (lf 1067481769849749676) (lf 12214255651)) (node (lf 1876149) (lf 14027432139) (lf 3187075) (lf 15369502784))) (node (node (lf 1138699) (lf 62126769446957) (lf 118761685827734) (lf 3424599)) (node (lf 14161436819) (lf 66524279136281) (lf 1612345848116297766) (lf 1335320)) (node (lf 1318945) (lf 1745101) (lf 64329148424243) (lf 1335420)) (node (lf 127005338427527) (lf 114363102478478) (lf 3162395) (lf 1015875))) (node (node (lf 95117487743115) (lf 30240126951443) (lf 123709622509781) (lf 3359079)) (node (lf 118209782145171) (lf 12685107371) (lf 136905372803303) (lf 86871887822876)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 136905641320661) (lf 102266795671606)) (node (lf 12416589993) (lf 132505178595529) (lf 3162407) (lf 133055269191766))) (node (node (lf 113811198713999) (lf 7852171315) (lf 1843413) (lf 3178869)) (node (lf 32437673615379) (lf 68723839311901) (lf 130307900137643) (lf 102265185058846)) (node (lf 417827) (lf 8560262142083443769480) (lf 136905574121688) (lf 113262180548666)) (node (lf 8633859947400709554314) (lf 12470512450370236071954) (lf 3424567) (lf 1876092))))) (node (node (node (node (node (lf 548883) (lf 15436054630) (lf 548883) (lf 548883)) (lf 7315234859) (lf 16309215443) (lf 3375425)) (node (lf 113811198828687) (lf 93091568025198314593337364) (lf 15101239453) (lf 3449251)) (node (lf 10537361555) (lf 1581231) (lf 1062978719843958954) (lf 123155906297886)) (node (lf 1859747) (lf 15772262603) (lf 1024115) (lf 126456320278586))) (node (node (lf 13355786375) (lf 97318524510351) (lf 48934106587159) (lf 3342667)) (node (lf 1812127763) (lf 12282290327) (lf 827491) (lf 113259361976336)) (node (lf 18144022421519) (lf 12953460897) (lf 1657386792527921232) (lf 12886237248)) (node (lf 56628540153895) (lf 1941709) (lf 3350935) (lf 136352327729216))) (node (node (lf 2885902347) (lf 132503030849681) (lf 48934106603545) (lf 3375457)) (node (lf 30238247673875) (lf 136901614297257) (lf 127558852821190) (lf 548888)) (node (lf 18144022437905) (lf 118211393167559) (lf 134706483716275) (lf 113261375242286)) (node (lf 1384489) (lf 62127843434573) (lf 3408159) (lf 128656685744206))) (node (node (lf 25840603750411) (lf 133603213615283) (lf 136904298930389) (lf 3178857)) (node (lf 963870386419851410) (lf 846779546229620890) (lf 136905372803273) (lf 113260167282716)) (node (lf 88521357631633) (lf 7047094345) (lf 1117027413064843444) (lf 123157516910646)) (node (lf 1400875) (lf 132506252353741) (lf 3326251) (lf 131956428636256)))) (node (node (node (node (lf 1335431) (lf 15704490090) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 1089988771796639890) (lf 3506497)) (node (lf 44532435656719) (lf 16443220149) (lf 193520556769360) (lf 3391869)) (node (lf 10671579275) (lf 1532063) (lf 68727060930637) (lf 128653464518686)) (node (lf 1417379) (lf 15772246155) (lf 942139) (lf 136351925076026))) (node (node (lf 11208417415) (lf 35737416622125) (lf 1540278906820018198) (lf 3490127)) (node (lf 5570256915) (lf 31339772813337) (lf 1876195) (lf 128652524994576)) (node (lf 1288047087694561294) (lf 680003) (lf 132507057660081) (lf 14362632278)) (node (lf 88858040197222780681601030) (lf 1504246261309063238) (lf 3547567) (lf 15033172035))) (node (node (lf 11476787339) (lf 106114751733905) (lf 66526426882121) (lf 3514795)) (node (lf 47832447000599) (lf 1531963) (lf 1908841) (lf 1875992)) (node (lf 53328528793617) (lf 118210990497927) (lf 134156727763122) (lf 15369355310)) (node (lf 3288670217) (lf 62127843434513) (lf 3522847) (lf 13825441870))) (node (node (lf 43432789794823) (lf 133603213598867) (lf 1117012018962530504) (lf 3285391)) (node (lf 84626873552489231146975240) (lf 35738222026781) (lf 8855486620552901755048) (lf 131951865233436)) (node (lf 123705863938193) (lf 13490512009) (lf 1693419988130267224) (lf 128655075131446)) (node (lf 102815948431499) (lf 123709085524113) (lf 3506479) (lf 15435874405)))) (node (node (node (node (lf 89070240874630) (lf 136355683172466) (lf 89070240874630) (lf 89070240874630)) (lf 15906218125) (lf 14564368595) (lf 3195205)) (node (lf 6493974569610265067656) (lf 1396146674501730326) (lf 15101206689) (lf 85771570872336)) (node (lf 6862900449933387776138) (lf 864793395251757214) (lf 132507057873069) (lf 10604216350)) (node (lf 1876137) (lf 7315497035) (lf 68727329366077) (lf 117660629778496))) (node (node (lf 110512261177481) (lf 35737416622097) (lf 972895731106496662) (lf 3293523)) (node (lf 14161207443) (lf 66524816023607) (lf 1892455) (lf 9664692240)) (node (lf 10805829775) (lf 1679561) (lf 132506722107568) (lf 16107462768)) (node (lf 127005875314855) (lf 114912858300615) (lf 3522833) (lf 16107044931))) (node (node (lf 13624500363) (lf 8855301943827497320616) (lf 66526963769417) (lf 3260771)) (node (lf 47830836371463) (lf 3959840811) (lf 108807456308923179341512744) (lf 16241279000)) (node (lf 53328528777241) (lf 127007486173319) (lf 68727597867061) (lf 133052584837166)) (node (lf 12416524455) (lf 132505178595533) (lf 3260709) (lf 126458199326806))) (node (node (lf 87420906365063) (lf 3825639475) (lf 1663131) (lf 3482023)) (node (lf 17044376608787) (lf 68723839311925) (lf 7315742763) (lf 10940039198)) (node (lf 1008911880453079196) (lf 15638143177) (lf 136905641238745) (lf 12214829110)) (node (lf 129204361715851) (lf 8855446076609772716176) (lf 3309875) (lf 16241279077)))) (node (node (node (lf 2617368583) (lf 1360113478899417102) (lf 16443449557) (lf 3342661)) (node (lf 7674638256168252850312) (lf 12416639143) (lf 133606435250403) (lf 100065222246416)) (node (lf 10478020867438799962124) (lf 1441187618913386528) (lf 1080994217999302828) (lf 12215148598)) (node (lf 1026919682631073954) (lf 1679563) (lf 3227907) (lf 126456722931776))) (node (node (lf 1006739467) (lf 62126769446953) (lf 118211594469526) (lf 3473751)) (node (lf 46732801187861) (lf 35737953542169) (lf 1612345848116068390) (lf 11677319192)) (node (lf 18144022470681) (lf 125358554317000) (lf 7718330419) (lf 100067235512366)) (node (lf 127005875298439) (lf 114363102445710) (lf 3244315) (lf 117661569302606))) (node (node (lf 1171471) (lf 63225610018867) (lf 136903762043093) (lf 3424615)) (node (lf 118208171532423) (lf 12550824107) (lf 132506789404873) (lf 95667980976156)) (node (lf 35736342700049) (lf 1035945575462789254) (lf 136905641320629) (lf 105565330604086)) (node (lf 11879653513) (lf 114912858284177) (lf 3211559) (lf 136353804124246))) (node (node (lf 113810124955787) (lf 4094107701) (lf 1843405) (lf 3277173)) (node (lf 32437673615371) (lf 106115557073053) (lf 129207851638955) (lf 105563719991326)) (node (lf 811043) (lf 1663051) (lf 136905574121656) (lf 117660227125306)) (node (lf 1417261) (lf 14430150867) (lf 3473719) (lf 128658296356966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131957099724906) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 14430134419) (lf 3408193)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 15101173917) (lf 3539321)) (node (lf 10537361547) (lf 1581215) (lf 129207784521898) (lf 10604027934)) (node (lf 434217) (lf 15772278987) (lf 1024107) (lf 128655343566906))) (node (node (lf 10134610055) (lf 11879702695) (lf 1540279456911474758) (lf 3359055)) (node (lf 3422740499) (lf 828762948696850582) (lf 860261) (lf 117657408552976)) (node (lf 10551681742394114621454) (lf 869298094524989600) (lf 1657386792527921200) (lf 548899)) (node (lf 56628540203047) (lf 1679501) (lf 3449251) (lf 12885917760))) (node (node (lf 5033517067) (lf 106114751766673) (lf 53332287348809) (lf 3440993)) (node (lf 30238650343447) (lf 136902151184565) (lf 127558852821158) (lf 13825064984)) (node (lf 35736342749209) (lf 127007486189767) (lf 133605898215603) (lf 117659421818926)) (node (lf 3288670247) (lf 53331750412361) (lf 3440927) (lf 131955220676686))) (node (node (lf 43432789794827) (lf 133602810945683) (lf 136904298930377) (lf 3211625)) (node (lf 963870385950048390) (lf 1548349) (lf 136905372803241) (lf 123155772080156)) (node (lf 123705863954577) (lf 14027399367) (lf 2039929) (lf 12214640694)) (node (lf 58827831894059) (lf 123709085556881) (lf 3359023) (lf 133055940280416)))) (node (node (node (node (lf 1204363) (lf 133057014022256) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 5973385299) (lf 3522881)) (node (lf 82209907429036952849072140) (lf 1499191) (lf 193520556769312) (lf 3416479)) (node (lf 12550660251) (lf 1499311) (lf 68727060930605) (lf 131951999451166)) (node (lf 1482915) (lf 1053955576194228362) (lf 876603) (lf 12483264570))) (node (node (lf 13355901063) (lf 62125695688749) (lf 119311441748167) (lf 3539279)) (node (lf 5570453523) (lf 66524279136309) (lf 1908965) (lf 131951059927056)) (node (lf 1288046537603203086) (lf 811075) (lf 132506990739664) (lf 15436374118)) (node (lf 88859811084653856798556166) (lf 1504246261309063182) (lf 3178761) (lf 827459))) (node (node (lf 13624270987) (lf 132503030800529) (lf 66526426882073) (lf 3539297)) (node (lf 30238650327059) (lf 4094124083) (lf 66528037642343) (lf 15435874328)) (node (lf 53330676293663) (lf 127007083520135) (lf 133605831098546) (lf 126455514972206)) (node (lf 7046832169) (lf 62128917192781) (lf 3178789) (lf 123159664394326))) (node (node (lf 43433863667727) (lf 6863008549520194945170) (lf 1117015867454554312) (lf 3375473)) (node (lf 84628054252200188107210772) (lf 68723839311931) (lf 9150634525732254580904) (lf 133051376877596)) (node (lf 123708011454621) (lf 14564335817) (lf 1693419988130267192) (lf 131953610063926)) (node (lf 129205167038635) (lf 132505178546321) (lf 3522863) (lf 15704342629)))) (node (node (node (node (lf 1105927) (lf 16241361010) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 1745107) (lf 3227973)) (node (lf 7674566190327676371080) (lf 1396146124410372118) (lf 123709555343520) (lf 86871082516496)) (node (lf 1286173) (lf 1581121) (lf 130307900154029) (lf 11677319203)) (node (lf 1482925) (lf 5167996941) (lf 1711436585663037500) (lf 123158187999296))) (node (node (lf 92368641532038) (lf 62126769446959) (lf 118761685926038) (lf 3342675)) (node (lf 12013756563) (lf 31339772715033) (lf 57731273252903) (lf 10469212184)) (node (lf 10671546511) (lf 1745097) (lf 1990771) (lf 16241279011)) (node (lf 127004935774343) (lf 114363102478534) (lf 3424537) (lf 16241279043))) (node (node (lf 42333143965709) (lf 1466419) (lf 53332287234073) (lf 3309923)) (node (lf 47832447049751) (lf 3959840795) (lf 108807751456828358694338600) (lf 16643981336)) (node (lf 35736342732817) (lf 127008023044231) (lf 66528305913909) (lf 136351119769646)) (node (lf 11342766217) (lf 114912858316945) (lf 3309861) (lf 128657222615126))) (node (node (lf 113809185431687) (lf 4094074931) (lf 14161633435) (lf 3506545)) (node (lf 17044376608779) (lf 35738221912093) (lf 130307900334283) (lf 95668115193886)) (node (lf 319523) (lf 14564270217) (lf 136905641238713) (lf 105565599039546)) (node (lf 129205167022219) (lf 1728595) (lf 3424565) (lf 16242221170)))) (node (node (node (lf 2617434119) (lf 1360113478899384334) (lf 2007253) (lf 3211591)) (node (lf 1204243) (lf 12416639127) (lf 1053968771944571042) (lf 102264245534736)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 1974385) (lf 12482723875)) (node (lf 1368103) (lf 15906480331) (lf 3285391) (lf 128655746220096))) (node (node (lf 1812062219) (lf 62126769446929) (lf 1777753) (lf 3490135)) (node (lf 116560313360530) (lf 66524816023605) (lf 1612345298024710182) (lf 12214255640)) (node (lf 18144022470673) (lf 1630279) (lf 7718199347) (lf 102266258800686)) (node (lf 6715398561535624495238) (lf 113813011087502) (lf 3391773) (lf 123159127523406))) (node (node (lf 25840603766799) (lf 32439284424723) (lf 123709622509769) (lf 3457383)) (node (lf 118209782210711) (lf 12550824091) (lf 132506789404841) (lf 100066027552796)) (node (lf 53328528744465) (lf 1646665) (lf 134706483601589) (lf 12214362166)) (node (lf 15637815465) (lf 132506252353743) (lf 3227943) (lf 14362312790))) (node (node (lf 113811198697611) (lf 7852204085) (lf 1843357) (lf 3252619)) (node (lf 10404224881745549475850) (lf 864795044787683500) (lf 129758144512202) (lf 10603749406)) (node (lf 1368227) (lf 12175328511995280900106) (lf 136905573990584) (lf 123157785346106)) (node (lf 3288703019) (lf 133605092925651) (lf 3506487) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2240dc4050865 0x144240ec6a90472 0x8fc3a044a98952 0x8dc350481f8472) (w 0xeb240fc81f0d36 0x5f425d48218792 0xdbc19e482382ee 0xefc1b383ba904b)) (q (w 0x20a640f852a904f 0x196a415c05f0439 0x1a442e1482d8d22 0x4a4417c6050b87) (w 0x20ce34285e89063 0x20d63f084cf0fd1 0xeea41bc6910c09 0x16b4307483987ae))) (q (q (w 0xc7c2d5860c8c1f 0x1a14341483b8b96 0x19c241fc609107b 0x1312420c6830d0a) (w 0x1a442f34843893a 0x1a0c3428646908b 0x15b2424c493108f 0x170c322484b899e)) (q (w 0x1a02427c12d109b 0x1a0c2b848518d22 0x1a4432246838b4e 0x2156416868090a7) (w 0x215e267884b0972 0x179a42cc5a90cbd 0x21442fc45e7906e 0x214622c86c8906f)))) (q (q (q (w 0xef242dc1d909e1 0xe6c412485d804e 0x19ba42fc3bd0737 0xf7419e48618d22) (w 0x16b42e6486387ae 0x174c33f866a8b9b 0x86a288c1890a22 0x21143374865834e)) (q (w 0x21a622786ca90cf 0x1722435c237063d 0xef2436c5eb0cea 0xcfc213486f867e) (w 0x217e42f83be90e3 0x1aa2414c4cf1051 0x52439c14f0296 0x17c243ac18304da))) (q (q (w 0xad414845f18d12 0x21e6145856490ef 0x134e11984d30a4d 0x21ee1b3836f0875) (w 0x149432dc8610cb5 0xd6c1ea833c90c3 0x21b4095487d86ce 0x524063812c90ff)) (q (w 0x220e143826e9103 0x221618e882f0259 0x1bda443c3df092d 0x192a444c307060a) (w 0x2236306888b8c9a 0x18aa447c31d0922 0xfac24b462b8cea 0x18b6326862c9123))))) (q (q (q (q (w 0x169c2fd48938bda 0x225642684908b4f 0x1c8408281070029 0x1cec00a48978212) (w 0x1c9639280149133 0xcf2390c7210029 0xd441db489b87b2 0x226e23e889a913b)) (q (w 0x17aa44fc88d0639 0x182c10f85eb8b52 0x228e34885f89143 0x1812452c83f0ae1) (w 0x22a614a88a79146 0xa54455c5ab0bfd 0x1a1431d48ad8b96 0x10ac457c5c70c77))) (q (q (w 0x18e634886389163 0x169c2e348b38d02 0x172c4558296916b 0x1c7638e8014916f) (w 0x1f722d6c5ad0bdd 0x17be3ca8763056a 0x1d943b184490ee5 0x22ee31c86449173)) (q (w 0x172a346c68f0d19 0x16ac2f648bd8b56 0x17ca2d5c5cb043e 0x167e2ea82610b3e) (w 0x172e3e9872d0339 0x672396c6130665 0x176239dc7fb0e76 0x152a2d2c1890b4a)))) (q (q (q (w 0x19122ecc4ad0966 0x101c21b48bf908a 0x230e24e85009183 0x189a462c8a10639) (w 0x232632288c78d22 0x204a093c8b5024d 0x1722465c80509b6 0x233e1d888cd8c56)) (q (w 0x23463ec84db0fa9 0x17ea469c8590c79 0x233c09645fb9066 0x21a419c6f70e8a) (w 0x23561de83b7009e 0x1d1c46bc8b10259 0x1a1431448d98dee 0x1c4413486fa91b7))) (q (q (w 0x237638a85850b12 0x237e17782ed0de1 0x238636e82fb0eb1 0x5241dc83b0259) (w 0x12cc2a448e38e32 0x21b409648e5895a 0x21f429a48e7843e 0x7060bf81c090fb)) (q (w 0x23a60e981d90a69 0x14cc298837109dd 0xdbc1ba853491d7 0x23be2d4867291db) (w 0x23c63a384490ead 0x82e10582130a05 0x23ce25883a30a39 0xc7a47ac3550779)))))) (q (q (q (q (q (w 0xfdc23c48f7846a 0x23ee433852691f3 0xe3e23c839d071d 0xcf247ec1db04a5) (w 0xd4c1df48ff87fa 0x37406c80149203 0x2416258851a9207 0x1662483c5fb0441)) (q (w 0x1c2e789098d12 0x13342b7490b8312 0x243e22c8570921b 0xc72488c2b30d91) (w 0x1a489c21d0bce 0xd722ccc59b0b32 0x20dc2b9459b86ce 0x166c1dd4837852a))) (q (q (w 0x105c244459b877e 0xacc15a86d6922b 0x1cf415a8740922f 0x10d619f84349233) (w 0x15c248dc3db0679 0x126427f491d8576 0x243e15d890e923f 0x1282490c1a7097d)) (q (w 0x17f2250c185095a 0x14c28349238b52 0xe1c1df492580a2 0x1340278506924f) (w 0x24ae15a831e9253 0x16a633985a90c15 0x11e2339c2b30d95 0xa4a496c111080e)))) (q (q (q (w 0x49c149492f914e 0x197a093c2bb018e 0x137429749239246 0x219e433821c9263) (w 0x18c2499c22b0a69 0x15442b846318d12 0x18863448620926b 0x238a49bc47b1135)) (q (w 0x11e2042c081010a 0x8d43574939870e 0x85c11b893b8ea6 0x24ee40f893a927b) (w 0x125a49fc19f0529 0xaec3d24941826a 0x25161a383bc9287 0x10f421b836906b5))) (q (q (w 0x117c1a2843a928f 0x252e20284789293 0x87a4a6c6850cb9 0xd441df48fb91f6) (w 0x254602583ba929f 0x1b8a4a9c47d0679 0x106c19e42f185e2 0xe8443d843712ab)) (q (w 0x255e1a283b690f7 0x13ba4acc369086d 0x256e297853303be 0x116e22d845f0679) (w 0xcf24aec3530879 0xda419e495f88ce 0x160c145856292c3 0x11ec4a949638af6))))) (q (q (q (q (w 0x259e186877692cb 0xa524b4c44f0ae1 0x13b24b5c4bd1246 0x25b62bd857f03c2) (w 0xeda433c8670a51 0x1aec00a496f87be 0x25c62d382928d77 0xccc00389090c25)) (q (w 0x96412f890a8c27 0xa36146856484b3 0x52484c417086d 0xfac19e418b8316) (w 0x25d624c854a92e7 0xcec23683a1092d 0xacc35e446d866a 0x69c36749778e7a))) (q (q (w 0x127e256849e92f3 0xd60ca80350679 0x123a4bdc0b501cd 0x193433b489f913e) (w 0x25f620284368cef 0x25fe200841f0a91 0x123a4c0c387076d 0x7842bf49838896)) (q (w 0x256421e41e18af6 0x229e453831e92b3 0x261639e805f0d39 0x14e42cfc59f0311) (w 0x22bc214498784f6 0x213424749898252 0x26361ce84789317 0x12824c7c0c90251)))) (q (q (q (w 0xd9c26444c38986 0x12742a4499186e2 0xa4c45a812c9327 0x265e17d831a932b) (w 0x146a452c8a50635 0x2324246451b874a 0x941b680389333 0x267626d85349337)) (q (w 0x267e21588bb0925 0x15cc11584cd0a69 0x257a4d0c2c1063e 0xf944b9446588ca) (w 0x257e426849287cb 0x3e409449738256 0x116442485729347 0x4fc35b4849899e))) (q (q (w 0xd4421e49a58d26 0x25460298950934f 0x192a4d4c0790779 0x10143aa464b8cee) (w 0x52435e46778b0a 0x124c46483ac9357 0x22ae455863e935b 0x4a445ac8b50525)) (q (w 0x26c606686bc935f 0x26ce21488af0259 0x35c458c8b10251 0x26de26f84c6936b) (w 0x1af24dcc3c70925 0x1bda4ddc69b02be 0x187419949ab9356 0x14740db89b68c3b))))))) (q (q (q (q (q (q (w 0x220c2bf41b7833a 0x17e642985f8936f 0x1d02429c293091e 0x218425c49bd9112) (w 0x1d04177873e90c3 0x2706180873e937f 0x270e39e82bb0d79 0x18fa4e2c44b0d79)) (q (w 0x7dc43a463f8c9a 0x271e2c4873e8c9b 0xd6c059838b0029 0x1bda4e4c433086e) (w 0x183c4cb49cb861a 0x184430049cd8c9e 0x10cc01784368c03 0xeec01583b6939f))) (q (q (w 0x274e4e2874693a3 0x25741a98027077d 0x222418689be93ab 0xc0c4df49d78dee) (w 0xb7c4e349bf8612 0x11e420f854d0eb2 0x276427b897e93b3 0x1494325848c93b3)) (q (w 0x27761ef89d093b7 0x277e4e7835b0865 0x278634d80790ded 0x278e1db89d106b9) (w 0x27644f2c3a50679 0x35c09449d98e9a 0x27a616086bc93cf 0x12e24f5c4010679)))) (q (q (q (w 0x18ec21449ed899e 0xa642bf49ef8c8e 0x131c0ea858293e3 0xa642a549f389c6) (w 0x138c0da84c693eb 0x276420089e493ef 0x185c19949d98e9a 0x131c01883588c2f)) (q (w 0x132a4fdc4c513f3 0x216c26549fd86aa 0x136c2bd485b898a 0x1c6448189aa93ff) (w 0x26ae1be85029207 0x271a500c9970e81 0xe143ac850305c2 0x1d3419e89d9131a))) (q (q (w 0x28161c189e29407 0x271a503c33d1136 0x126425c4a098612 0x283645d848c9417) (w 0x186c1994a0f8856 0x153c14485648c37 0x54c18d4a118a92 0x246418d4a138582)) (q (w 0x285e0a1848e942b 0x26f60a481611379 0x27860a7816313c1 0xebc50cc8c90921) (w 0x208250ec0611437 0xb2a313c6910c4e 0x44c23c46918642 0x272400a89b7143f))))) (q (q (q (q (w 0x273c2bf80b3053e 0x26da14fc45d086e 0xb7405b841b13e2 0x1cfa4dbc50308f2) (w 0xa4c2c480d71396 0x1cf432f86750bfa 0x133415482990972 0x95c20d857b0afe)) (q (w 0x26dc1c387450682 0x1d3c38c829f0e8e 0x11e417189c6853f 0xa7c3ac42e38a06) (w 0x152424c854d13b2 0x208214fca030ab6 0x35c149465f9332 0x26de20f8a029333))) (q (q (w 0x215a4e3c41b1405 0x133c1e488610b22 0x1af2430c74f0ea6 0xf044d689bd937a) (w 0xb8c1be886112b6 0x1d3c3ab874d0682 0x11ec3a488f10e8e 0xc440cb826e85c7)) (q (w 0x14405b811503f2 0x1204281847905ba 0xb8c3ac4861870e 0x271c430874513be) (w 0xa7c50189d90e32 0x26dc2a484990a9a 0xb8e4e6848e853f 0x1d4a38cc9e90e81)))) (q (q (q (w 0x1972430c74f13da 0x1d4c430882111b6 0x236e06b873c8cbb 0x197a4d8c9b10e79) (w 0xe1c3a283410792 0x10ca32fc47906fa 0x12744bf49b786a2 0xcf24e4c29f138f)) (q (w 0x1d344e489cd870a 0x276414f849d09fe 0x272626d852e853f 0x4aa4f8c2b3063d) (w 0x127a467c061119e 0x5fc0df449f830a 0x158e2598562837f 0x9c2251c1850945))) (q (q (w 0x6040fc42718306 0x7ee0c081fa83f3 0x9ba0e1c17f0385 0x12cc43c426f8306) (w 0x1596259856490f3 0x13c2276c4af09d9 0x12c428e44f1895e 0x13be25784ee8a3b)) (q (w 0x24ea441c1831105 0x1f4042493b862e 0xa3620f828c810b 0x156226ac4a709a9) (w 0xca41a145598956 0xdfe195837e8687 0x135a0f4c17903d1 0x129c26c44d7894e)))))) (q (q (q (q (q (w 0x9860bd826089b3 0xfea0d6c1770359 0x5dc0d843fb865a 0x6be0bb81ae8363) (w 0x261a24dc17d0935 0x340db44ab8956 0x16862d08006836f 0x1a2d1c5a3000d)) (q (w 0x173c0c440078b3a 0x173e2e881888b3b 0x6222e8c5d30311 0x175c0c445d38baa) (w 0xa162fb82848313 0xcca2eac6150665 0x1a3c2df43338c32 0x16de34285b68b7f))) (q (q (w 0x16ca142c6850509 0x18442da45b38cea 0x16e630885b88b6b 0x19422e0c6110b81) (w 0x1a242dd45d78d12 0x176e34485da8b77 0x173a2f0c6890bc1 0x1a2c2ea45cf8d16)) (q (w 0x17de33f86528bab 0x1a2efc67f0bbd 0x19fc2e840078cfe 0x184633f86168ba3) (w 0x174a30ac66d0ca9 0x19b419945d38cda 0x16c632185b08667 0x168230bc6430c69)))) (q (q (q (w 0x190c30d45a18c86 0x179630185e48c33 0x522d1c6030b45 0x63c00a417f82fe) (w 0x6160c28014831f 0x520c0c1810029 0x63400a41838306 0x180e37a8014831b)) (q (w 0x5230dc72f0029 0x1cc400a46358e6a 0x5634c80148c87 0x672006c00d0339) (w 0x4c0ce40118022 0x1294197849a8027 0x126e25684a2833b 0x12aa146c4b30519))) (q (q (w 0x12c40db44a382f6 0x12ae46984b8836f 0x19463a689eb053d 0x194e22684430c31) (w 0x19561dd804d11c5 0x14d2336c1bd04dd 0x2414108819109de 0xa6e14d888289df)) (q (w 0x60a33ac49f0a91 0xc6a33fc011001a 0xe94299468585da 0x1bdc188873c8d13) (w 0x2362345c0c9019a 0x16842fa468f80c2 0x15c445984288beb 0x1bd61c089e28d33))))) (q (q (q (q (w 0x1cbe2a584190a9d 0xecc398c8cd0255 0x22ce09586f68e6b 0x14bc29a82111209) (w 0x1d3423d833c91a7 0x261e17c85a491b3 0x27ae40f88e10639 0x1962501c55b13fd)) (q (w 0x1340fd4a218b46 0x21c61fb88709447 0x20fe18f883f0ae5 0x14cc297822b099a) (w 0x4c00688e2944b 0x1cc41d74a278022 0x25d612b89748e63 0x236e444830311b5))) (q (q (w 0x1d64514c5870ea1 0x28b619285349457 0xeb2517c47d11b1 0x33434c4a31867e) (w 0x28ce4f4831e8d33 0x10ca51ac15d0d79 0x83428e4a319462 0x13fc51cc507146f)) (q (w 0x28f6060843a9477 0x5fa51fc5090a49 0xaec34c4a418052 0x3240a289b28d33) (w 0x199c26a4a43889e 0x13c47146678b9e 0x10ac02e886e948b 0x273c05888e290df)))) (q (q (q (w 0xcfc4934a47886e 0xa4c29d85709493 0x1bdc0308a429497 0x2682521c1690d7a) (w 0x171c2e1883d0c0a 0x43408588e2949b 0x29462c28758949f 0x28ca51dc3871475)) (q (w 0x4ec0b78741103e 0xac21e4a3382da 0x2956266852e94a7 0x109a513c74d144d) (w 0x137426248bb9176 0x131252cc34b14af 0x127452c4a5b8696 0xdac1b3852e94b3))) (q (q (w 0x297e128853494bb 0x13fa530c49d1421 0x9fc2ac4a63893a 0x168a13fc56d0ae6) (w 0xec41d680430036 0x2984438884294cb 0xcd419b84dd11a6 0x10ac05483fa90e3)) (q (w 0x299431b4a67884e 0x109c21580a907f6 0x276426e88428153 0xa7c1af833294d3) (w 0x109c53383f70c66 0xcce3aa87430e96 0x238a319c33f1085 0xe1427f4a67820a)))))))) (q (q (q (q (q (q (q (w 0xdfa536c51314d7 0x29be1d883ad0086 0x10f420e836908dd 0x19a2237c0db0a9a) (w 0xe143284a718b4a 0x29a426e8a6314e7 0x25c34d4a759086 0xf2c09d8049009a)) (q (w 0xd3c246848f11c6 0x2764323836d06ce 0x109c53185070c76 0x12741fb840b08e2) (w 0x41c244436d867e 0x22342474a779296 0xa7a53dc31b14f3 0x29f63a68a61066e))) (q (q (w 0xd2c42183750865 0xcdc53b4a7f853e 0x101414f838d066a 0x2a06083894a94ef) (w 0x1892541ca510ea9 0xcd428e4a6594ca 0x298c28389d9041a 0x298c5348a85893a)) (q (w 0x1d1c53e847106da 0xdac263436d91e2 0xdb45414a698996 0x27be4f7848e86db) (w 0x12e21b6c36d1455 0x284424c84f714aa 0x161c3a8829f066e 0x7ea52ac74d0eb2)))) (q (q (q (w 0x212a543c20d00aa 0x20f405484270822 0x191432388c70c72 0x10461a083c9091a) (w 0x26b2504ca090eb1 0x1bdc0a78a250782 0xc0418687411232 0x1d5c3a68a1109ee)) (q (w 0xd041be829f066e 0x1d3c20887531412 0x1d1c478853706da 0x11e43a187170eae) (w 0xcd419b84890212 0x2a0c2c38751053e 0x1d642c4873f0916 0x1b7450b86f68823))) (q (q (w 0x123a48cc109021e 0x18ec32389ad937a 0xd0420883f7084e 0x23c43a3836d0e9e) (w 0x1046060843c86db 0xd5c21d4a17867e 0x2a2644a8128944b 0xa4a545c5890eb1)) (q (w 0xdd42974a8d8a72 0x13dc52e843306de 0x284424481091296 0x1d4414f8335066e) (w 0x122c3a687590b0e 0xaec4244a8f880a 0xcfc21e89030d7a 0x4244a5837d0cba))))) (q (q (q (q (w 0x1d3c50884890932 0x29fc53b8335066e 0x161c39e8751053e 0x1d5c3a687591412) (w 0x1d4c1e484050916 0x2a2c39f8a83151e 0xc043a0436d86da 0xd3c47481be8cbb)) (q (w 0x282624e8a7514d2 0x284a4f5c9eb0e81 0x1974509c6dd11c2 0x1d040ab89ea94eb) (w 0xc044f5c69b0dba 0x1d0450986bc94ff 0x142e28587509517 0x142a547c8430e9d))) (q (q (w 0x207c3a785291086 0xfb41b883671052 0x1472285ca2f0782 0x28cc5454a9183de) (w 0x19043078a749467 0x10fc35e80cd0856 0x28bc1f5849708fe 0xfea53ac3090e7a)) (q (w 0x1b42d184430c6e 0x3dc07a842b085a 0x272c4f380d7025a 0x265c30285c30c72) (w 0x1c5c3a1847f0dba 0x1d5c4e1813b0e7a 0x270e1b687490612 0x1a6c06b844f0d1d)))) (q (q (q (w 0x5a40b886f70d7a 0x29d409d89c30e82 0x1cf4504874f0682 0x1d1c3ab83eb0612) (w 0x162439f85870ea2 0x1d642c28755145e 0x2982347c36d0e92 0x270e3a68a8508e2)) (q (w 0x1af4343860f1425 0x20a2504c43f0ae6 0xf041f689eb0b52 0x125c4f48a088b53) (w 0x270c3a784cf0b52 0x28bc19b875708fe 0x13fa2d4c7410ea6 0x1d42414c5071522))) (q (q (w 0x16143aa85870b52 0x1a3c1b687490eb2 0x1d642c4873f0602 0xf1428685248b53) (w 0xccc2a9884a93d3 0x67432b89e90ca6 0x1d3c1a084cf10c2 0x20b441e88ef1386)) (q (w 0x1814304860b0c72 0x1d5c3a1874b1466 0xcdc2c387510e8e 0x1d642c28755145e) (w 0x1a3c3a9836d0e92 0x29f43a746538b52 0x290c41983f70682 0x1a6c0648061079a)))))) (q (q (q (q (q (w 0x5a40b886f70d7a 0x1d4c2d4813b0ca6 0x161c3aa87510d1e 0x1d5c1d587470b0a) (w 0x16a63ac836d0e92 0x1c643078a35063d 0xfb433c869b103e 0x125c51787410a16)) (q (w 0x1d643ab88910ea6 0x16a45418a2f08be 0x291a285c36d0e92 0x252c39f86538226) (w 0x18144168a550b12 0xd2c38c89970e9e 0x11fc21986dd067e 0x1d043ac8757080a))) (q (q (w 0x16a45418a2f08be 0x1d2428584950276 0x1374469449586da 0xd2c430468f866a) (w 0x28442198499067e 0xcdc3ab874d080a 0x1d4c5198605105a 0x28bc22f850b092a)) (q (w 0x1d242d487571506 0x16244e0436d86da 0xcf21b6c75906da 0x28da24ac4830902) (w 0x142e27f8507074a 0x1cb22d4c0dd1449 0x6fa38cca6f0c42 0x20ce26384c50062)))) (q (q (q (w 0x131c4f98583053a 0xc7c154857c853b 0x270628984fe90c3 0xcf24e1c4e50679) (w 0x296a4f4c46308ba 0x3845124a0989c2 0x13141b489fa9427 0x28d620f89629467)) (q (w 0x209251bc4db13fe 0x258a412c41b0742 0x28c2521c33709ca 0x289a518c37d08e2) (w 0xbbc18d4a5583b6 0x1394292875285df 0x3244cf4a5b899a 0x168c3124a758292))) (q (q (w 0x2a4623e84649517 0x236619b833b11b1 0x2a4e27681930ac5 0xa7a4d8c2c51361) (w 0x12741b48a33085e 0xdac2194a959086 0x27cc4194a97853e 0x2a5e2028a969533)) (q (w 0x29ce2708a731509 0xa7254dc40b0a9d 0xdbc347429d893a 0xa6416f826e8d1f) (w 0x4a254ec287016e 0xe8419e4a9f818e 0x118c14f8a289543 0x2a8e541836d080a))))) (q (q (q (q (w 0x18f442c891f0971 0x298c3a78341084e 0x276432883f7070a 0xdd4514891f853e) (w 0x1d1c541843f099a 0x43c32f4aa59546 0x10fc35e8a750dee 0xfdc506842694eb)) (q (w 0xf242c4873f14ea 0x1d3c1a0843f0e92 0xeac5418aa5152a 0x1af2506caa30e8e) (w 0x1a2e21f842b0d16 0x218253ac43f0919 0x289c35e855d02c2 0x8ac52f824f0e82))) (q (q (w 0x14bc29a869b0a2a 0x191c53a83c10796 0x1a2c320863b0c1e 0x1d3c1a08a0d0ea6) (w 0x1d241b683ab152a 0x2a9455187471506 0x25da345c7591452 0xd0454748618612)) (q (w 0xfe45324a0d867e 0x18e41998a6f084e 0x276c322850d118e 0x1c5c3a1848d141e) (w 0xd044e283c90ea2 0x14dc28f8a730e9e 0x2a5c3a384cd0eb2 0x271448f4a738ea2)))) (q (q (q (w 0x2a5c3a384cd09ca 0x247c5398752923f 0x247e3ac85870ea2 0x1d4c1e48a191041) (w 0x153c1be84f714ba 0x21d419f89031296 0xa7c2198437148e 0x1d242028a77139e)) (q (w 0xfe4545837e9207 0x109c021801b0662 0x18e441083b10152 0x12345078645118e) (w 0x53c4e5401b8792 0x1d0c4e2801a9433 0x1d1c50685370e2e 0x1d442c4873f1206))) (q (q (w 0x1a2c48f87590b0e 0x291e541836d0e92 0xeb428a81ef1355 0x19144d888c7144e) (w 0x29524d5c48d141e 0x26c629785350a2a 0x26c41e089c51355 0x1d4c2bd85830aba)) (q (w 0x240c3a38a0d148e 0x162439f85870ea2 0x1d24345891f0eb2 0x289a345c36d1506) (w 0x14142a581ef050e 0xeb425c837d0932 0x28fa481c8c7105a 0x1814305890311de))))))) (q (q (q (q (q (q (w 0xaa41808741132e 0x2a0c51784670afe 0x240e09d836d0d16 0x12e41be84990a09) (w 0x247e463882d075a 0xc043a08977132d 0x1b7409d87590c0a 0x19e430789ea92ef)) (q (w 0x17452d83010132 0xec42848211042a 0xc244bb88c7123e 0x240c2ae8a2703de) (w 0x13ac1bc84cd0eb2 0x2a5c3a38341092e 0x11fc36e84e10e9e 0x2a0c517846706e2))) (q (q (w 0x184a481c68b06da 0xfc07a801d088a 0x263c096842b097a 0x3242e18639105a) (w 0x181443089968c27 0x1d0437b86bd0c26 0xf3434d817102ce 0xd0436e8903078a)) (q (w 0x125c3a3813b08fe 0x16243a8873f152e 0x13841b8874f0b0e 0x1c5c3a1874b099a) (w 0x2a0c517846706be 0x21863ac836d0d16 0x252a481c49d1411 0x18144638a310ca6)))) (q (q (q (w 0xc0409d8741132e 0x11fc1b386dd092e 0x28bc23384051036 0x96c14246538552) (w 0x17440d685a3017a 0x12e425f84d1003a 0x18942fb85df033a 0x143c53787190c46)) (q (w 0x182434685970a1a 0x1d0447089970c0e 0x4ec23f86dd0602 0x1c5c3a1874b092e) (w 0x15ec2a8835f0a6e 0x20b414e874f0552 0x231c1d683b10086 0x1cfc3298747141a))) (q (q (w 0x28bc23385830b12 0x161c3a8836d0d16 0x10e54188610eb2 0xfb434d80611395) (w 0x283446383b10086 0x162439f86530e8e 0x1a2c51784670b06 0x1d642c3875106da)) (q (w 0x2802021ca8310c2 0x4ec23f86dd0602 0x29fa05ec2a9092e 0x181405e83ed08fe) (w 0x119c43085830086 0x162439f836d145e 0x2882021c68b0eb2 0x740ce803f01ea))))) (q (q (q (q (w 0x12f425c812d0252 0x206c21b833f0182 0x184a05ec537080a 0x148405e8747141a) (w 0x170c416868d0b2e 0x23844cb86050c0e 0x1b7437b86bd0e82 0x4ec23f816702e2)) (q (w 0xf141e684970d36 0xa743a780430782 0x154415485870ea2 0x1d2c430857b0b06) (w 0x119c1af87170e86 0xdb43458a83145e 0x26c446940438eb2 0x13942bd85830aba))) (q (q (w 0x1d34021875307ca 0x28bc233833511b2 0x10e1b6868b1506 0x2f61db836913c5) (w 0x11e40798a4f1165 0xcfc02e842707ee 0x6b61db83bb13a2 0x10ea12dc20d03f1)) (q (w 0xcf2142c35310ba 0x1cc471436d8832 0x28d42bd450d80ee 0x148632585288a1f) (w 0x141c2efc04d0775 0xd1c1db45f78716 0x194e1c189c08c27 0x4b2345c847091d)))) (q (q (q (w 0x44c47146dd81ae 0x19dc4a589d50222 0x15ea38bc5890e7e 0x1224084865f0a86) (w 0x2094328833706e2 0x1d340d6850b0742 0x2a143a787530e92 0x6b60218745070e)) (q (w 0x1d1c0d68a190cb9 0x162439f83870e2e 0x193c32285cd0c72 0x10c3a287590e92) (w 0xd1414f41ad9506 0x1d240d689ac8cbb 0x197e201833c835b 0xd541a388e3053e))) (q (q (w 0x6b451547178e9a 0x10142a441ad8eae 0x211e1ce89548e97 0x1d1451483871509) (w 0x217654187590086 0xcdc53b8a670911 0xa7c4ea8479066a 0x28a4430c405070e)) (q (w 0x2a0c3ac80430e8a 0xedc19f83329167 0x154c4ed83c1079e 0x18e441e884b0b22) (w 0xe1c26786450c8e 0x1a6c205850c8667 0xf041e884790776 0x1cfc199848d1232)))))) (q (q (q (q (q (w 0x10c3a283870b12 0x28a43a787530a6e 0x1d6442e88b30e8e 0x6b60d68a830e92) (w 0x161c3a8886113a5 0x6b43ac80430e8a 0x10da0d6c7491506 0x1522199c40901b6)) (q (w 0x1974219450d8ab6 0x102c08884788aa7 0x1d3e1c188388cbb 0x22743a9c39f0a5d) (w 0xeda41cc3d509b6 0x28a41c1829f085e 0x1d344f4846307aa 0x132242ec0430e8a))) (q (q (w 0x15f419f82a9127e 0x11ac066855b0856 0x234a430c7470d7a 0x57c19d869b07c6) (w 0x1a6e3a486bd08d6 0xcf4470c415053d 0x12744218653068e 0xa642a649198e9a)) (q (w 0x156c20a873d0afa 0x193c300846b10c2 0x217424786450c72 0x6b454184db0e92) (w 0x1d1448c868f0d36 0x2a0c3ac885d0086 0x246a235c1ad09b6 0x106c05e869b87aa)))) (q (q (q (w 0x11ac2c38751070e 0x6b4541874d10ba 0x11ae3ac80430e8a 0xcf41ed84e511a5) (w 0xf54142865490bb 0x1d344ec833d0a06 0x19562a9840907fe 0x154a430c3db12ad)) (q (w 0x2a0c51487590cee 0x11ac3ac80430e8a 0x246e26d829c8cef 0x26c248fc3351409) (w 0x24fe2bd85830aba 0x247c49f84e50ca1 0xf6c32849779236 0x10c3a2897707aa))) (q (q (w 0x26ae200854892ef 0x11ac33b89771451 0x11ae3ac81ad1506 0x238c272838b0ca9) (w 0x154c2048285127e 0x1d342a983ff0d36 0x1d143ab843f1452 0x11ac4e987590086)) (q (w 0x6b43ab8a830e92 0x19de0ed853488d7 0x1d5e47180290995 0x1d3419e83ff053d) (w 0x106c4388468927f 0x1d1c0d68a830e9a 0x18e423585671166 0x10fc3a4848f0c8a))))) (q (q (q (q (w 0x10c1c3874492ef 0x1d144bb80bd1452 0x25de45987590086 0x246420a837508d1) (w 0x1a3c234491994fa 0x11a248cc9190836 0x297c4dd48e191c2 0xdd41de89e10e82)) (q (w 0x105433a49ad86d2 0x26b423488e1083a 0x10c3a289771232 0x159c0d68a830e92) (w 0x28a2234c8b308d6 0x22cc23483db11c2 0x10c3a281ad1506 0x11a63ac846b0ace))) (q (q (w 0x195632a8383127d 0xa141de8a45076d 0x102432a83db068a 0x10c3a28a290aa6) (w 0xe7e1cf84ee8aa7 0xef2277c5530eb1 0xcf438b84030eae 0x1d3424e86530bee)) (q (w 0x27643a6895b053e 0xa7c1ea8650853f 0xa7e2b380430e8a 0x28aa2a9c75311a5) (w 0xe7c4ad429f853e 0x275c1888a14873f 0x4b2328c7410dee 0x195644488db10de)))) (q (q (q (w 0x8ac39e89bf0639 0xd24215887d01ae 0x1d143a6833f06d6 0x28a233ac3370086) (w 0x194433a87179302 0x1d3443886550e82 0x10c3a283db0eb2 0x18e432785cd0c1e)) (q (w 0x1d1c2b3848f0c8a 0x13bc14f856711e2 0x2a0c3a48469137a 0x26da0d6c46b035a) (w 0xa7e1a8843b016a 0x14aa234c3a30679 0xd241de446b8c96 0x192e267852a89df))) (q (q (w 0x19461a284090865 0x236444d83690e2d 0x1d643a680430e8a 0x10b232ac1ad145e) (w 0x11e42e383f70c76 0x25443a380d70dba 0xcfc1a2805d0dee 0xeec39e808511c6)) (q (w 0xc2432e89d1076e 0x16243a8873f070e 0x195424b813b0b0e 0x10c3a288d91136) (w 0x1d5451787590e9a 0x10ca021c1ad14a2 0x15f2042c405068a 0xc8c2c141ad883a))))))))) (q (q (q (q (q (q (q (q (w 0x19d606389948cab 0x160a38bc3a50a5d 0x10742b1473f8592 0x1d1624e885a8e83) (w 0x5fe01680b502fd 0x1db23a4c3530875 0x7a23a6c587070e 0x1afa3a8c59d0bc2)) (q (w 0x1afa3a9c773089e 0xb043b9475782be 0x216e24e85068eb3 0xd4c21d841510bd) (w 0x16243ad486f92ba 0x22261f183ba90e3 0x22ce22c82c114f5 0xc6a46cc5e70439))) (q (q (w 0x167246dc2bf05ea 0xcf2470c22d0462 0x1c72471c487090a 0x343b480130022) (w 0x107420a854891e3 0x10760a186de882b 0x105248cc0c90d7d 0x1fc1df493f893a)) (q (w 0x1be4183875c92b7 0x130e29b84c292ef 0x235a4a9c41b12a5 0x1da447848d78192) (w 0x26c0ee899a91e3 0x133c41f499b812e 0x215425e483f846e 0x20f442548558ae6)))) (q (q (q (w 0x12344ed86470b22 0x1cc38e49ad899e 0x127451c49b180ee 0xdd419e49bb94c6) (w 0x127449f8a33137b 0x1c7443a8a9a937f 0x9942ae854a9383 0x39e00780e6938b)) (q (w 0x272e05889510e39 0x14924e9c3470679 0x18b41e283ad072a 0xe56416866f0cc2) (w 0xef20acc1590db5 0x25b24ebc35300ee 0xeda4b1c9631526 0xe8c2fb49d987b6))) (q (q (w 0x10cc0bf843a93b7 0x13340cf883693c3 0xc7a4f5c4c50996 0x2cc0c148a99152) (w 0x11e420b8aa09403 0x2826144826e940b 0x251a506c54f0a92 0x10142a74a15880e)) (q (w 0x1524144854e9433 0x8044854289880a 0xa24137854e9443 0x26344aa4a27880a) (w 0x22a615988a89453 0x131426581d9037d 0xbb40ab831c9457 0x19ce3398764945f))))) (q (q (q (q (w 0x1aa21ebc3d70d51 0x8dc11a87e507c6 0x10dc4ac8a289463 0x141c12d84fe946b) (w 0x28e61a884ca84b7 0xefc1dd83671409 0x29161a5833c947f 0x28aa523c19f1321)) (q (w 0xe1c2834a4f86a2 0x295611c869e94a3 0x296e1be85090a05 0x22a2533c5e10b39) (w 0xe841fa4a73846e 0x27c611b89f087eb 0xa422f3c5e70435 0x141253ac6051146))) (q (q (w 0x1472282c385074a 0xac2654a778426 0xd2c5144a7b8052 0x10ea514c43d086e) (w 0x240734a7d8696 0x29fe20b840c81cf 0x1f82425c44f1095 0xdac1de4a83834e)) (q (w 0x6b2469c3db11a6 0x131c4198a9903aa 0x2a161b5835c835b 0x14ba545c36906b9) (w 0x26f42be4a8f89ca 0x26f613788830336 0x6440ed85350a39 0xe6c1ba857d0596)))) (q (q (q (w 0x140428384b1067a 0x26f416e89c50602 0x10542a585490176 0x1e242c488128737) (w 0x2a4e2c487cc937b 0x1e9a467c3cd119d 0x10bc1ac4a958b12 0x240fa85f71456)) (q (w 0xe6c1d28a6a952f 0x18c03786968737 0x1c0402f86a494d7 0xf342954aa194d6) (w 0x2a0e54187649547 0x1a82552c0d70851 0x2a9e3cb86fd029a 0x1dec38080f90dc9))) (q (q (w 0x2aae063883a9553 0xb2a556c5150a01 0x15fc14388830602 0x152405d839b03c2) (w 0x35c4ca41e18a96 0x2abe1e483ae8737 0x1bf2558c0550a15 0x1c82559c79300de)) (q (w 0x4c3c18011001a 0x340088602956b 0x2ade38480130e12 0x14d455cc3a31209) (w 0x1a2c2b84abb8a62 0x2af653483588d17 0x1e5255fc49d0995 0x131a560c79d0682)))))) (q (q (q (q (q (w 0x20b425d4ac3893a 0xf2c1e887c6958b 0x2b261f28534958f 0x15e621b85790a99) (w 0x38a507c44b141d 0xcf2565c437139e 0x2ada1f3c3e707da 0x1dc3014acd841a)) (q (w 0xf242484acf80e6 0xa2c143854a95a3 0x2b56267852695a7 0x131c262836711d1) (w 0x1cbc19e4ad789d2 0x2b6e26d853095b3 0x2b7637c82b30d71 0x1ae233bc4e70ced))) (q (q (w 0xfbc19e4adf82c2 0x12744fa81e095c3 0x2b8e2c4871493eb 0x1ae2572c5890df5) (w 0x210a573c6db02aa 0x96a574c37506d2 0x6d40d9826f001e 0x15743268ab715d7)) (q (w 0x2bb624e85490a9e 0x2ac605d8ab10c05 0x6d42058a970c05 0x2ac42a5855d156e) (w 0xe8c24e850515da 0xcf41c18a630a2e 0x152a0dac709127e 0x131a54bc5491562)))) (q (q (q (w 0x194c54b8575036a 0x1274384893f067a 0x2ada0dac34706aa 0x12742ae857593e6) (w 0x298c24e89da952f 0x180c1c589bb0716 0x2a5c2a589ff0176 0x6d61aa849d036a)) (q (w 0x298c30183830cbd 0x1c240da820d03e2 0x180a0dac34706aa 0x14141c5833d0806) (w 0x127438481b50a0e 0x131a0dac34706aa 0x145c5768ab709c6 0xcf4282838314c6))) (q (q (w 0x6d42a4855b0aba 0xd1c1aa849d0e12 0x102c2fb8602836b 0xe0c53183a31422) (w 0x100e24e87090676 0x2adc26f8aeb098d 0x141c4dd820d0c9a 0xcf228bc49d14c6)) (q (w 0xd1c0da840312fe 0x6d624e870906aa 0x29a4201ca2906b1 0x1c2455b81f90366) (w 0x6ce02a81b5093a 0x7ac419836b0805 0x2dc05981b30322 0x2c05d826704d6))))) (q (q (q (q (w 0x6ce0da849d0e12 0x9ba2fbc30f03f1 0x10042a4855f11ba 0x180c1a78385067a) (w 0x15424e87090366 0x102430141b385ba 0x102c301465f86ae 0x153c39789cd069e)) (q (w 0x127438480550366 0x102c1c686028367 0x276e449821e91bb 0xcdc1a788dd1421) (w 0x100a54bc49d0e12 0x100e00580b70166 0x27ec0c88aad09e1 0x100c3018357036e))) (q (q (w 0xe3420085490abe 0xcf43978501036a 0x1c240d98505152e 0x157c28b41b3893a) (w 0xcec39783ff0a92 0xd5c32f8a11093a 0x100e0d9849d0e12 0x10042a4855f036d)) (q (w 0x113430845178676 0x29bc21386230886 0x149433788c70c72 0xfdc04c8697079a) (w 0x1c3c2788a1103be 0xe4453683a90746 0x29ec0128517067a 0x1c0c4fd8359099a)))) (q (q (q (w 0x13cc38386ff0e12 0x1c4c0da8701067e 0x141c531820d0a12 0x100a1d4c49d0366) (w 0x141c1d4894b00a2 0x2621d4c49d0366 0x88410d8aa10456 0xf3429a870e8807)) (q (w 0x26434b8a6b0762 0x149657186fa8a2f 0x12740d9850703ee 0x18462058a108367) (w 0x1ae4311c44f0d31 0x6cc30886028d33 0x1c241d48337069e 0x8342ba41b3893a))) (q (q (w 0xd3c46e8a630a0e 0x6cc2ae849d06d2 0x298c2718acc8753 0xcf44e689fb0a0a) (w 0x1274384865f0752 0x6cc2ae855b036a 0x131c0188aec8753 0x298c1068ab709c6)) (q (w 0x14141c281b3093a 0x15742ad8709067a 0x2b92018c49d0366 0x153c018834f10ea) (w 0xc638a849d0752 0xea62a5826303c1 0x24fc4e64575893a 0xa64187857f04b6))))))) (q (q (q (q (q (q (w 0x15242a580bb04de 0x9a40f04611893a 0x180c1a785750c22 0xc42a4854b0176) (w 0xc60d9849d0e12 0xc40f8838d0a0d 0x98c4fb8ab7093a 0x2a621a7c49d0366)) (q (w 0xcf41b484e10616 0x1574137864d0a0a 0x2424e87090ab6 0xd3c0d98031001e) (w 0x6cc24e834f03c2 0x145c449840283c3 0x23cc37b81d303ae 0x8340fa8049156e))) (q (q (w 0x1260cf870103ca 0xc400488dd0a0d 0xd3e24e81e10a9e 0x24a40da833f0091) (w 0x138c263805514c6 0xc41a781f1156e 0x6cc0f0854b0aba 0x23b44f94049893a)) (q (w 0x74c0248513067a 0x298c55b84e3098e 0x15741a7805503e2 0xc40f0854b0e5e) (w 0xc624e87090366 0x12628984dd0679 0x12427883351375 0x152c397855d0367)))) (q (q (q (w 0x298c5158ab704c6 0x2402a81f503e2 0x127426581d90e12 0x180a0dac0311086) (w 0x152c0fc80bb0376 0x7862ae89c50a92 0x99430181bb03f1 0x7c62a4854b0176)) (q (w 0x7840f8855f0365 0x1c2410684fb156e 0x210c24e84cb03b2 0x7e20d9c1b50062) (w 0x86a0fac1b90612 0x29c13085f111c2 0x16b430082950522 0x1bf415a856f0d0e))) (q (q (w 0xb3438386f30602 0x133429b86f703f2 0x9cc0f2819f1086 0x7d437c87130aa2) (w 0x6d40cb81e103e2 0x98e24e80310996 0x180c20486990e05 0x7d437c82630376)) (q (w 0x15442af8a1107ee 0x65c0f081f10e26 0xc424e84cb0e12 0x19b430141e1836a) (w 0x27320fac0bb03e3 0x152c397856509c2 0x298c0da870903ea 0x78455b81ef0366))))) (q (q (q (q (w 0x210c24e84cb03b2 0x9ac51541b38062 0x7c626581f10016 0x7bc0f881b30a9d) (w 0x6d40f08ab703d6 0x210c24e84cb03b2 0xc2c13741b38062 0x23ea0dac1970372)) (q (w 0x26434b8aa10472 0x13340f889290716 0xc4265819f1086 0x6cc28085090a0e) (w 0x299a0dcc6f7093a 0x1040f482af0572 0x180410d821f0522 0x8e429386790b5a))) (q (q (w 0x28ac53d80990d2e 0x6e416682690df2 0x152c12b81b50dee 0xcdc1b883790aca) (w 0x1c1c379871309e2 0x7640cf84cd09e6 0x142401888430996 0x8440fe81970e1e)) (q (w 0x1404282851d042a 0x26aa020c49d0366 0x104270833d0ab6 0x141401888430e12) (w 0x122020c49d0366 0x210c384804112fe 0x12740d985010062 0x2adc133872e8083)))) (q (q (q (w 0x7643848aad0092 0x140401888430996 0x6d6020849d0366 0x6e619b855b0e89) (w 0x6e450884e10679 0x210c38480bb0a92 0x12740d985050062 0x1472020c1b50082)) (q (w 0xcf42708565032e 0x6d4020854b0e5e 0x210c0d985010a0a 0xc6384849d0062) (w 0x10ea020c30f0381 0xe1c1dd41b3854a 0x1e3422786c0836b 0x76622488688373))) (q (q (w 0x76436b844b0fd1 0x1f7442887ce83b3 0x112c3de41d983b2 0xdac4ef41e18d8e) (w 0x112c3f341eb8866 0xa8450441f18daa 0xffc21b85490166 0x1c420fac72f082a)) (q (w 0x33435c42158062 0x99e19a88d284c7 0x2a7a134c4e71575 0xdac2c142a5827a) (w 0x58c382434f8866 0x23c2201c8730d2e 0x125a126c247049a 0x1bc3b044fb88b6)))))) (q (q (q (q (q (w 0x152648c87628a2f 0xbb6176815b111d 0x146a2bac45f12a5 0x100c553451b8962) (w 0x184603c8ace8807 0x2a3a32fc0130cfd 0xce4521466d87b6 0x12625880488cf3)) (q (w 0x28421a7c463069d 0x644134467f91ca 0x1a6619a86f484d3 0x396072800b01d1) (w 0x1bc2074c1611165 0x2ad237ac7eb0286 0x15942a546f78f06 0x9c52947098e5e))) (q (q (w 0x2400581148e8b 0x214606386c08fd3 0x91456448698eb6 0x210c24e89f8848b) (w 0x223e1c38a3e90e7 0x224e3e683cb0d69 0x22ce25784b10a61 0x234e3e683411009)) (q (w 0x13c246ec0550b35 0x2062478c4c714d2 0x135a47dc805099e 0xf343df44d794e2) (w 0x57c35c49198d52 0x1404282851c82bf 0x26ae55e84ca92a7 0x2716004838b0b35)))) (q (q (q (w 0x126e24d854708f1 0x3400880130309 0x10642b149cd895a 0x158e3a987628833) (w 0x273a3a9c41f12c5 0x3d42d14963880a 0xe3450f49f781ee 0x10f41b4895493f3)) (q (w 0xdf423c4955886e 0x2a61a080a89413 0x1c324f1c38713c5 0x16142c387110062) (w 0x113c06688369423 0xb144e648378576 0x6b44b042c58586 0x252a0d6c4db1532))) (q (q (w 0x190a4b0c05100aa 0x1fc40098011001a 0x4c0068180943f 0x1f0c0d387608027) (w 0x294e26d88329487 0x1e1a535c0630f91 0x1b22538c58d0b16 0x25aa54bc0d7018e)) (q (w 0x3243be496b834e 0x152254cc6c10df6 0x5243544549952e 0x69c4734a9f828a) (w 0x1bec063805f1543 0x2a9e360869f0f0a 0x2ac63b981a71005 0x28d255ac3e30a69))))) (q (q (q (q (w 0xdd440d4ab7880a 0xdbc40d4abd86d6 0xe240f54acd86ce 0x153426080b30306) (w 0x107c4bf89631036 0x252c55e833d108e 0x7ae202898d156e 0x2b3e568806f109d)) (q (w 0xa52571c06f0765 0x15444ba4ae581ae 0x25342b788770976 0x12ea4bac83d0b4e) (w 0x8dc18e49239246 0x2bb60a386ca95d7 0x2bbe15981470635 0x239a578c06f0f7d))) (q (q (w 0x2bb43cb4af380de 0x8d402f883a95eb 0x12cc257857a95ef 0x24f440f87a095f3) (w 0x2bee007826e927b 0x2bf636781470e15 0x24be159892f13e1 0x4aa57fc3410761)) (q (w 0x17c3814b0180be 0x261e17a89869607 0x27f222ac4551371 0x152438141bb8376) (w 0x15bc2ca85269373 0x27f60a386c88b2b 0x23d2582c1a70975 0xe1c4e84b0780ee)))) (q (q (q (w 0x1cc1c483ba9613 0x2c3607e85989617 0x15f24eec38713b9 0x13041de4b0f89b6) (w 0x452260c3df0a6a 0xe0c2814b1180a2 0xe142814b138a26 0x12141f34b158a26)) (q (w 0x2b4258cc497162f 0x125a58dc5c30c8a 0x34c2cc4b1d87ce 0x24362a8890c963f) (w 0x4a201ec03d0239 0x25c208ec5c305ae 0x25c609485c7059e 0x2c8619e83dd09dd))) (q (q (w 0x2b22591c11d0525 0xfd41dd4b2589ca 0x194c0d643f5904e 0x13620d6c49d1086) (w 0xd8625d84bf06c2 0x136629988ed13c9 0x23b63be85890fbd 0x28fa128c2511569)) (q (w 0x2c324f2c92900a2 0x33c58f4b0d81f6 0xd860ce8360819f 0x119258fc05d043d) (w 0x1362593c497090e 0xf7c29a44d98836 0x2cae436821c9653 0x141a596c49d1355)))))))) (q (q (q (q (q (q (q (w 0xe1c12d89e593ca 0x8241088502965f 0x14d428c89c29663 0xfa457045198a66) (w 0x172a4e1c51907d3 0xeea570c24f0496 0xdd42bf4b3380f2 0x24c61f78930966b)) (q (w 0x15bc2b984130ab1 0x15661358a9a8827 0x1d722fac5f504c1 0x8d44954a9b8dba) (w 0x1c2de80fe9257 0x16f64368220800f 0xcb4216486d825a 0x2ac2fa4b378652))) (q (q (w 0x22d44f345f582f6 0x17c4424b3981ae 0x161c2c288089677 0x2cf617d86e49013) (w 0x2cea59fc3411241 0xf243574b3b846a 0x1f8a357cac70d4a 0x17e41494ac78b0e)) (q (w 0x2d062c387748bf3 0x14d25a1c44b0d85 0x145c37c4b45849e 0x245c3ac86be8a2f) (w 0x245c4a186c28eb3 0x108c2a482629287 0x2d1e15986d884c7 0x4b25a4c1ef1559)))) (q (q (q (w 0x2d360648b4b80de 0x4a0d6c4db0359 0x93c32f40118022 0x18c48940138496) (w 0x11ac568424f846a 0xbec409446b8792 0x22344354b4f8dda 0x16143ed4b5195a2)) (q (w 0x8842fd887696a7 0x69c4ed8afe8bf7 0x2d56417899693b7 0x160a251c0af0945) (w 0x21ac5a74b5789b6 0x241c14b4b4f8636 0x231c31c80a8920f 0x204c2c388068153))) (q (q (w 0x2d6e2eb88e096b3 0x2d763b082b50f95 0x6e1a084490035 0x1dda5afc55d0af9) (w 0x8240084b618b12 0x1bdc2c78a1e96c7 0x2d962c5880c943f 0x2d9e3bd858f0f89)) (q (w 0x2da6386858f0df5 0x2dae0a1814d0d29 0x1e3a3c3c5890f0d 0x1c525b6c58f0b0e) (w 0x79c4034b6f8dea 0x161c38a4b718f12 0x56434b4b738e1a 0x1bc37d415996d6))))) (q (q (q (q (w 0x29543c44b6b8ef6 0x2dd60a189a294ab 0x1bde37b85890e75 0x16345bbc589102d) (w 0x1e3c2c2878a96f3 0x14244334b7b96f2 0x4fc373486783ca 0x1c2c00d871296fb)) (q (w 0x1bcc37f870f0e06 0x5843d0401b8e02 0x5243614b7f8da6 0x53c56f4b81829e) (w 0x5240a186b695bf 0xf244af414395ce 0x19144c14ae7969a 0x1b945ba8b838b86))) (q (q (w 0x1b960648ae70ef6 0x1bc1e480f912e5 0x1adc36986c70d82 0x235c1a087fe96eb) (w 0x1f1a573c06f15ce 0xc400d46e58dca 0x2da42c7858d0e22 0x11643c6401b8df6)) (q (w 0x2e1602f869e8063 0x2e1e36c84591031 0x1c52018c0310d81 0x1b025c4c6d9169a) (w 0x2e242c486fb169a 0x57a5c4c64f0b9a 0x524349415f829a 0x2fa0afc15f0d2e)))) (q (q (q (w 0xc9a05fc11f0842 0x1e1a08fc16b048e 0xd0446b416b96da 0x112c0a48ae6848f) (w 0x108649489c4864f 0x205a123c06f048d 0x142a3c3c80916ca 0x20322a3c4790a8e)) (q (w 0x2aa2404cb6d02d6 0x2aa6096812900de 0x159243cc41f10f1 0xbf408f4ae7883e) (w 0xbf62c48818823f 0xd4421d4b658f1a 0x2e360fb85069717 0x27e25c7c35110bd))) (q (q (w 0x1cea5c8c78714fe 0x21fc10e4b938b0a 0x2e562c287de90ff 0x2e5e360844b0ef9) (w 0x25404d83730071 0xdce53586b0812b 0x7aa49ec2171279 0xa3c13141eb895e)) (q (w 0x29ae0078b9084c7 0x135a475c8b311d5 0xcdc59244d7894e 0x2cee0a58b3a964b) (w 0x21f257bc14b15ed 0x5ec12c487d9166 0x14660cc851884b3 0x2dea4e1c1991385)))))) (q (q (q (q (q (w 0x22cc26c4a6b94d6 0x270e12589c289b3 0x420adc15b05c5 0x8240fd4011841a) (w 0x1e141a0877a8413 0xb8e22786d8841b 0x79c5b882390d59 0x2dc60dc877c83cf)) (q (w 0x1a525c8c47b07c9 0x269435c4b99828a 0x1c5409e86f0934b 0x2e7609e89a29737) (w 0x2e664d2813d1731 0x1eaa5cfc3cd15fd 0x212c3634b37966e 0x212e3e387cb0f86))) (q (q (w 0x2e863be84490efd 0x5643548b7d0e09 0x2df603f89c482b3 0x2e8e3f584490fbd) (w 0x1df63be8a990851 0x20625d2c5851025 0x4f43734ba78b0a 0x140c11283ba8dcf)) (q (w 0x2ea61ff89de844b 0x2eae22f8acd092d 0x101423e845b13bd 0x1b5409e86ee975b) (w 0x10144bf867e975f 0x1b6c0a886969763 0x1f9a4d2cb99134a 0x1e325ccc77f0b1a)))) (q (q (q (w 0x2e843c64bb38b1a 0x1dfc2c787e2976b 0x2ee60588180976f 0x11ba4a9c18112a5) (w 0xcce204833304d6 0x20fa237c0db1181 0x18d435d883f8582 0x1bf230dc61b0e4a)) (q (w 0x1b62460cb8115be 0xc245bd4bbb8b12 0x1ddc0b086c0977b 0x16240648714977f) (w 0x18e4214877d1776 0x11e41fb848f0c8a 0x23b41888809071a 0x1df624581d90612))) (q (q (w 0x6c5ba83270dc9 0x14c08681070b36 0x10c476877d0096 0x6e24581d90612) (w 0xc4441e8b891095 0x11e41c3848f0c8e 0x153c24f854d0aa2 0x702193c26b0816)) (q (w 0x21e457382a70326 0x153419380b10383 0x6c30d826b0816 0xc2418188ed0086) (w 0xc3c24581d9177a 0xc9e18888c08037 0x153200dc3030036 0x122415086e5883e))))) (q (q (q (q (w 0x41c1d2877d92aa 0x2584472894b0a06 0x186c4048405071a 0x10c18883331182) (w 0x6c5bd848b0606 0x2e1a00dc30f0612 0xc2400d80310b12 0xcce1c3850a8037)) (q (w 0xc7230dc0731389 0xfdc4f745e78bce 0x16343d1484b88f2 0x2dd64c5812a93df) (w 0xc0c1934b8980de 0x6c1848b64864f 0x177e02a85de8037 0x6140c781830e11))) (q (q (w 0x11e41c686ba9777 0x1124476846f08b2 0x2b043c94bc1887e 0x2d4e5a987de9583) (w 0x14ba5e1c3091011 0xd41bd4bc587de 0x2f14129403589d2 0x64c0cb84cd11d6)) (q (w 0x107c2b2856d067a 0x153c2a684f70aa2 0x2eec323826b107a 0x11e45e0838d091e) (w 0x2f0c181898d11ca 0x13a65de83090036 0x8322b6c69b076d 0x15b2106c8d30b12)))) (q (q (q (w 0xcfc1068421095a 0x123c3228639084e 0x2eec476838d0892 0xfdc20584050802) (w 0x108418784e88843 0x2f0c5de801b0612 0x14c025859a8843 0x2dc05c854e89d3)) (q (w 0x4345c48b6891cb 0x163c39048eb81e6 0x23ac5b34b898c86 0x23b42248b8909d2) (w 0x2ec421083090086 0x10845de849f11ca 0x1bc54944e9861e 0x2dd4475c52516d6))) (q (q (w 0x23b44e284490a4a 0x2d9c202877c96cf 0x249428184ad0a26 0x12c028810d020e) (w 0xc240218bbb00a6 0x6c21080f30916 0x153200dcbbd09d2 0x2dc05880b90382)) (q (w 0xc3c5de84210036 0x58c0b086928037 0x6e193801a80a7 0x1fa205cc3e31615) (w 0x28144c041c18622 0x51c3634327870e 0x13a602783bc8843 0xe7e1cf84af0aa5))))))) (q (q (q (q (q (q (w 0x28522a9c51b0a65 0x8dc45040db81b6 0x61451c477d90d6 0xa7e1a8829f13c2) (w 0xa7a450c2631371 0xa7e142889d0716 0x23a41138023037d 0x137429a84c906f6)) (q (w 0x89e3a9896c8047 0x23b23a9c18d12a5 0x6143a94953861a 0x4d609a81b48ea7) (w 0x28ca4dcca451035 0x74c1344a1589b6 0x9a652984db098e 0x291625684b109fd))) (q (q (w 0x1d72529c3a309fd 0x2a843ae4b0b9286 0x2d9e37e8ab30f3a 0x2e2601580270875) (w 0x1a525d8c0c70db1 0x1c1234ac14b0282 0x57e0af86cb153e 0x2a7e3f1814f0f3d)) (q (w 0x1efc3c981630d49 0x1a960a486d882c7 0x1b8c361813d0df9 0x2f160a386b69783) (w 0x2f1e3cf81610da1 0x1b1a4f5c2bb13d5 0x20c25e4c7cb0582 0x1aa25e5caef018e)))) (q (q (q (w 0x14e02986cb02ba 0x10a344c3a10d11 0x2cc43444bcd860a 0x51c3494bcf873a) (w 0x2f4e1f6849697a3 0x25b214dc0b30535 0x31c567496d95f2 0x5045e24bd58292)) (q (w 0x13240d98022978b 0x65425788328367 0xe842974bd7895a 0x2834059854e97b3) (w 0x2bb43824bdb886e 0x4a2460c8c10f2e 0x5c45e94aed915a 0x2f763ac831e97a7))) (q (q (w 0x1b6a5bfc3c916fd 0x2f045e286b902a6 0x2cf659e87cc9783 0x1dba5e2c2bb0d81) (w 0x1a725efc6d30566 0x28725f0c6ab034e 0x105c3724a1d8796 0x2efe5df877e8dcb)) (q (w 0x2f8e17381e505c9 0x25d250ec14d1439 0xc3438a4975856a 0x277a5f3c06f17cb) (w 0x1b0a4efc4170836 0x69c3b74be997aa 0x107c4b64beb8ffe 0x2fbe0a486c097db))))) (q (q (q (q (w 0x2d2a45fc8bf15a1 0x59c24b48ad915a 0xc2c39e4bf187da 0x2fd606388ac97e7) (w 0x2fde36d81570d2d 0x2fe63b2814f0df1 0x10a34ac69517ed 0x17340944bf7861e)) (q (w 0x2ff6183871097f7 0x1be239fc4e70e7d 0x109a450c5491142 0xa6444144ab8956) (w 0x2ffe0d389069107 0x14ca124c2490a31 0x10a28cc5151662 0x59c35a4c018626))) (q (q (w 0x3016457842c9807 0x4b2581cb030d4d 0xe0444e4c0780c2 0x2d5c14584189813) (w 0x115c30e441993fe 0xa2c1654c0b88a6 0x303618387a28517 0x4aa607c88d0925)) (q (w 0x3e45178c11905e 0x304e03983bc945f 0x1dc260ac4d9092d 0x13941b64c178612) (w 0xec21b6c5830afe 0x23345574c1980de 0x307607c812a9837 0x17c595cb2b0259)))) (q (q (q (w 0x30860b086d4983f 0x11400f81c91441 0x4ac10f821d014a 0x9f42e685ad025a) (w 0x7c02285a29443 0x4ac10f821d014a 0x1bc2e188451696 0x2724108899c803f)) (q (w 0x7460e884d6814b 0x183c18f8a210639 0x3bc050812889af 0x308460640a18186) (w 0x1c440a486d49393 0x11fc3f349c99392 0x2ebc5fe4a219392 0x11fc3774a219442))) (q (q (w 0x28843d186d502a6 0x303a4e4c9c90fce 0x17340964a218792 0x124c46483b0975f) (w 0xbec57548c98792 0xebc0f28a5a97fb 0x123a52dcc1f0a52 0x169c5724c0d88b2)) (q (w 0xda44c04c0f8b8e 0x8e4415436f86de 0xc6c0e389869057 0x3243614c21863e) (w 0x309600d87a49847 0x308e6118c05025d 0x10aa613c0f91671 0x64c3a048ab9156)))))) (q (q (q (q (q (w 0x288c00488dc8e83 0x19dc2c148dd83f6 0x288e3ac8b0a8cef 0x2742585c1471699) (w 0x22a2614c33d073a 0x2f2a615c0c7028e 0xd9c2624bcb828e 0x2d743c944c593f6)) (q (w 0x113c064842893f7 0x30b60a3898e96bb 0x1442617c06f025d 0x9f417b81c900ae) (w 0xc7410f808f0a52 0x16d43378bfd10d6 0x18bc463860f0b5a 0xf8c299405782ae))) (q (q (w 0x1446185804285ef 0x4aa2dac7d312c9 0x1e52618c7031606 0xc343814c338602) (w 0xc0447649fd93fa 0x30d44fe8794986b 0x148c24949fd91da 0x18143228573063e)) (q (w 0x148e2e385c3107a 0x30de14e8ae910e5 0x30e64fe8911063d 0x9560c9819704a9) (w 0x160a5afc2c716bd 0x1f7a145c57b0516 0x13d44154c3b8b0e 0x1bc46c4c3d8a52)))) (q (q (q (w 0x30aa46cc23710d6 0xc345814c3f846e 0x310e1e884909883 0x87c622c5ed1116) (w 0x3cc4474c478472 0x1bc09487d70f7a 0x20ec2e1858700ba 0x22844f882b30c0a)) (q (w 0x1f4c3b189fd0d92 0x1e5411b89530e06 0x274a4a9c747186a 0x218c1dd83bd0702) (w 0x254e4a987de93a7 0x9c2624c2b31075 0x228445640bb8176 0x9c63b189fd0e06))) (q (q (w 0x124a13bc2770b3d 0xc2c4a94c4b8792 0x73c333495391da 0x199e18588ec839f) (w 0xa4261ccc390ec5 0x209426c4c4d9222 0x67430a85f2989f 0xa5425d80a704c2)) (q (w 0x3fa30ac1a70522 0x4b4149803f0156 0x1a1c2e686010252 0x23842dd85930ade) (w 0xc6c46d8bdd132e 0x742aa85f48157 0xa4c14a856f007e 0x228c41e8129025a))))) (q (q (q (q (w 0x2ac30286090b86 0xc2c38187471142 0x1eac39587d1061a 0x14dc166876313fa) (w 0x133447687df16a6 0x30d42f787950fba 0x183c470831e8157 0x185413086630be2)) (q (w 0x69c14a8291014e 0x181424c8ac4814f 0x172c18d81ef155a 0x3fe4fe827305ea) (w 0x12ec18f8b5b0339 0x17f445188590c0a 0x1cac3e880ff014e 0x13cc0d382cd13fa))) (q (q (w 0x2ac27388d11222 0x2d4c29b87df099a 0x23b43b189530fb2 0x1f5a053c8ed1866) (w 0x1f7c05380ab8b0e 0x1f5a053c8ed0a22 0x127441940ff9876 0x199c0538b530faa)) (q (w 0xe1c44441ef81fe 0xc34381806f0f7a 0x7bc0d3821f00ba 0x94c61c8605108a) (w 0x23b43b18193032e 0x3fc33387470456 0x30d43ca89530fb2 0x2c0c2d58c3084e7)))) (q (q (q (w 0x27f4172830d01e6 0x19a449583608aab 0x261c4a686050cb2 0x179c0e285e9108a) (w 0x15540f28b6310ca 0x27f439587d1034e 0x2b84353822b0fa6 0x74c26341c58fb2)) (q (w 0x2d4c3ea81ef093a 0x23120f7c0ff014e 0x2b840e282e71882 0x8ac3ec87df13fa) (w 0x14dc13981a70f2a 0x13cc476895316a6 0x1d8c0f78c3501fe 0x313207fc6670e8e))) (q (q (w 0x310410f85e90b4e 0x3fc12b82650026 0x30d43ca81ef034e 0x1d8c11586670e8e) (w 0x254c3ec8b530fa6 0xacc138401391da 0x2ad418687bd0d92 0x14d41e0849081ff)) (q (w 0x254c3ec89fd0c9e 0x1f620e2c013014e 0x29c476895301fe 0x87a07fc7630026) (w 0x3fc35382351882 0x16b43b181a711da 0x23b418081c50f2a 0x14d41f585b481ff)))))))))) (q (q (q (q (w 0x254c3ec80ff0f9e 0x2aea07fc013014e 0x64c0cb8833093a 0x12741b38ad8838b) (w 0x1f7c3e980ab1086 0x7be29a85310746 0x14c43ef85150155 0x4c05389530fb2)) (q (w 0xed432685068157 0x210c24e84c5036e 0x23b40f780ab1576 0x71429a85310746) (w 0x4c10b80ff0faa 0x254c3ec8b53014e 0x4c18587468027 0x107437c401391da))) (q (q (w 0x1a7443180790902 0x1da449b87650eae 0x29e09686f880f3 0x193c2d68a47043d) (w 0x1dbc3b282390922 0x28141ed83d900f2 0x1cc025873d0d3a 0xedc1e0876900fe)) (q (w 0x290203cc3bf00ba 0x281423c89910816 0x153420f88628157 0x61408580b7010e) (w 0x2f5c05584731456 0x153207fc3b7077e 0xcf43f4841f05be 0x2040148991092a)))) (q (w 0xefc055847301fe 0x2ae5eb83b70742 0x98c46288e70df9 0xb9c1808403127a) (w 0x1b745b440ff85ca 0xe2c5ed117a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,163425615864559321056148537350),(6,1026919682631073927),(8,1067478468093370536),(9,14362787926),(10,657604719695413264),(13,9150620989088540336225),(15,8377647825138995449960361045000223),(17,72846304000435343800713398),(24,1116994968679555130),(26,4888595568657767060404891605606545),(30,85835946946058649289744395),(32,1035928530884812934),(33,1425454),(36,8892398125847945208020),(41,123154966519841),(43,3735528645998027023593271840337698645522653198),(60,69823103944627339188592694),(66,1094493471136932041),(74,53198934889708114599313542),(80,708186330525489717430808944659),(82,1121528813870252205),(83,86444911428887246354432014),(84,68623707732133345900019043124610875426),(85,601708682196639440940163252362),(92,132505043869835),(93,1089987120515678387),(94,8486479672687237652682),(95,56826155070416369027793036),(103,117570471175457090184601610),(109,8486470661088258187398),(114,117659959279767),(115,117659959222411),(116,544988885588344857),(127,21925022497986568431016177762122359515141242142734),(142,15237276345301798739990),(143,869295894763380881),(147,299598114081900267279946555406),(154,1058460275534209183),(161,86871888371745),(172,1008893188419747873),(173,4612122915974116999197),(175,123155906691105),(177,8265069192107898028065),(181,15704998013),(191,116009685147786),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,99515601338502),(206,194621209395299),(214,5050921703014810272329389951074478),(215,10847144907794660253702),(216,10847144912192706764806),(217,596757225156459598778295984326),(218,129206576603278),(219,71637378225854510466957447),(220,1116994968142667834),(221,1040455772629491847),(223,819750800968704134),(224,837770146475106439),(225,1035927981128999046),(226,750262392830288314389114388494),(231,2271889873848535090615370587144226),(232,297137347494716231541116469282),(236,136354475982937),(240,963883576465236046),(243,594281947880267333963476230187),(244,10994736881380184383498),(245,133606300901530),(248,1089994262777110615),(250,1094498968695120058),(252,837765199746654346),(253,1053937981860438154),(260,1053939631262097546),(261,129206173802669),(262,1035941176475836487),(266,1058472916629209118),(274,71335294263840300300902575),(275,75264561576132711257145544),(290,72846340947976033335107729),(291,255042247670909137507758366745),(292,9187564032779745763501),(294,7121262966551994310710),(295,23878683284360327426474001),(296,1085495067438227601),(298,1080969475833340078),(300,2028404386284037923462673126735878),(301,8670987639222433071242),(304,11289920815357093109778),(307,1085496166949920910),(308,75264524655623515695136942),(311,837769598330101906),(315,2312442301262406305528384630046738),(319,931043344219167655751412547668),(322,972895730972352647),(324,133605831139509),(325,9187523502581048852648),(326,16645005501),(333,102266997989527),(334,75264598447103960252350638),(335,8671010164919097753807),(338,10551785325185745502233),(354,1121521114201645228),(369,68177841823831),(374,3579028674007930372125),(375,11806479192865622130720),(376,7084252354570109820987),(379,1085497266461343889),(382,16643981371),(403,8670996649171406602394),(409,131957167767759),(417,12027736550504451858438),(423,1121514518809747640),(432,59822521789457141373682874577469112358),(438,75264524628593670587252920),(439,129207180583113),(441,8929151952371149299727),(447,1486246156249423882),(455,1053957775351300234),(458,13245271208861257801798),(461,26296202859679909463449614),(463,74962293200719307437859016),(468,9187577560622870315189),(491,8265082711157211136016),(498,1085492869623087313),(499,1026944424327389329),(500,1085492868750647441),(506,8855446075510126411918),(509,1522279351851835410),(513,1008911880251637793),(520,118211594469399),(521,931043344219167655751412285492),(522,133605831155925),(524,9187568552323835429075),(528,927784408554151967),(538,972895731106103367),(554,12987052816778052313120),(557,1026944424662982860),(562,1121521666642092236),(564,1067478470241165512),(565,4169432588351221137440),(566,1117016417008984224),(567,118761685704851),(586,15302459549),(589,1053967120931905690),(591,15705358563),(592,16242229475),(593,4316911943906366947368),(596,13429788191944845393964),(597,31435871780660690543067206),(608,72846304049984285953097870),(609,124807925784691),(610,8560329705974331482318),(617,13577348635934796931113),(618,13282160193960348811304),(619,71946493676246668789299004826024402958),(620,132505715474608),(628,936862535571259531),(630,1080992019110232232),(631,936862535436583047),(632,1117024664621220008),(637,8412728725739174199456),(642,129207784546474),(645,131957167767754),(646,1121529913046376658),(647,1121529363693338840),(648,1531950),(651,7600878300365559554063),(652,1085496716772851885),(653,15906717868),(654,131957301805228),(656,1589832798117167152),(657,710614156725252678529719926816),(658,12483543070),(675,8966198612939584725146),(676,117659958239255),(681,1085496167016825004),(684,133605830877331),(689,1117010367546597430),(690,136355885252788),(694,8892357580805170086086),(698,125359426838743),(700,75264598357019869989716118),(714,7627097172625338603273428251639856),(716,14351864145614343323654),(717,8486466158039661658246),(718,14315123789751604543522),(719,2312442300355490579888528234397714),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,3449143),(724,1040450275608092807),(726,3547439),(728,3318025),(729,3481873),(731,3449113),(732,3547417),(734,1292558934397468686),(735,3416349),(736,3547421),(737,3383583),(742,3547423),(743,14499591230488700059682),(744,14647165183078376472610),(745,14794739135668052885538),(746,14499591248083033849922),(747,3187043),(748,16309330098),(749,3186983),(751,114363102224523),(752,3186987),(754,3350827),(757,3481903),(760,3186995),(762,282270278373146871828672757766),(763,837770147548979338),(764,1589801458478759958),(765,299601136580997818180438376462),(768,3547447),(769,711649014735487006),(775,3547457),(776,932325396946477086),(777,1040445877025063113),(779,3318099),(780,14942313105852063088706),(781,8671005660219421368459),(782,15052993570294320398402),(784,3187019),(785,4464634531228745654297),(787,15237519564973598654534),(789,3481935),(790,3514703),(792,3187027),(793,1094503917638443079),(794,1080944184179867760),(796,3383639),(797,3449175),(799,3514711),(801,1053922586415644778),(805,13577348635934461657136),(808,8966090515553747280019),(809,1085496717980852429),(810,1121523865061171361),(813,3023207),(814,133604220297363),(815,1026919683100868776),(822,1121528814205788361),(825,1008906378532102201),(826,16926990841650492131713038),(827,9187564043775399035049),(828,1121529364297220297),(831,1117026313418997970),(833,1896081971361808440),(834,11806208973589243494429),(836,16174915760),(837,4464634536726706454560),(838,3416445),(839,1085496168560664777),(840,833265998702715048),(842,711654512695713825),(844,1035945575999725773),(845,1085492868750647503),(850,68176230752287),(855,1080977169931051089),(861,80273610948632),(878,10551929453568162258958),(882,16309199026),(883,8264843959342521901081),(890,1008892086759727135),(891,102266662387880),(900,1117026313418735794),(907,132506722107597),(908,55497419007051623021921723318199173186),(910,819735405792378934),(912,837749804301860922),(914,864771402066083904),(918,14315123807345938333762),(919,133605831123122),(920,24181431311140196295327758),(922,23879015370781403396653070),(925,98967590600828),(927,1121528812863496361),(928,134706416525481),(930,118211594018951),(932,972895730904776839),(933,134156727894231),(934,932356735510749238),(935,1058459725644046478),(936,2150183023526277184971203076702218),(937,1080993112984207494),(940,136351656190009),(958,34154552733070276633559054),(963,1982698),(1012,837756402579759239),(1028,1917114),(1037,133605160050886),(1038,8264925050529462878257),(1039,864786795631353905),(1040,12322934001327489499206),(1041,196819561537571),(1042,15302598865),(1043,113813011112078),(1044,8855495625551522644155),(1045,11142342353119804121105),(1046,3383655),(1047,2629919),(1048,1445673074652561430),(1049,8560329705972183711912),(1050,9150621011627119288416),(1051,4464580488031405129753),(1052,9187564043225576104141),(1053,19647110820264355939139598),(1054,3449209),(1055,299615645461891771488432029721),(1056,3088753),(1057,1094503917638443206),(1058,3383599),(1059,125358889853128),(1060,299615645461932312132019552281),(1061,61056435924611024069853206),(1062,2892063),(1063,1589788262728384526),(1064,837701420219359255),(1065,29319698004843549425926166),(1066,36573843430029008950460454),(1067,36574286196931022469922886),(1068,3481959),(1069,1094503917571096746),(1070,75264524655621865488376012),(1071,8412692695292820635790),(1072,1085485721589465289),(1073,1026937277300465809),(1074,11142297321521979711530),(1075,71635164107590728847581198),(1076,837769590141607959),(1077,11806425149669892284448),(1078,14206428078128464511811598),(1079,8412683685340961161351),(1080,102266796220470),(1081,73450914556265487358607560),(1082,1094477525801844870),(1083,11437526296992653131814),(1084,16645005497),(1085,1026938926635032726),(1086,72846340956976084891861126),(1087,14508844018487257410519054),(1088,10551974489564368805902),(1089,102266997989522),(1090,19647258394216945615552526),(1091,1085491219751624864),(1093,3514721),(1094,2892097),(1095,1058471270650429582),(1096,1085491219751575712),(1097,927820696397815889),(1098,157786428801056),(1099,86322065752122),(1100,80273610948732),(1101,1026944424327389391),(1102,1040449725382910154),(1103,3579064702805016444960),(1104,117659959279639),(1105,3383607),(1106,36574286084320138514333728),(1107,1400655221998616608),(1108,19647073926779507122053142),(1109,1400667868462891030),(1110,195611453197918226425913270294),(1111,2810143),(1112,26599578080260235488083990),(1113,16175112368),(1114,1292563883072307222),(1115,1292563332980850710),(1116,9150593984536427307062),(1117,1589819052812550214),(1118,3514655),(1119,1364652816010436640),(1120,123158188507169),(1121,1094504467595583658),(1122,19647258394225192422604814),(1123,3383631),(1124,34155733468823776454246414),(1125,1121524408642306150),(1126,2744607),(1127,34155069304946488477171729),(1129,1035941172315086919),(1130,62871780463815627174445190),(1131,26599578080260235488075790),(1132,279798327561762288056119066655),(1133,11806479223652350337056),(1134,70730646913613844503167147),(1135,85766269542459),(1136,117269494144196338226946082),(1137,125359426699421),(1138,133605830647955),(1139,14508844000472858901004302),(1140,132505111175335),(1141,927843788423290895),(1142,14362820694),(1143,3481969),(1144,9150666051479267508390),(1145,131957301846188),(1146,1040445877024571527),(1147,11806208971939372072977),(1148,13557252179),(1149,1117019159747502185),(1150,7084382987553988771984),(1151,1026938926702100680),(1152,968387732895285383),(1153,9187573052624927908041),(1154,130307833036972),(1155,16624574905800796888285198),(1156,118761685950614),(1157,2028404384168011861222355525255174),(1158,1693488165703065656),(1159,13872496542762679066649),(1161,19647258394225192691040270),(1162,123159463952540),(1163,136343804387383),(1164,8265069165717538734161),(1165,75264598474127207284015278),(1166,13872496542762075086873),(1167,8671005660219488985293),(1168,13208332681418425950255),(1169,1400676665629884454),(1170,129207784136843),(1171,129206509420686),(1172,129207784038539),(1174,118211057508499),(1175,279794095952431733781381193750),(1176,1085497268072161425),(1177,132506722107441),(1178,1693488158186602552),(1179,125359426773199),(1180,129206710821018),(1181,1080959577744744497),(1182,1080969473349263407),(1183,1094503917571219669),(1184,1013428677374107791),(1185,136352327213111),(1186,1040445877025054862),(1187,8486470663288824971398),(1188,1013428127551529110),(1189,133605092835482),(1190,3449191),(1191,1040449725315760270),(1192,114363102093451),(1194,1026938926634991766),(1195,968388282987135177),(1196,118211594494102),(1197,932356186829086859),(1198,968389382498336903),(1199,1292586425275514912),(1200,133605092581515),(1201,133605160050823),(1202,15302664392),(1203,105563787100218),(1204,13872496542762007986201),(1205,31435871654542306642878486),(1206,9187577558973267247304),(1207,1085491219147604166),(1208,151046518514938761147261861910),(1209,29319698112917294823981070),(1210,1042418959786412277015595376678),(1211,100059853537310),(1212,1035858154019414040),(1213,963886330949066886),(1214,133605160050838),(1215,16309305557),(1216,129206576603334),(1217,1585320400987095065),(1218,6715398548333900587023),(1219,123617277192009961460531234),(1220,26599578134303431016529942),(1221,157786428866592),(1222,14094540954),(1223,10551929440923711389721),(1224,127007620407462),(1225,1099011915513651410),(1226,16926990841650492131688462),(1227,11806479192865420607517),(1228,11437373169657520209951),(1229,7674741838959682371724),(1230,1121528813870252208),(1231,29319698144468883111936022),(1232,7626978365443625745080110658355225),(1233,10551803340134145040406),(1234,86871888756769),(1235,1040449725517127830),(1236,936862535235395729),(1237,8523413693231168536710),(1238,37783396483986388673036368),(1239,16926990841650492131721238),(1240,7637771781922016583734),(1241,26599578134303431016497166),(1242,26599578080272879938953242),(1243,1040450275608510671),(1244,73450766964290252902662348),(1245,8966198612941531087050),(1246,16107651184),(1247,601709892008019875145216278732),(1248,73450582312183234219262006),(1249,1121528812594897041),(1250,8671005660219421343883),(1251,133606435250389),(1252,16241279009),(1253,62871780391747587306209334),(1254,124806650757288),(1255,118761685926023),(1256,114363102478471),(1257,8523422699330978586766),(1258,968389382498762887),(1259,968388282986668167),(1260,1085481323207401670),(1261,255041945181199821217651351566),(1262,1085496717913743495),(1263,1035946126091075784),(1264,972895730300936330),(1265,8671005660219488985288),(1266,8670996659617236861067),(1267,10551929453568162258970),(1268,1121521666105204940),(1269,571996609764109550677863374870),(1270,13208413754460270772294),(1271,133053792387131),(1272,96718234826095207838384153),(1273,1121523315976634537),(1274,9187577560622870356153),(1275,123615100178952994481725446),(1276,129206710657163),(1277,9150512907648506642489),(1278,14362001441),(1279,1121530463808970968),(1280,98416425255046),(1281,9187573055923462799573),(1282,1026935627563204762),(1283,581901340111485295569820836040),(1284,14094123083),(1285,1612413468148555846),(1286,8966135548799832473746),(1287,3579060207452397182998),(1288,127004197232670),(1289,1040450275608289415),(1290,75264524642109967430238414),(1291,118211593429015),(1292,133605831139506),(1293,3579028681705518268430),(1294,436892599530545169),(1295,1053944579467083944),(1296,11843318655411645177888),(1297,136352328237113),(1298,1040450275608019079),(1299,8966135551548611543186),(1300,8523422700980447428758),(1301,8523413684433464967302),(1302,1085495067505336481),(1303,160950038533970314825782403086),(1304,67707557569739948162424879),(1305,8560329705974532849870),(1306,1026938926634582166),(1307,9187568552323835527384),(1308,1040455773166624934),(1309,1080993118353481932),(1310,118761685827607),(1311,1026934528051200142),(1313,8486430115490425069607),(1314,15772459210),(1316,129206508961863),(1317,7626953570371634206016490371997718),(1318,710650428004830577800832614425),(1319,69823804979453883109982342),(1320,129207784562858),(1321,1058470171273437386),(1322,8855274904080005603375),(1323,1085494518957547718),(1324,8966203116541158547657),(1325,33618262202943123606660382536887636438971467309070),(1326,132506990485703),(1327,1085495067505336465),(1328,74962366992199753001500882),(1329,1094504467595583690),(1330,6775144348107096136484854834585618),(1331,11031603344631304355874),(1332,127008761258150),(1333,16242098315),(1334,132506923581645),(1335,100957481266335730660638790),(1336,15704998003),(1337,279794095952418218034696757270),(1338,1445686270402904102),(1339,131957301805245),(1340,176478126538784),(1341,127008760782983),(1342,1040450275608436886),(1343,133055269986450),(1344,1094492920508293259),(1345,8486511180284925698087),(1346,1049465171377447046),(1347,1067481768171782315),(1348,3579028655864109285398),(1349,1035947225669755014),(1350,11437508310082001494038),(1351,1121528814205796553),(1352,136904500322521),(1353,13825065019),(1354,12885426235),(1355,117651435413527),(1356,963872585442344983),(1357,708159737625585710627062800398),(1358,12416606363),(1359,8634085138372831223839),(1360,255032272593907155633241767950),(1361,13577312602188029493265),(1362,12617969311018801094687),(1363,4665414770292381157280229200617504),(1364,5801279234161443803717103689916438),(1365,160949132097932079029763121166),(1366,1085496717980573866),(1367,12322934001327489499150),(1368,9150620988537844391975),(1369,7600923336362504347663),(1371,1094500068206264470),(1372,130307833077932),(1373,1085496168627437740),(1374,133606300901577),(1375,1094503917571063974),(1376,8486466157489234174016),(1377,1094503917638443174),(1379,128657893859424),(1380,8892375604000980631728),(1381,7969961829223346978962),(1382,133605092892873),(1383,34155733428273785071722518),(1384,1585329197751590944),(1385,133605830893749),(1386,13577348635934797389872),(1387,1085494518957547689),(1389,1121528814205984944),(1390,819741997962567710),(1391,86867928686625),(1393,12322780866295170981919),(1394,11437373169657520111647),(1395,16645005492),(1396,1094503917571219657),(1397,11806425149670160719904),(1398,16926990787607296603275286),(1399,11806208974138932191257),(1400,8265069139324829949967),(1401,23878056036510077672480790),(1402,1008911876089978911),(1403,2398328957001978265617),(1404,16711983320),(1405,837769598330101899),(1406,1035914782559445025),(1407,12322888959833724805134),(1408,10551749296938616569873),(1410,13208337187768711438383),(1411,1040445877024596103),(1412,129206576603271),(1413,86441406191734919298015257),(1414,117570471193471488694116358),(1415,1121530463808970936),(1416,6862958997828122402962),(1417,1085496716705767594),(1418,132506923409578),(1419,1026944424125636753),(1420,8412728726285708402833),(1421,1292595221972508704),(1422,8412728726289198088337),(1423,1360165705768886310),(1424,68916594069878398591811719),(1425,1022632166377712273343293677590),(1426,9187564041576979701936),(1427,9187505493131415257245),(1428,1085495068646301872),(1429,14508844018487257410486286),(1430,73450914551752541345202310),(1431,8670996659617236730030),(1432,129206173704365),(1433,936862535503831185),(1434,1121530463271854264),(1435,188030850195478),(1436,26296202859679909463449626),(1437,2398346971400487747601),(1438,927827290380312637),(1439,108202661326189092844003375),(1440,12214689846),(1441,864744460742484032),(1442,1085495067505139857),(1443,68174083465271),(1444,1085496717980688557),(1445,10551893420373096783894),(1446,86441406191725022686732313),(1447,96722920708922994317451296),(1448,34155733428283682287116320),(1450,10588994084000590200861),(1451,1121528813870317752),(1452,16108044400),(1454,12618117929806504124441),(1455,1121529913448865973),(1456,105565599539264),(1457,1026919682966642856),(1458,16644522104),(1459,38219483530618670629929661365341126678),(1460,128655343992862),(1461,7600896314764337471503),(1462,1523819),(1463,1008893188419584033),(1464,1117010367815032890),(1465,15704768542),(1466,3579064684661128249358),(1467,16241279035),(1468,1982523),(1469,1982650),(1470,8671005660219421614219),(1471,8855301899840790323233),(1472,105559626096671),(1473,1292586425208012825),(1474,6862837345655286128655),(1475,136347764138073),(1476,118761685377159),(1477,1040450275608486038),(1478,1058470170803527819),(1479,69823878775441777262977166),(1480,132506453811409),(1481,98967590600819),(1482,14362239062),(1483,963872581348958266),(1484,133055940870240),(1485,711654511353274393),(1486,10551803339584254976022),(1487,100949475365900790123339790),(1488,8265105217604838694970),(1489,1008923972597653593),(1490,16107069552),(1491,16643981427),(1492,73450730016758360065032392),(1493,1094498418939207840),(1494,73450730070807053285834952),(1495,1950076232918024206),(1496,68173412163607),(1497,136351925076083),(1498,9150593984536695742522),(1499,128657894359136),(1500,770200758566076550),(1501,1117026308049682566),(1502,1982647),(1503,1008911882129981473),(1504,105563720744993),(1505,1917111),(1506,837736055037173815),(1507,1053947873035296801),(1508,1117005962520567865),(1509,2398346975798534291481),(1510,1581102),(1511,132506923409581),(1512,648554082684100624),(1513,1013428676904624273),(1514,34155733428278184124866585),(1515,127008962429102),(1516,132506990739661),(1517,73450582442805770187129014),(1518,11807033199941621514272),(1519,1080963973643771961),(1520,8486322008206566809616),(1521,842270997188419627),(1522,12550373406),(1523,842241305341190159),(1524,475403130819014308693727895583),(1525,8855473083357954695207),(1526,9187559539076260077768),(1527,837722860897443871),(1528,1013428676904345745),(1529,102816551452718),(1530,195611453197918226425913270297),(1531,1499182),(1532,8264961087019841667105),(1533,1950076232918056982),(1534,96718677764131256539545629),(1535,31131869222130632009891854),(1536,1302574),(1537,1013398437515722768),(1538,1292580927314640918),(1539,10551893412126692392977),(1540,1040449725382910157),(1541,123314123386405014953541657),(1542,1585333595797717017),(1543,10588822942266880737311),(1544,1445673074652561422),(1545,936862535235281035),(1546,1085491219214500000),(1547,133053457252406),(1548,12322785372643577421855),(1549,10588940058398791647246),(1550,10551803340134145040398),(1551,14508844018487257410486289),(1552,8296297847301297351307029557559328),(1553,475395272247743958994548637710),(1554,74961887183172657987985472),(1555,215419400557778545337688121373),(1556,8412670175095660544135),(1557,2398324453952576544793),(1558,10551929459065653248025),(1559,10551893420373029634070),(1563,616567590478675642387122471086),(1566,7464674484083645453358037196857361),(1567,34154552728566677006180377),(1569,1585329197751205905),(1570,1364652816010051601),(1571,34155733284153649193426958),(1572,160948829608150700196339302414),(1573,12987016787981637378080),(1575,132506453745840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c11081e714a9 0x79c0af81c483cf 0xf6c4c8819f01fe 0x281424d80430026) (w 0x28ac49b885b1296 0x1f4039804b00f2 0x2f5c0558009009a 0x1e61df805d076e)) (q (w 0x2ae22084470c39 0x3fe30286811341 0xcc41fc8a6514dd 0x231c31c80a9084e) (w 0xd0424986450b1e 0x81c140890a8153 0x28407781cd0032 0x71609680f1063e))) (q (q (w 0xef40e6c369108d 0x67425c41e78776 0x244010803683df 0xdec26483bd03aa) (w 0x13841a384970b06 0x504342403788ce 0x7160e2831a8123 0x1dda0eac8310635)) (q (w 0x2022131c78d056a 0x84c28d42719272 0xa0611b821a84e7 0x10ac216840f07f5) (w 0xda65bb878a8663 0xd1c4ec43b7861a 0x21fc169891287f3 0x1076608831c87f7)))) (q (q (q (w 0x1bc1fd82d105b2 0x111e03380ce8883 0x279224dc2370881 0xc041b444c7870e) (w 0x14c64c087c88a37 0xfca2aac3b70e21 0xe1c41343f3890a 0x2b4426b864e890b)) (q (w 0x2aaa2d5c06f046e 0x17c43f45b58566 0x172e1598c168b77 0x179e15a88a710ed) (w 0x17be15981470ce9 0x251230ac3c91091 0x11c1bf464d90c6 0x2b8c1e288d90c4a))) (q (q (w 0x17c473401f803e 0x199e1598294878b 0x7c60c4675818e 0x8dc18f8605118e) (w 0x80413e8750803f 0x239c442883b0392 0x301436e41c99656 0x245423c46a781ae)) (q (w 0x1cae57f87cc8e07 0x1d1e3f081490d9d 0x16143f547578e16 0x1b642c286d48ec7) (w 0x2ae2d180aa8f17 0x1f3e40982370f4d 0x1f465a588cd15c5 0x1abe35789190fc9))))) (q (q (q (q (w 0x16e004805b0129 0x1e3c3788c1d0e29 0x1f562c487ea8fa7 0x1f5e3c285891009) (w 0x2c3a3eccaf91639 0x65c4e1855b0596 0xf341d842cb8322 0x7461b281d08fbb)) (q (w 0x112c1b2c0cd0855 0x226c2778a069093 0x222605b818090ef 0x1f9440e88e70e09) (w 0x10862108700903b 0x21aa453cb8115e9 0x193c56848cd94ea 0x2366224848e91a3))) (q (q (w 0x135a485c4490925 0x274c3e2491180de 0x245641e89689227 0x2466172830b150d) (w 0x42495c3010f3d 0x163c3cf40118962 0x1de400349458eee 0xfc00c81190e3e)) (q (w 0x28407880ef05a6 0x17342dc831b025a 0x262421486410c1e 0x2352077c0c9028e) (w 0x4fc35041199826 0x1a5634a86e30dfa 0x226246ac3011011 0x1faa4a9c6430b0e)))) (q (q (q (w 0x2a7c2c387a7029e 0xde1ec803692d3 0x36a4c4c3391649 0x51c2da40db8016) (w 0x22ce4598c4e8b6b 0x143a02dc19100b5 0x484554450f95f2 0x277e19b89de9343)) (q (w 0x73a4f2c141145d 0xcdc32641cf894e 0x4660048118894f 0xfca01ac3370069) (w 0x2be411343f3866e 0x19360bb8c20844f 0x2cca2d5c14f0b55 0x159c00d4a0787c2))) (q (q (w 0x129e19c84a68037 0xfca01ac3ef0069 0x11fc5e043f38676 0xc345b98969145f) (w 0x10724b4c8d51012 0x127a20ec05f046a 0x101450c843d06ae 0x279c09480130182)) (q (w 0x29064b48bc30f0e 0x1db417d8bcb0da1 0x2f0c3cf880d0dd6 0x1bae404810901e6) (w 0x1e1c24f84730a9d 0x1ad41658aba901b 0x8dc11a87cf1196 0x203425a830b0086)))))) (q (q (q (q (q (w 0x1e9c4048bc30456 0xc7c3c386eb0b0e 0x1e9c4b486d90566 0x1dd452085c30c0a) (w 0x254c5e186eb0b0e 0x3cc40481130222 0x153421f8934901b 0x6ba49ac40512c6)) (q (w 0x113425b81cf046e 0x104c0578aa5085a 0x17cc33e85dd04c2 0x2ce40e385d30b9e) (w 0x24d400980d715ca 0xc7c18d820705e6 0x18144068819056a 0x170c41e85a70c76))) (q (q (w 0x1ce43fc8a410b8e 0x161c3d386f10eea 0x1e1c29b8bc30dd6 0x42407982cd12d2) (w 0x44c0888953002e 0xaec36c40af9012 0x71e46a80ae835f 0x81e21484a30ae1)) (q (w 0x7ea209cb410ed9 0x107c02a8565032e 0xa34172830b08f2 0xa3640487870a9a) (w 0x17d2251cb5d0db1 0x3c44cc827b0032 0xfc06b82bb0c46 0x279c36e82e30db2)))) (q (q (q (w 0x19042e685b90c02 0x206414683f70946 0xb344b487870a6e 0x2f0c20981c71012) (w 0x129c35a40198f76 0x132460f81bf0052 0x2b6c0c883470f9e 0x24640fd8209071e)) (q (w 0x25a40f282db00aa 0xc2c021830101ae 0xcf427084791012 0x2f0c20981c7131a) (w 0x127c3fd854d0ab6 0x1563c380190a9e 0x17403784a70f99 0x1ad449887cf110a))) (q (q (w 0xb9417382731676 0x127c2ad833d00aa 0x25a42a7854d131a 0x2f0c20980d7038e) (w 0x10c3c380190ff6 0x202418087a70616 0x1f3c1f4899c80ab 0x1a9c44288d30456)) (q (w 0x1fec06b87cd00de 0x1cc4a940f18f4e 0x7ee43189d3160e 0x8261de833f0859) (w 0x2214302805d0c72 0x21745ac87cf15d6 0x3c443181fb0d32 0x35c2118b3b0d6a))))) (q (q (q (q (w 0x1e9c18580430ff6 0x2c82078c8090602 0x17c51f86b50702 0x7b40c6886d00ba) (w 0x1fec40288dd034e 0x307a0c6c1e50616 0xfa42a941ed846a 0x1fec11587cf1386)) (q (w 0x1f340fd818c84e7 0x1ad41398b2b00de 0xb9c17281e503da 0xfdc205840101e2) (w 0xc0402187a700aa 0x1e1c3fd80190616 0x71c211880912d2 0x665e1841301ae))) (q (q (w 0x1a644a983490679 0x218c0fd85df077a 0x2cac02e806f0f8a 0x100420587f103ca) (w 0x218c10440558f0e 0x1bc30287c50c72 0xb9c442831d00ba 0xfdc200805505ca)) (q (w 0x108c40489690f0e 0x2f0c20980d7038e 0x15600c85870fe2 0x1fc402e806f1225) (w 0x22145f18b2a81e3 0x107c078849e831b 0x1e1c02a854d0a9e 0x104c0e380d7031a)))) (q (q (q (w 0x161c4b488091786 0xb2c55c40558032 0x1352078cadb133a 0x81c334856f089a) (w 0x2b944cc864d0b26 0x3c440582b50636 0x20241668787096a 0x1e7c3f7841301ae)) (q (w 0x169c41e8b590b0e 0x170c30285c70c76 0x1f1434c836c81e3 0xad41a0843f1016) (w 0x2b943538aa50552 0x25fc0d383f707d2 0x3c424f87fd0a9e 0x4b42e385a70c76))) (q (q (w 0x35c21189690f0e 0x8ac3f88bc30826 0x8dc5ac822d0462 0x642c3879f00aa) (w 0x2464109890481e3 0xf8c17b83bb0702 0x3c402e806f0f8a 0x154115823716b2)) (q (w 0x161c0e388090f3e 0x15640483010032 0x1ab440481ed1255 0x35c00c858700aa) (w 0x3c64b48bc30826 0xb9c1808b3b0f3d 0x1ab407881e505ca 0x35c0e3880900aa))))))) (q (q (q (q (q (q (w 0x642c38bc30826 0x1f8a00cc8090a22 0x116c40589430d16 0x107c4dc843f13d2) (w 0x25a446a80af131a 0x286424f85d90826 0x4c202854d0aa2 0x1563c38bc30032)) (q (w 0x20644a1868b0fd5 0x26e421f89e908b6 0x25a4057898d083e 0x286424f85d90826) (w 0x4c202854d0aa2 0x161c3c38bc30032 0x66404830100aa 0x206202acac70fd5))) (q (q (w 0x2dca057c80b0b0e 0x664048019061a 0x20da078c5510d15 0x3ba0c6c1a7099e) (w 0x306c09640ef889e 0x7ee11681ce838f 0x17d2104cb4b0a21 0x2664179803f003a)) (q (w 0xc6c36e89e715ca 0x7630785cd0c02 0x275a109c64f11b1 0xaec345427390c6) (w 0x245c789e084f7 0x293c51c8a7b06a2 0x209c23483ba851b 0x1fac2c4877e8597)))) (q (q (q (w 0xb8e1a087d085b7 0xbce025804f1409 0xbde416820d0971 0xd260a186e70d95) (w 0xdb63828c0d0e25 0xe3e36082c10f19 0x153a234cafb03f1 0x17d2251c40904da)) (q (w 0x27c50644a784ea 0x98e131875a896f 0x154e28181e510fd 0x1f1a2e7caf10e09) (w 0x1e3a2e9c70f00de 0x177646f86e105f6 0x26022f9ca7f08f1 0x442834623926e))) (q (q (w 0xc44201401189fe 0x1d6c2c687708c9b 0x1b9e0668a0e8cfb 0x160a375c9ef0eed) (w 0x145437b47e38552 0x26242c18a8f03b6 0xce419a84651722 0x1e4a3f7c80909ca)) (q (w 0x183c463831f075a 0x2036248864f0c8a 0x2cfc41bc8710ee9 0xc441d68629129a) (w 0xb6c406840302c6 0xf0456688ed041a 0x14bc021837d0fae 0x2cc446184990cda))))) (q (q (q (q (w 0x92c55682110482 0xaa40ed86f716c6 0x2024272833916f6 0x2a545df41638456) (w 0xc4c292405380a6 0x18c03080430423 0xec431987d680c7 0x1914463806315fe)) (q (w 0x224c3e682418922 0x92e35a880916f6 0x1a6c29a81630b05 0x139419c833706de) (w 0x58c43e452f9012 0x273c481834f0866 0xcd45bd840513d2 0x20242728339066e))) (q (q (w 0xfbc5a286f682c7 0x18a627283371386 0x1a7c3bd83cb0481 0x20245bd824b0b12) (w 0x58c47680530483 0x18a416d84e50a5e 0x14d4190858280a7 0xce419b836f0d36)) (q (w 0x9244e6416389ca 0x27a45668bdb0e7e 0x58c1208013080a 0x14c181830702be) (w 0xcd43f782db0c52 0x20242728339066e 0x2cfc3ba405396f6 0xc4c2c480430f9a)))) (q (q (q (w 0x191424788c1177e 0x109c31e863910b2 0x153424c820d07ee 0x2b4c3eb82db11da) (w 0x118c1b782c3050e 0x15f44fa843f08ce 0x14c2ae8b5f0af6 0x14e5bd84e51012)) (q (w 0x209420d87170911 0x15ec0b1c965092a 0x2cc2120c19b0aba 0x76c37b8199108e) (w 0x2024120857d1166 0x12cc0b141db96f6 0xe945ec41db83b6 0x259424a855b0912))) (q (q (w 0x2dec0ed8af90af6 0xcf45e786f683b7 0x20245bd855b0aba 0x9060ed84e7095e) (w 0x191418f89830d85 0x4e417b813b0c0a 0x39c028804d11da 0x94c18a80b912c2)) (q (w 0x1264162822303f2 0x29b458a822b0642 0x139c2668689179e 0x259416d84db0fae) (w 0x2dec40481db095e 0x1a42073c2a900a6 0x782124c299050e 0x14ca125c48d075a)))))) (q (q (q (q (q (w 0x18b412583c10492 0xdf425c86450cc2 0x24e4381820d05ee 0x10dc05b85150026) (w 0xa1c14c88830cbe 0x14342a684990536 0x15fc073833d0802 0x1f5c24a84e7099a)) (q (w 0x12bc4b282db09b6 0x2dec404824103b6 0x83425540e780a6 0x26341fb88ed0fae) (w 0x7e42ef896100a2 0x29b458a84990446 0x211c412833d1662 0x39c21f841b1166))) (q (q (w 0x76c26684af09b6 0x14e0298b7b1012 0x39e2478b7f0919 0x76e36c85890d81) (w 0x1abc08f80e70f25 0x122c4c1848d02c2 0x20843b0411f8896 0x11e4188837d0ede)) (q (w 0x3241fb85250206 0x18e4424842b084e 0x122408f8645118e 0xcd4029848b0896) (w 0xdc44c0820d066e 0x2af4476836b1012 0x2cd42ae86f709c2 0x47e0ed84eb16f6)))) (q (q (q (w 0x10b419883f7096d 0x282a111cb7b0a6e 0x185c30c8223072a 0x2b44f385248447) (w 0x18c434f833117e2 0x18b438c872d079a 0x198c33083950b9a 0x88c32b819d0972)) (q (w 0x14dc3c087890ef6 0x20dc1af8b6d16f6 0x300c2924241885a 0x18b438c8b9d079a) (w 0x198c33083950b9a 0x88c32b819d0972 0x1fe440987cd0de2 0x10ac22282410b12))) (q (q (w 0x2db45bd8537166e 0x20dc066813b06be 0x11c42a7422391da 0xab4149850b04ae) (w 0x6740d286590b4a 0x12e425e8499094a 0x18f430088591046 0x20dc06682230c82)) (q (w 0x20240298b7b0a6e 0x88e23f88ed16da 0x2684120c3110a49 0x260432082498b9a) (w 0xc3c021836b06e2 0x46c371424b9012 0x16dc07682bd04fa 0x17142e380330b7e))))) (q (q (q (q (w 0x14940b989a10116 0xcc405680a30622 0x19642d285b10c2e 0x6740d181a90cae) (w 0x208c25c84bd094a 0xd7c5b68b7b0a6e 0x10b4181813b03b6 0x28c12486628147)) (q (w 0x8343eb84cd0496 0x2af4476836b1302 0x157437b81fd09c2 0xdd424b813b09d6) (w 0x2024187804306e2 0x32412040a396f6 0x125c11180a3015b 0x76c08f82db08fe))) (q (q (w 0x8343eb8375099a 0xdac40483711302 0x7f42708abd11da 0x2dec59a855d0dee) (w 0x23e421640a389d6 0x1fe42c487808237 0x127425c87d6823f 0x2a520d1c8090932)) (q (w 0x6a60ed8bbf02c2 0x88e3d083c90f25 0x83447684631035 0x20245bd833f1086) (w 0x9261c68a808483 0x160a125ca930ef5 0xf244de42878146 0x76c16d88ed0dce)))) (q (q (q (w 0x14c143846708c6 0xa1e12580a30482 0x191431c80ad0855 0x118c07381db11da) (w 0xb6c2c18303087e 0x92c051824100a6 0x160a056c287106e 0xdbc2c140e788ca)) (q (w 0xce405180e7015a 0x140a051c809066a 0x9bc28e83111622 0x13b405b81930322) (w 0x100420f85810a9a 0x125424e833d0e06 0x2b61c3850b095a 0x10144a58bb9086d))) (q (q (w 0x247c28189d10bbe 0x127405683a50742 0x2dd2056c3870a16 0x1d4c08585250286) (w 0x1744a580f312a2 0x20940f380bd13a2 0x127424a80ad087e 0x2dec1c3850b095a)) (q (w 0xb6c051880900a6 0x2f620d8bec815b 0xa1e3d387cf05d9 0x23ac5b78b1b0fa5) (w 0x26f41e48287060e 0x1624378824b05b6 0x17745e581da850f 0x14943d380f90533)))))))) (q (q (q (q (q (q (q (w 0xc3c1898305106e 0x162437882870086 0x28c2c487fb092a 0x11aa143c0ad00a6) (w 0x1dda161c4d10466 0x10c5fe82c5860e 0x183c370878f0626 0xbb64de8ad10c9e)) (q (w 0x23b2162c9970589 0x1b7406080f3156e 0x20dc5b58acf0256 0x2dec18183050086) (w 0x2b4432785cd0f06 0xbde292824b05b6 0x33c2d0806d0259 0x4aa067c0f701ea))) (q (q (w 0x16740678a89088e 0xc3c41b82ab0312 0xc6c11e823b0086 0x1ddc2ee831d0b56) (w 0x1c7c1e4811f05ee 0x173430786e10ef2 0x92c16d8ad10c9e 0x26f417680cf8a4a)) (q (w 0x76a07bc24b05b6 0x1b8407b815582aa 0x2b41438783092a 0x2b6051805305b6) (w 0x106c20f899312d9 0x20245bd84890802 0x1fec4b2849500a6 0x2c405b857881ef)))) (q (q (q (w 0x10144b0894b0ea6 0x298c4f189d10a06 0x96401e82208477 0x32c16a82d7059e) (w 0xb0c0fe82950522 0x10c0ed873b034e 0xc1416382c9106e 0x180434287a70606)) (q (w 0x193c30785ad0b82 0x16243dd811f15a2 0x8ec12581550552 0xe941d08a630fae) (w 0xb6c05680f7070a 0x2dec24a89650de2 0x1fec02989bd1012 0xc1c292403d8b12))) (q (q (w 0x6a40ed814901ef 0x76a0fec2db02ab 0x19c03685a10186 0x624108812b1512) (w 0xb4c17482eb047a 0x2d4418d831f0086 0x162439c87bb023e 0x173430783c90552)) (q (w 0x3da061cad10c9e 0x20dc02181db17aa 0x30c3d38303060a 0xb6c2c489bd03fa) (w 0x92c01e80a300a6 0x20dc12b8c268187 0xc3c2a7813b0a4a 0x23b423884970626))))) (q (q (q (q (w 0x12744dd84c5053a 0x14c5bd89b909c2 0xcdc19a87fb1012 0xf423380a30552) (w 0x1624061847f0de2 0x18c1e689da81ef 0xc1c35a881f0086 0x1ad20c4cbf10626)) (q (w 0x84609d813f0fb2 0x23b40c48525184e 0x1fec02989bd12aa 0x28c1548337066a) (w 0x1bc401e84670496 0x1f5c2c480c308fe 0x14920c4c47101ee 0x125c09d81331346))) (q (q (w 0x22f412083ad0782 0x17f42ff85770c56 0x30414d82930a9a 0x28c1548b7b0312) (w 0x1bc401e84670496 0xdf42c480c308fe 0xc6c3d3418988e2 0x4740218605060a)) (q (w 0x8f616785890fa2 0x84411e80c703b5 0x8f623383370b12 0x10c3d38157049d) (w 0x2fc418983070d6a 0x15dc120823d0a4a 0x95c16a82cf0a9a 0x2dec1be84710312)))) (q (q (q (w 0x119c12580a30552 0x30c23f86f1007a 0x4c44a541578b12 0x23b420289551756) (w 0x8e403183cd13b6 0x2fc418986b50086 0x1fec02989bd16f6 0x119c12583350b12)) (q (w 0x3dc3eb803d0186 0x206c476413182ae 0x1e9a0abc33f041a 0x233c35a8bd30532) (w 0x4c429280f90422 0x92c19b8053137a 0x55c2c4847f0de2 0xf4061846701ee))) (q (q (w 0x18c3ee413196f6 0x18145f888c70d6a 0x54c24d8b4f0a4a 0xc3c3d381db0086) (w 0x55c09888370606 0x11fc23386f101ee 0x26f45bd824b0186 0x28c154858900a6)) (q (w 0x20bc04840c3807a 0xc8c29287d30f4e 0x1bc424b813b026a 0x16243fd847f1136) (w 0xdbc05182a9066e 0xe1c01e882700ba 0x2aa048c8090186 0x3ec07e80d5079e)))))) (q (q (q (q (q (w 0x4ac0968491091e 0x181430685c31116 0x8fc03d86b48157 0x3de435831f0086) (w 0xe6c4c1811d0c89 0xc0c41b81db1142 0x48405580f70f4e 0x162439c87bb023e)) (q (w 0x2ae476805d0552 0x1f4138840b1131 0x2ac29281030102 0x24416d848903fa) (w 0xe1c1b78827010a 0xcd419b80a30186 0x20245bd8589007a 0x1d4a01ec053137a))) (q (q (w 0x1f413880810816 0x118c0ab40919012 0x231c57f83b111da 0x92c1e48ad10c8a) (w 0x26f45bd805d0122 0x2d4460040ab896a 0x1dea061c3070eee 0x189a061c0c3090a)) (q (w 0x26ec322824106fa 0x92c3eb8ad109c2 0x40c06180910156 0x20245bd8483092a) (w 0xf43c18053137a 0x2ae05682a905b6 0x2b44327860f0589 0x1d4a061c78f0496)))) (q (q (q (w 0x1f404080910216 0x26f44048b7b0186 0x218c24e80bc8123 0x6d41fa88270a16) (w 0x20240298b7b070e 0x30c05ec03d0f06 0x26f405586e10122 0xaa416d803d00a6)) (q (w 0xc1c0d44091815a 0x76a048c2db0122 0x2e0c36e40ab8292 0x21441388ed00ba) (w 0xbdc0ed838706de 0x20245bd8303106e 0x30e16d85250156 0x23b454c884f1305))) (q (q (w 0x225c50481c681ef 0x101404289cf0496 0x2554060846316f6 0x26f45bd80f7080a) (w 0x24429280ab00a6 0x1e0c24a848305b6 0x2a2207bc1db007a 0x19c036809f000e)) (q (w 0x92c39080c10792 0x2141248955139e 0x20245bd8463080a 0x1de438f8053137a) (w 0xb6c04885250156 0x1e0c24a8483022e 0xfc0e24117807a 0x183c2e685b9131e))))) (q (q (q (q (w 0x2a645cb89830c9e 0x76c07b811711da 0xaa43bc871f023e 0x1ddc16d85250156) (w 0x2443c184950186 0xf402989bd015a 0x1dec1e081b481ef 0x255208bcad10922)) (q (w 0x1c841d284050162 0x1cc11d8b971296 0xf04061838700ee 0x45c3bb877b0d3e) (w 0x2b446218491091e 0x2dec3028645132e 0x1e0c02989bd1012 0x149405582a90f1e))) (q (q (w 0x1b8416d80ad0122 0x2a62056c03d01ee 0x4b407980c1156e 0x1e0c061cb7b0256) (w 0xb6c04885250156 0x2b605685c3007a 0x2b402e80bd019d 0x24429280ab01ee)) (q (w 0xf402989bd05b6 0x2f4c5c280428123 0xcc07640ab860a 0x16640c382790b5e) (w 0xa9414980f50bea 0xc3c41b81db018e 0x184033806d0086 0x16dc242824b11d6)))) (q (q (q (w 0x181430485c31146 0x1740558777132e 0x1c7c4048b7b0a6e 0x14941af878f0ef2) (w 0xcc06185248067 0x11fc37080a30552 0x1e0c4b2847d08ca 0x902033c03d0122)) (q (w 0x92c3ee8aa3099a 0x295455380370157 0x2f4c41b80430d3e 0x265c3bb8303060a) (w 0x170c477862b0c0a 0x26f401980670b92 0x11f4232878f00a6 0x28c154847f0dc2))) (q (q (w 0xf43c1809112ca 0x226c4a084848067 0x20dc1818776806f 0x1f5c3ee89db00ae) (w 0xdc44768c370482 0x20245bd84971756 0x1b8438f811f16da 0x92c1e680430472)) (q (w 0x182c47780aa80cf 0x5a43bb899700ae 0x1c7c08f8b6d00ce 0x10c11c86e10f1e) (w 0x1a7c12583cd0626 0xdc125806317e2 0x20240198bf10d3e 0x11ec23f8053137a))))))) (q (q (q (q (q (q (w 0x28c154847d08ca 0xf43c1809112ca 0x1a7c0a881da8067 0x1b84019813b0fb2) (w 0x11fc23e847b08ca 0xce01e87830122 0x66c0ca81990ded 0xf62ae83a8806f)) (q (w 0x1ad2029c149048d 0x1bc202bc69f0b12 0x42031c6e10b12 0x196c4f6403d807a) (w 0x13a4430406795aa 0x2c9a048c3450d36 0xfc41f940a3962e 0x2ae24384fb07ce))) (q (q (w 0x2ac24383e109f5 0x136c0b18a368157 0x2f62c686fa815b 0x1e843ce864b0f49) (w 0x33e12b80188187 0x14a2076c44f01fd 0x10843c940f7846e 0x45e29b867881ff)) (q (w 0x106c2a68a9d0afd 0x1a6c502855b0802 0x239208ec38707b6 0xdbc19e4131893a) (w 0x161c3d341358836 0x16244b341578f3e 0x2a543bb41638f4e 0x61e184803282d3)))) (q (q (q (w 0xdbc4b980f3064d 0x6264c083c1087e 0x1b7406181870eb9 0x193c32485cd11de) (w 0xc9c4ec8491127a 0x1e544c083c1070e 0x188c3cb81891036 0x2d0c4b940c38f36)) (q (w 0x206c3ca80c301e6 0x1e5c02183c10312 0x188c04180771302 0x58c37e879b00ba) (w 0x626014802b157e 0x1b0a0d4c4050e89 0x1bf402e8b4311ae 0x6a4560879502c6))) (q (q (w 0x624014802b157e 0x17341848a9a838f 0xecc2c4862f0eee 0x17423c837d0f4e) (w 0x5a2108c1a90f2a 0x8ee353875d0612 0x1d74184847f0fd1 0xfdc10880f3136a)) (q (w 0x1e5437e805d0476 0x7ba11ec7970352 0xdec39684cd0bae 0xf041c9836312ca) (w 0x1cd44a6862b15fe 0x4b407985c70b92 0xfdc212840f0422 0x1e6c279853700ba))))) (q (q (q (q (w 0x1bf401087910f32 0x10fc3cb879d0f2a 0x6a456081c7047a 0x2afc0b181890f26) (w 0x2b0411d80290056 0x58c37e805d0312 0xac55f81a90f2a 0x28bc46040218052)) (q (w 0x860b180210053 0x41602581050e49 0xeac044830b16c1 0x1e9c49c87930042) (w 0x58c23c804f0313 0x1a9a0e3c021020a 0x30920f7c05d1182 0x7bc108c75d030e))) (q (q (w 0x108c37e80211582 0x8420f7c797096a 0x10c061833f0d4e 0x7bc039807f0806) (w 0x102c392847f0f2e 0x17408281c707ee 0x12d40b186fd0042 0x30c19f823a820b)) (q (w 0x1cc03f86950086 0x12d40b186fd00ba 0x13c23c83f7020a 0x1bf407c8c228187) (w 0x2f0435341c78dc6 0x71c3bb83090eba 0x11e41fb80c31582 0x58c37e805d009e)))) (q (q (q (w 0x30e08284b50846 0x30c392840b0311 0x5a2061c1630042 0x41602587250222) (w 0x5a2061c0210186 0x1c94205854f04da 0x30c3ce849d1252 0x8408240c38042)) (q (w 0x2241858168820b 0x4144a58939009e 0x58c0618795080a 0x219c283404f8042) (w 0xe2c4ad40c389fe 0x24fc574833c820b 0x218c2778c2882c7 0x62618180770f36))) (q (q (w 0x71e18183091289 0xcdc44784950fd1 0x1e6c0c481c703df 0xc0c184831100ee) (w 0x1baa0c4c3030e4a 0x71a108c3030612 0x7bc43b423b870e 0x8f601084b50f36)) (q (w 0xb2c079893d0aa5 0x19340f78a3f0d36 0x8411d89d1047a 0xc243cd8211038e) (w 0x1a84187804300be 0x8618183110dfa 0x6f4265849d0dd5 0x624010879d06aa)))))) (q (q (q (q (q (w 0x251418183090e4a 0x135a010c3030612 0x1ba20c4c23500be 0x1c4a0dec80505f6) (w 0x7120e3c6d7028e 0xc44460421180ca 0x1de426b423b8606 0x87416981790f02)) (q (w 0x173409585ad113e 0x107211ec48f0c9e 0xfec120c2d905a2 0x1e341fd8712849f) (w 0x8742f6888b11b2 0x1e34120871284e3 0xb4437d42798d66 0x9e4224889f047a))) (q (q (w 0x93c3bf423d84e2 0x21ba127c7050d52 0x12040e042718352 0x291434d8a050612) (w 0x2f0c1c389d107b6 0x9c607082708383 0x188c0a5823d049d 0x15c49d85250086)) (q (w 0x1dc04080830056 0x16ec292402b80ba 0xc3c0f280430622 0x15c11d8503047e) (w 0x26f443188770596 0x249c1aa8b09070e 0x23b4015888f01e6 0x2c5bd82710042)))) (q (q (q (w 0x70418481870012 0xc440f740779786 0x84476802b00ee 0x241848b7b04e2) (w 0x2f0c0e081870016 0x841c38a448043 0x65c2fb40219786 0xcc205854d15ce)) (q (w 0x6045de826b0612 0x2944321402b8042 0x1de0c287210b1e 0x21e40c98041054d) (w 0x15642a6849d15ce 0x9ac00c80330816 0x84184802b00ee 0x165a015c30916f6))) (q (q (w 0x1a3421381a30ad2 0x18143038639105a 0x279418e878d0f1e 0x11fc19f80630bba) (w 0x52c11e82db0c46 0x14242928057046a 0x2adc28183f711da 0x134027804308f2)) (q (w 0x1cc03e807f0096 0x131c1c4803300ba 0x2714239887a8083 0x1274020888f0776) (w 0xc241818bc3098e 0x1065de802b0712 0x66425884ff143d 0x1040cd84ad032a))))) (q (q (q (q (w 0xae01583090712 0x1061c585df0a05 0x20e05a80b11271 0xc24010818100ed) (w 0x722010c02b0106 0x52c0f681790482 0x1f402782350a4a 0x2714021805700ba)) (q (w 0xec2798b7d0c36 0xe1c52284c7093a 0x2a2416d403b823e 0x25441e0893700ef) (w 0x9242928bc101e6 0xc0c01d80df1296 0x291401580c10612 0xc245bd8021070e))) (q (q (w 0x64150802a8043 0x17435340218042 0x78c278402b867e 0x2884435403b86f2) (w 0x68e1a3896481bf 0x70651584311419 0x1464299822503f1 0xf5458983830a26)) (q (w 0x78e27386768393 0x7b619b845d1751 0x1e92055c16d0155 0xaec5fa41c7838e) (w 0x8965c884fa83f3 0x1e1a11dc30b06d1 0x3114415423d9272 0xa9415d88b48483)))) (q (q (q (w 0x164c40b424f818e 0xb0422c868b01d2 0x146c3d186d502c2 0x9c60638b4a84d7) (w 0x1c4406382111101 0x1cdc0c38771061a 0x5843aa87f50f6e 0x172c28d87a30066)) (q (w 0x16e4019851b0f46 0x123c327860f0b9a 0x84628d87a302c2 0x220433a8219063d) (w 0xedc3b887110566 0x183c2e686010612 0x146c3d181610eaa 0xcfc29842198066))) (q (q (w 0x20040d3896b115a 0xacc26684db018e 0xedc3b8828b0e22 0x1e8c3aa830903c6) (w 0xcca0f1c6d50a36 0x2b443e4829f0942 0x12441e081e3101e 0x7c43ed82190c9e)) (q (w 0x1e1c0198211087e 0x1e8c36a81610916 0x78e13588150a36 0x1dc40f8c30906d1) (w 0x2c3c3a08b568423 0x267405288fd04a6 0x6d40d38b1e814b 0x29440081870ee2))))))))) (q (q (q (q (q (q (q (q (w 0x23dc3028845046a 0x1ac43aa851b0f46 0xe1c4308964814b 0x113c10cc7db030f) (w 0x78c3f386d50fee 0xcfc1b287da84a7 0x844c081870ee2 0x18e4052881504a6)) (q (w 0x1d543fb88f70c0a 0x1e8c36a86b102ba 0x78c3f383df0a36 0x61e1598210814b) (w 0x146c3d186d5014a 0x94e0c387a2814b 0x140c0f2882b0aa9 0x23bc1c380f70a12))) (q (q (w 0x23dc302860b108a 0x1d54052880f04a6 0x1e8c36a86b102ba 0x2de40f440a58a36) (w 0x80c1bf86250bca 0xebc0478047072e 0x211446385b3043a 0x13cc47b86050c16)) (q (w 0x1d5428d87a3046a 0x2943e48373030e 0x1b54358815d0eaa 0x1b52047c51b0f46) (w 0x29628d87a3030e 0x87c0d381a31001 0x6d44c0877100ba 0x78c3f387f70042)))) (q (q (q (w 0x211404783c1046a 0x57405288f70c0a 0x1d5428d87a30daa 0x16d42aa408f8d62) (w 0x1d5428d87a3046a 0x23c1b982110d62 0x1552047c6d50eaa 0x170c0f8877104e2)) (q (w 0x146c3d1831f0c0a 0x221a052c7550daa 0x59c50389a9039a 0x32410c40f787e2) (w 0x221c0f3805d1076 0x1c443d189c907e2 0x2ca2064c7f701ee 0x26044b2809306d6))) (q (q (w 0x1f9c3fb83f1036a 0x324049c08f03c6 0x1b544e480a50f92 0x78c3f3808f0a36) (w 0x24c26c8886814b 0x78c3f3808f07e2 0x1f9a049c0a50456 0x1dc2064c1e3182a)) (q (w 0x18142e181f104e2 0x5b438886ef132e 0x24c3e480c902ce 0xfc4052822b102e) (w 0x78c3f389c90eaa 0x23c28d87a30daa 0xcfc2ba8a3c8127 0x2c2c5a5801f0fb6))))) (q (q (q (q (w 0x13cc3fb87b70e6e 0x203c43586050b86 0x1f9c4e487550126 0x146c3d186d503c6) (w 0x16d4388401f8aaa 0x6d43b88a0700ba 0x1f241f08021070e 0x24c4078237003e)) (q (w 0x1b540f187e70eaa 0x61c047851b0f46 0x1e1c28d87a30daa 0xd04224842a803f) (w 0x11e41be8a1a811f 0x3cc44a812a8127 0x193c24840938126 0x8ec00f40a58312))) (q (q (w 0x32615d8294803f 0x1b4207bc44f06c9 0x61e36c81678b0e 0x62622f86cd12c9) (w 0x2b2c33f84f70cb9 0x2594202847b14ba 0xc342c2801f1036 0xc2436c81890d9a)) (q (w 0x24435d41a3830e 0xcdc04841cd8ca2 0x68e0d181da8123 0x5ca099c1330d71) (w 0x11fc0c4808b0caa 0x2d545a5408b8242 0x9140b886bd0d86 0x1b1c366808b0d26)))) (q (q (q (w 0x6244be80c10276 0x25f4099847f0d6e 0x19e444880e70552 0x25944ef833509ca) (w 0x68c36c81890d9a 0xcdc0e686788117 0xf7c14289650d9a 0x62436681a30116)) (q (w 0x259426e81b28117 0x39c1a5896481cf 0x39e0c4808b0d9a 0xf943c589c702cd) (w 0x1b3436c808b01ce 0x39e18681da8117 0x1442099cacd12c9 0x4a42e1860515d6))) (q (q (w 0x25f423f80c11782 0x1b0c04586d30312 0x1e2c0ed80e70d72 0x59e3e885108117) (w 0xd14060837d0d8e 0x25f44b2894b067e 0x1ae43668bc11036 0x62407981db01ce)) (q (w 0x22e045878b08fe 0x22c17d847f0d6d 0x22e18086c30db2 0x161436c417183b6) (w 0x68e55f801e8313 0x39e36580e715bd 0x7a0d9c30103b5 0x6cc36141cd9432)))))) (q (q (q (q (q (w 0x1843b041b381ce 0x63438540618d3a 0x1ae437c870f0e26 0x35c02f881c831b) (w 0x78e3b28a830d52 0x68457281cb043d 0x17242f585c70b4e 0x7c6183870c8397)) (q (w 0x22e45080c70115 0x204c40282391541 0x31c0b8420380be 0x8661ef83ba8423) (w 0x150411dc54f003d 0x2592129c3f70932 0x84454b426b957a 0x6443a87868423))) (q (q (w 0x1f1213cc00f0016 0x1b0a142c7cd0b0e 0x2f4434b40e781ce 0x5740a586b8850f) (w 0x5dc483415d850e 0x1e120bdc17902f6 0x264a143c78913da 0x7a145ca610abe)) (q (w 0x101400f42999186 0x996132801e8537 0x7a14ec54b003d 0x127400f429f8a9a) (w 0xa9e43a801e8543 0x7a161c545003d 0xffc00f42c58a86 0xb26200801e858f)))) (q (q (q (w 0x7a168c5370819 0x102400f42e98816 0x9b6136801e85d7 0x1282176c94b003d) (w 0x25fc00f42f78a6e 0xc8633f801e862b 0x7a191ca61003d 0x296400f43399406)) (q (w 0xd8e421801e868b 0x28da1b2c72f003d 0x246c00f43698a6e 0xdce40d801e86df) (w 0x7a1bac65d003d 0x21400f4379882a 0xdee513801e810b 0x7a144c289003d))) (q (q (w 0x270400f43839376 0xe5629b850e8717 0x7a1cbc9bf003d 0x21cc00f43a98e12) (w 0xebe4b1801e8757 0x7a1d8c74b003d 0x258400f41f583ea 0x7ae0f5801e876f)) (q (w 0x7a1e5cacd003d 0x6b400f43cf956e 0xf9642d801e835b 0x2dea1f9c993003d) (w 0x2eb400f43f58a6e 0xffe5d5801e87f7 0x29aa200c547003d 0x14dc5cc44058a6e))))) (q (q (q (q (w 0x102e5dd801e8813 0x7a206c8e5003d 0x25d400f440f9372 0x89e29b8226882b) (w 0x7a20cc5370831 0x1e400f441d9586 0x108629b878680f3 0x7a212c5d9003d)) (q (w 0x14dc2f944458a1a 0x117629b867c888f 0x7a124c249003d 0x128c00f411d823a) (w 0xf601e801e88cb 0x7a056c5370159 0x58c00f41318262 0x13e027801e82c7))) (q (q (w 0x7a0e0c1c1003d 0x14dc05d446b92fa 0x8f629b823c8177 0x7a0f6c1ed003d) (w 0x2cb400f41a98352 0x120e372801e88e7 0x7a099c133003d 0xa2c00f426b84d6)) (q (w 0xa2e5c387ea803f 0x149a246c8b7025d 0x1d720e8c52903a2 0x16143ba449d8602) (w 0x128e09a84208943 0xbb408981110e39 0x1dac4d688b9075e 0x1dbc3ba84130706)))) (q (q (q (w 0x1da4412848b0782 0x22821c1c7730742 0x129606080f3079e 0x1da40378b4b0256) (w 0x17343ba85850df2 0x12ae1e084910c9e 0x1d843a683e30705 0x1dd42c288370956)) (q (w 0x2c04252812c8707 0x1da41c1869d130a 0x1dd42c286f9042e 0xf04248864f0b9a) (w 0xe0c0a7849c8707 0x1b7a1c1c8370df2 0xf8c240876f17fa 0x193c34e860f10c6))) (q (q (w 0x1d745fc8491014a 0xe0c01987750602 0x1c6c3b389370eca 0x1be41e087690ebe) (w 0xce40f688a08903 0x1a742e683e91696 0x1244052876f0c9e 0x1c6c3b38bf90b56)) (q (w 0x209437c83c10ebe 0x122c24087610ed2 0x1dd424e83830b0a 0x2d2a052c3830066) (w 0x2e7c31785cd1142 0xf2c1b180130ed6 0x1b7c34e8585027e 0xd9c3b787750826))))))) (q (q (q (q (q (q (w 0x2e4423f83ed06e2 0x145c052876512ca 0x1be43b484810ec2 0x2d34225895e814b) (w 0x5240b08976827f 0x54c09e89768673 0xa7a1b1c6bf0dbe 0x83c17f429f816e)) (q (w 0xd8e23f8362841f 0xd8c3b283390d7d 0x1d7451181c48673 0x138417b882886c7) (w 0x2c621b3c395022e 0xf6427d437182da 0x5be0b788e3090e 0x295a1c1c16101cd))) (q (q (w 0x50c382439594ba 0xddc21941438692 0xf3a1a4c0971336 0xdec0e6840d0166) (w 0x1c744fc84128167 0xa6c4c689e9075e 0x1da405981cd04da 0x264126817484db)) (q (w 0x25740128061012e 0x4ac060805d087a 0x170c37c83390252 0x10fc2478645021e) (w 0xe2c1d083a7075e 0x3cc08481130912 0xa6c19c832104da 0x122c3b480b30512)))) (q (q (q (w 0xebc2ba8765062a 0x1da405981130716 0xc541368320804b 0x2fca012c0250536) (w 0xcfc46480618a2e 0x2a2420887610672 0x3cc41b810f0df2 0xf2414d884705da)) (q (w 0x1d843b485750eca 0x1daa04cc339087e 0x161c3b68163135a 0x15d43b283c90eea) (w 0x1da419a843f0ec2 0x1dbc04c84630ee6 0x1a7452f83628133 0x4a450e812d007e))) (q (q (w 0xf3c4f480c10d7e 0xdf423a839d03d6 0x20943af871b0ece 0x193c2dc85cd0c1e) (w 0x1da42ba8765091e 0x1be43b0843f0672 0x26604c8837061a 0xbb407980610255)) (q (w 0x20dc18686f90132 0x1d94247864f0b9a 0x10fc19c87690aea 0x30406c80a680c3) (w 0x11d41c483cf030a 0x123c32785cd004a 0xce43b485750eca 0x6a402e8061087e))))) (q (q (q (q (w 0x61408586f88133 0xbb407989510256 0x79c02e81a90132 0x193c2e68825004a) (w 0x1da42ba8765091e 0x186030843f0672 0x4341e08a890df1 0x20c079871d1396)) (q (w 0x259424f87651272 0x1da419c8085136e 0x3041d780250536 0x20da04cc06108d6) (w 0xebc058871d13f2 0x29e14d806108d6 0x1f4439e830b106d 0xe340c280d90df2))) (q (q (w 0xce405382ed06fa 0xdcc19f83af004a 0x1d84030846b0182 0x1524012c4130132) (w 0x2660f087be80c3 0x1c82053c2b50635 0x1e9a0bac10b021a 0x23620f0c5dd05e2)) (q (w 0x93605381e7911a 0x1402136c20503d1 0x1fc425884ad05ba 0x2e4c01b8587084a) (w 0x6640cd81950e76 0xf4411f8528806f 0x161c10186b4832b 0x2e8c40c41998826)))) (q (q (q (w 0x7842ee87768337 0x69c11c83c483c3 0x201c3b686ad0ffa 0x39601080e4847f) (w 0x1e9c02f82351891 0xb7636c87750d6a 0x23ca178cbef0df5 0x140c4c881bf0322)) (q (w 0x41402682f305ee 0x26044938387098e 0x6142834105806e 0x9c2b681050302) (w 0xa6c1fe8927070e 0x3942188021016a 0x108414d40b5806e 0xc4405ac0b501ca))) (q (q (w 0x4160d38a7281cb 0x394017843112f5 0x39409b83be81cb 0x2aa05ac0b508e2) (w 0x27a456540ab806e 0xdc19e40e5806e 0x64601b887a826f 0x23fa179c03708b5)) (q (w 0xdc42f433d806e 0xc8e01b832286c7 0x2172006c0370019 0xdc1b44377806e) (w 0xdee01b89e886d3 0x12521c5c0371049 0xdc548439d806e 0xf2e01b8a34874f)))))) (q (q (q (q (q (w 0x28fa1ecc0371409 0xdc32f43ed806e 0x104601b8a28881b 0xf9a1cbc037072d) (w 0xdc49b43e7806e 0x116e01b869a884b 0x2b2223ac037108d 0xdc4aa4481806e)) (q (w 0xf3e01b83ce890f 0x2e3a0d6c0370359 0xdc1fd4495806e 0x127601b856c87f7) (w 0x912193c037064d 0xdc2074245806e 0x129601b8964881f 0x2e421f4c03707d1))) (q (q (w 0xdc26344ab806e 0x9ce01b8272895b 0xb2a146c0370519 0xdc05142cb806e) (w 0x47601b811c8147 0x2b2257c037111d 0xdc0b140ad806e 0x12c601b8b2e82c7)) (q (w 0x4d20f7c03703dd 0xdc1124135806e 0x9ae01b826a844b 0x7a099c0370265) (w 0xdc048401f806e 0xdc601b83708123 0x2ca0b7c03702dd 0xdc2ba40b3806e)))) (q (q (q (w 0xde01b84a28967 0xc6a064c0cd0191 0x10bc54540cd930e 0x16b44778c3c885f) (w 0x8e4248864f0c92 0x1eac06b8b368947 0x26dc05a8b8a896f 0x12e618686fe816b)) (q (w 0x161c3dd44bd95c6 0x131e1bd80b4898b 0x16243bc44d19072 0x136e3dd830b09b3) (w 0x13a6150865302c5 0x4da275c5890f75 0xd1453683b1083e 0x16143dd441f8542))) (q (q (w 0x13143d9841f09db 0xd94534813689df 0x26645728257033e 0x1e4432987b9056a) (w 0x13b418082a1035a 0x18043158ae30f52 0x35c59b86410c7a 0x13ac3bc84ef0f56)) (q (w 0xcac19484db0e86 0x6b626287b3051e 0x29b409b44ef8972 0xa841a281f509e3) (w 0x7d627784c50f66 0xe545368315026d 0xd1626287b30542 0xd6420e83b511d1))))) (q (q (q (q (w 0x28ac1f284df15ae 0xea40db8469081a 0x6de28a85130542 0x7c41982c90091) (w 0x58c1b781b70326 0xa3c18983450a26 0x1ecc15081ad0dfe 0x16340fa84ef098a)) (q (w 0x12418687788093 0xe72024c1ad0dfe 0x12ba0d6c38710c2 0x13ac3bc41b781e6) (w 0x6440608a8883eb 0x45405884868323 0x6b449c89510392 0x17c37f40b18536))) (q (q (w 0xf8c25786a3021e 0xca41e083ad0f52 0x1ea20d6c05d0656 0x1740d681b5097a) (w 0x12e20d6c32b0652 0xbdc23587ab01ae 0xe1c5898507026a 0xecc11087a903ca)) (q (w 0x1984316832b035a 0x18040fa82950182 0xcbc25f86630b5a 0x136c3a181a70652) (w 0x1b12024c0490f62 0x1b120d6c7910566 0x6b21a2c7b90576 0xd120d6c0490602)))) (q (q (q (w 0x12602481ad0066 0x12602484c50f65 0x6b619783291241 0x87c14a81250971) (w 0xad402487b5046e 0x1a8c05187ac824b 0x1bfc5e0814b029e 0x1ea20a5c13b0f22)) (q (w 0xca457184b7016a 0x1ec431c88c70656 0xd1625c882d035a 0xb8411d847707c9) (w 0x1eaa1acc2a105be 0x1f4435380c1079e 0xd6425787a900de 0xcae196832b0652))) (q (q (w 0x28ac04483510f55 0x1744948a7b0d4e 0xcb4194814b0656 0x1ecc15086ff051e) (w 0xc342768743098a 0xac410087508113 0x52c18f831d0556 0x198c30785ad10ca)) (q (w 0xc3404487b1035a 0xb3400187270f5e 0x1243da8791046e 0x21aa044c743098a) (w 0x183c2d68601024a 0xca40d389ed0cc6 0xad402487b5065e 0x149c420856e8297)))))))) (q (q (q (q (q (q (w 0x10742ce84cd0506 0x1c9c3d7819f0342 0x2720d0c0490f6a 0x107441981d303ae) (w 0xf0404684cd0d46 0x17447785290a4e 0xa3c092821f0bfa 0xa8402487b5046e)) (q (w 0x1ec414c85090276 0x9da092c7430296 0x169c337829109a6 0x68409285e9108a) (w 0xa640f485090bc2 0x1c9c3d781e50402 0x8dc16680050006 0x1ec415a80490f6a))) (q (q (w 0xe3a187b30296 0x15c4002c0eb0d89 0xa4412b829d0aa2 0x169c41e82a1052a) (w 0x13342ca87ba81d7 0x19bc075819f083a 0x1ed42f48845107a 0x1414941258092)) (q (w 0x15cc2a8829d04ae 0xa8441e85a70ade 0x23404e86a2800b 0x14338852b0782) (w 0x23c4266803b03be 0x8740cf805d083a 0x8dc00181250436 0xa8415a80490f6a)))) (q (q (q (w 0x1d0c3dc814b0f62 0x12001c13b0f66 0x3ac0cf841d099a 0x8dc00183190c12) (w 0x1ec415a80490f6a 0x1ecc3a187b90296 0x149c2c887ba8007 0x1ee402487b50ade)) (q (w 0x14140b18344800b 0x10740cf828103ca 0x20f44778005099a 0x1814304860b108a) (w 0x1ec41508003063e 0x2243dc82b50296 0x1243da8791046e 0x13b43a184c50f66))) (q (q (w 0x79428240038602 0xe00181f4800b 0xa3201dc2a10961 0x12615080b506f2) (w 0x24e2001c4db0005 0x2ca044c13105d2 0x96a046c2a10616 0xc2426c409d870a)) (q (w 0xe001875f0f76 0x642075c2c90889 0xe2c44e41258782 0xfa42994131816a) (w 0x1b1c61687bc8297 0x1cec2b081368323 0xbdc2738b4914da 0x2d5c08b857f0b06))))) (q (q (q (q (w 0x6862c283f50842 0x10cc1a584a50515 0xa2a0d6c43f080e 0x1c620e9c58508fa) (w 0x172430f862b0686 0x115c22988810baa 0x232c23e87eb0792 0x108c2c5839103a6)) (q (w 0x2d43e684b50ff2 0x6242c28715087e 0x2a342b741d38006 0x2e6a0ebc83d0b4e) (w 0x171c09681df88fe 0x2e9c14582bb03ae 0x1bc0e9813709c2 0x13240218189099a))) (q (q (w 0x1c543ba80c10616 0x284c51283fd02fe 0x5c4e783570b52 0x2d43e683f51132) (w 0xb9200bc585087e 0x14740cb820b0176 0x140c1d283f50612 0x100c45640bb8842)) (q (w 0x8c01a871507d6 0xad402181bf061a 0xfd400487750616 0x13240cf85850f4e) (w 0x10645d3803589ba 0x30405d83010612 0xe9409b834b0876 0xe344fc850307fa)))) (q (q (q (w 0xfd400b81f70226 0x10fc05a87cd0842 0x2f543f540178b0a 0x1c5418584a50086) (w 0x3641a58ba50312 0x1044219877506d2 0x444203846f035a 0xfd405a87cd002e)) (q (w 0xd6a00bc43f0b0a 0x5fe0178431047a 0x1fac38a8bd50311 0x4dc44c847d01ba) (w 0x6b62c283fd080e 0x5fc19387cd0866 0x10c5d2843f0b0a 0xfd421080170616))) (q (q (w 0x6fe18087a682ff 0x37438a8189187e 0x16143ba83f51132 0x77c3e841d3974a) (w 0x2f5419f837d0fd6 0x10cc23c81890e2a 0x1f340e9840701b2 0x3040bf83351476)) (q (w 0x10c0d38ba5087e 0xfd421082f70616 0x16143ba8017100a 0x74e21f843682ff) (w 0x8820fac30d07e9 0x7943f58b6f117e 0x4dc282847d073a 0x1c54037843b069a)))))) (q (q (w 0xff45d2843f03ea 0xc2c02181a703a6 0x20141fa842105ee 0x82e2c28775002e) (w 0x226410587490f99 0x10fc0bf81d3080e 0x294c584417f8b0a 0x1b620e9ca3b070e)) (q (w 0x882105c6f1054a 0x82c2e485eb000a 0x20140d382f70842 0x1bc4148585002e) (w 0x10c2c281d30f9a 0x108400b82f70616 0x587ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,39881201091787190255652824855181778970),(3,163425615864559321056148537350),(6,98967590600839),(8,1058470170803470504),(9,14362787926),(10,657604719695413264),(11,127008022356057),(12,1917106),(13,1035928528602734689),(14,589388002770738417019819339684221330645021),(15,9150643533480057020530),(16,1695927),(17,72846304000435343800713398),(18,118209714733110),(20,12886196257),(21,60149335686491133622616095),(24,1116994968679555130),(25,2039994),(26,22016444442405019903253810580061559984570908663830),(27,119310904819827),(29,8671010159969348993138),(30,9187537018878160076914),(32,1062978718636040331),(33,1425454),(36,71032915266509249380204658),(39,1058451475145834560),(41,255044967790932804961032200217),(42,15705309280),(43,12483428368),(45,6494033124651959435403),(48,819717807968346135),(49,12483526684),(51,36574175493948582075613232),(59,67706708447520218193018902),(60,69823103944627339188879474),(65,129206509035667),(66,972895730905194610),(68,1058472919917813874),(69,68008977255348455740792855),(70,8671010164367127076978),(71,103367622153040725921095702),(72,1085485721589457035),(73,63472184558449734371762190),(74,53198934889708114599313542),(76,1008923978100318286),(78,8670987640871700512906),(80,708186330525489717430808944659),(81,1121520013012082833),(82,941352388282204207),(83,11806461178467179749408),(84,1271282688770091462077457424766480533688680471),(85,123709487816849),(86,1121528813870186611),(87,16644915320),(88,596758131260492466194929139826),(89,1017931725769457778),(90,127008090284239),(92,132505043869835),(93,8855387525964044124275),(94,102265185525790),(95,56826155070416369027793036),(97,581900130225930512271197724686),(100,11437526309087280939033),(102,8296297847301297351307029624668192),(103,1916979),(109,1035946125621125267),(111,279803768576604373966018437152),(114,75263565316830445381599378),(115,123158187483160),(116,544988885588344857),(117,136904366006386),(118,1020135437826175645975857856537),(119,460550267830307604527801688089),(120,9039449585004812107808),(123,12618117929805699014681),(127,927847086958428193),(130,279805581116675472230868787222),(139,1121528812863561843),(140,7674777888649368551563),(141,12618482758210296528918),(142,9187564045424196706418),(143,1523813),(146,64987511378102926734254106),(147,299598114081900267279946555406),(152,127008023109834),(153,123709488242802),(154,129207180583116),(155,14228750536),(159,240186664709775253519741476889),(161,123155906789409),(165,1085497266796888209),(170,123157785354273),(171,15705047104),(172,1008893188419747873),(173,4612122915974116999197),(174,86871082803233),(175,123155906691105),(177,1058472920589369458),(179,56520196985852417506795542),(180,12886425664),(181,15704998013),(183,1013428127551463581),(184,15101255704),(186,837756952268292154),(189,247723820377620494),(191,72543482096569249428299865),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,1916952),(196,942104),(197,92918531571846),(198,614090803521047510006280609822),(199,99515601338502),(200,86446092236693942233718810),(202,13577312604388260847633),(204,39881586526902160187205011775408037910),(205,1117015867252506713),(206,194621209395299),(208,1121528812863422579),(209,1058472919313989746),(212,118207097659506),(214,35727282470367642342411170254743330863),(215,68177841561655),(216,10847144912192706764806),(217,15032655896),(218,129206576603278),(219,129206508961819),(220,1116994968142667834),(221,1040455772629491847),(222,1035913683047817277),(223,12550373440),(224,38386042735230309766337391595998986354),(225,1035927981128999046),(226,239478555724302879372056982676053456799775627191435274),(227,1116998271308333089),(228,8892389103253648261258),(229,86743637538542289527496718),(230,124259243802738),(231,277330306866150144393750085666),(232,61146921975065661993044060364001869858),(233,1080993118353481863),(234,19647258430245742634549270),(235,127243907144476693860114454),(236,136354475982937),(237,1523736),(239,1013396785898725401),(240,105565599793213),(241,2676402520823317751747073096962196836840636447),(243,1445722007349682208),(244,10994736881380184383498),(245,128107534303346),(246,9187514494833447780466),(247,71032251147682252334416007),(248,128655813328926),(250,1302643),(252,299605367821352953635194265625),(253,2271889873847502041422045460684834),(254,15033909281),(257,4868347794773201938262183125368849),(259,511841506800300719987525046715560516452374),(260,10552379826725038841878),(262,1035941176475836487),(263,864795044787683505),(264,123698749366295),(265,1945621565987807264),(266,1058472916629209118),(268,1085491219147604110),(273,8855365002463449587776),(274,1085491219684491424),(275,9187559539076259971187),(285,124258908258418),(286,115462613713011),(287,39881586526902160187200508175780667414),(288,34155733284155848216797201),(290,8892375602350840471697),(291,255042247670909137507758366745),(292,1058464120469282930),(293,13825949774),(294,36573585103541737923993632),(295,36572035410387666330664985),(296,1085495067438227601),(297,97863179329587),(298,1080969475833340078),(300,2028404386284037923462673126735878),(301,8670987639222433071242),(304,11289920815357093109778),(305,9150449853955188408377),(306,102816485367922),(307,1085496166949920910),(308,75264524655623515695136942),(309,128108205891698),(310,10994750418568285085706),(311,837769598330101906),(312,86441110935733452277014553),(313,968390482009923719),(316,15705006227),(317,36574286124865179208646681),(319,931043344219167655751412547668),(322,15705161806),(323,886437612163849164542370693178),(324,124259243827314),(332,1062978720179241074),(333,14430134386),(334,134155586650226),(335,1098993768202395762),(336,129208120270962),(338,10551785325185745502233),(339,842271545871089778),(353,134705409581170),(354,134705409843314),(355,118211795902578),(357,1067469673812541582),(360,963886882650996851),(365,15033909344),(366,475423986523599256611528630294),(369,255041945144283810672975011862),(372,14161174642),(373,118211661160562),(374,118211057238130),(375,11806479192865622130720),(376,837756398619541537),(377,123709622509772),(379,15436898419),(382,16643981371),(394,15168348274),(400,1117016966630621298),(401,9150643533480191475826),(408,103375628089502813068115986),(409,131957167767759),(412,12214255649),(414,118211661627592),(420,532377693172994132397232603276),(423,1121514518809747640),(432,59822521789457141373682874577469112358),(433,977397681265098894),(434,124259109585010),(435,616565171925934021594452549747),(436,1121528813870317683),(438,106394622720041107409059865),(439,75264524660127114651353202),(440,123709554925713),(441,118761685827698),(442,111063224967282),(443,9187564044874642219212),(445,136903762043084),(447,1486246156249423882),(449,1008911876157349921),(453,1777873),(455,1116994966531817529),(459,71032915275520298536501362),(461,26296202859679909463449614),(462,1638557),(463,74962293200719307437859016),(467,16711950553),(468,1117016964482875506),(469,71032952232058840738758770),(471,118761685311602),(472,134155586953330),(475,118208976740466),(482,14508844000472858901004305),(485,118211594109078),(487,118207835979890),(491,8265082711157211136016),(492,114912522731674),(498,1058472919582457970),(499,123709286916241),(500,132505379938449),(502,113813010727054),(505,1099007517198532722),(506,1523827),(508,1085494517682487497),(509,8486515702033878155378),(511,1013428127148540018),(512,8855495612355704995954),(513,1008911880251637793),(514,14362435699),(516,123157785501792),(517,1116972981198831730),(518,98968060395688),(519,8523368657785053610098),(521,15704965174),(522,1042382087290659613793833115686),(524,9187564043225643245683),(526,1058473471284396146),(527,1085496718316462194),(528,1917043),(530,15101206735),(535,1035947225468428422),(538,972895731106103367),(544,23878683279857277890461727),(547,963881381267652723),(554,12987052816778052313120),(557,132505379938511),(558,102266796138550),(562,1017931725836279922),(565,118761685434482),(566,1117016417008984224),(569,71032915262005098922950770),(570,14564286664),(576,1085495068646342832),(577,14295646322),(578,129206509445262),(579,118211594518678),(582,16624574865262352122691598),(586,8523373161384681005198),(589,34155069282443334821085215),(590,1085484072322023622),(591,15705358563),(592,12214755382),(593,279806791223199297568139108369),(594,1843400),(595,282270278373169389826809610246),(596,13429788191944845393964),(597,16175079633),(598,129207784562827),(599,129206509060238),(600,1058470171139063982),(601,15101272279),(608,72846304049984285953097870),(609,124807925784691),(611,1121523315238363340),(616,1121528813870309583),(618,13282160193960348811304),(619,71946493676246668789299004826024402958),(628,8892389116448593272946),(632,1085496717980893384),(642,129207784546474),(645,131957167767754),(648,1531950),(651,7600878300365559554063),(652,1085496716772851885),(654,131957301805228),(656,1589832798117167152),(657,710614156725252678529719926816),(658,12483543070),(689,1117010367546597430),(690,136355885252788),(716,14351864145614343323654),(717,8486466158039661658246),(718,14315123789751604543522),(719,2312442300355490579888528234397714),(721,15089733908562725388294),(722,15089887040847405711394),(723,3449143),(726,3547439),(730,2398324453952106733582),(731,3449113),(732,3547417),(734,1292558934397468686),(737,3383583),(742,3547423),(743,8265069173412978876431),(744,14647165183078376472610),(745,8855364983772758269967),(749,3186983),(752,3186987),(755,36572404367797585294180384),(757,3481903),(759,2398324455051618361358),(760,3186995),(762,282270278373146871828672757766),(764,1589801458478759958),(765,299601136580997818180438376462),(768,3547447),(769,711649014735487006),(775,3547457),(776,932325396946477086),(777,1040445877025063113),(778,299615645461932311582263738393),(782,15052993570294320398402),(784,3187019),(789,3481935),(792,3187027),(794,1080944184179867760),(797,3449175),(799,3514711),(819,11437274089914821189654),(825,1008906378532102201),(833,1896081971361808440),(834,11806208973589243494429),(837,4464634536726706454560),(839,1085496168560664777),(844,1035945575999725773),(850,68176230752287),(851,26297162157928485549760526),(878,10551929453568162258958),(890,1008892086759727135),(912,837749804301860922),(917,100952906554882888905129998),(918,14315123807345938333762),(920,24181431311140196295327758),(922,23879015370781403396653070),(931,1035951066442899487),(935,1058459725644046478),(937,1080993112984207494),(939,1035951070201561121),(940,136351656190009),(945,15033327712),(958,34154552733070276633559054),(999,1080969472007086127),(1000,23879015370789649801011222),(1002,15033172027),(1003,15436562534),(1009,136904768684089),(1012,837756402579759239),(1028,1917114),(1043,113813011112078),(1046,3383655),(1047,2629919),(1048,1445673074652561430),(1049,8560329705972183711912),(1050,9150621011627119288416),(1051,12483739702),(1053,19647110820264355939139598),(1054,3449209),(1055,299615645461891771488432029721),(1058,3383599),(1061,61056435924611024069853206),(1062,2892063),(1064,837701420219359255),(1065,29319698004843549425926166),(1066,36573843430029008950460454),(1067,36574286196931022469922886),(1072,1085485721589465289),(1074,11142297321521979711530),(1076,837769590141607959),(1077,11806425149669892284448),(1078,14206428078128464511811598),(1088,10551974489564368805902),(1090,19647258394216945615552526),(1092,806238351946498182),(1093,3514721),(1098,157786428801056),(1100,80273610948732),(1104,117659959279639),(1105,3383607),(1106,36574286084320138514333728),(1107,123158187483167),(1108,19647073926779507122053142),(1109,1400667868462891030),(1110,195611453197918226425913270294),(1111,2810143),(1112,26599578080260235488083990),(1116,9150593984536427307062),(1117,1589819052812550214),(1120,123158188507169),(1122,19647258394225192422604814),(1126,279794095989347741577211330592),(1127,34155069304946488477171729),(1128,1945617167941230624),(1129,1035941172315086919),(1132,1585333595798167584),(1133,11806479223652350337056),(1136,117269494144196338226946082),(1139,14508844000472858901004302),(1141,927843788423290895),(1142,14362820694),(1143,3481969),(1145,131957301846188),(1146,1040445877024571527),(1147,11806208971939372072977),(1149,1117019159747502185),(1152,968387732895285383),(1156,118761685950614),(1157,12987052816778589241376),(1158,1693488165703065656),(1159,13872496542762679066649),(1160,71946493708433412669367604883407241247),(1162,15532703509395867631641),(1163,136343804387383),(1166,13872496542762075086873),(1168,13208332681418425950255),(1169,1400676665629884454),(1170,129207784136843),(1171,129206509420686),(1174,118211057508499),(1175,279794095952431733781381193750),(1177,132506722107441),(1180,129206710821018),(1182,1080969473349263407),(1187,8486470663288824971398),(1188,1013428127551529110),(1190,3449191),(1191,1040449725315760270),(1195,968388282987135177),(1196,118211594494102),(1197,932356186829086859),(1198,968389382498336903),(1207,1085491219147604166),(1208,151046518514938761147261861910),(1209,29319698112917294823981070),(1212,1035858154019414040),(1216,129206576603334),(1217,1585320400987095065),(1219,123617277192009961460531234),(1221,157786428866592),(1222,14094540954),(1224,127007620407462),(1226,16926990841650492131688462),(1227,11806479192865420607517),(1228,11437373169657520209951),(1231,29319698144468883111936022),(1234,86871888756769),(1235,1040449725517127830),(1237,8523413693231168536710),(1239,16926990841650492131721238),(1240,7637771781922016583734),(1241,26599578134303431016497166),(1246,16107651184),(1250,8671005660219421343883),(1254,124806650757288),(1255,118761685926023),(1258,968389382498762887),(1259,968388282986668167),(1262,1085496717913743495),(1263,126458267345102),(1264,972895730300936330),(1267,10551929453568162258970),(1269,571996609764109550677863374870),(1272,96718234826095207838384153),(1273,1121523315976634537),(1275,123615100178952994481725446),(1276,129206710657163),(1277,9150512907648506642489),(1278,14362001441),(1279,1121530463808970968),(1280,98416425255046),(1288,127004197232670),(1290,75264524642109967430238414),(1291,118211593429015),(1297,136352328237113),(1298,1040450275608019079),(1301,8523413684433464967302),(1302,1085495067505336481),(1303,123707944321057),(1304,67707557569739948162424879),(1305,8560329705974532849870),(1310,118761685827607),(1313,8486430115490425069607),(1316,129206508961863),(1317,7626953570371634206016490371997718),(1318,710650428004830577800832614425),(1320,129207784562858),(1325,33618262202943123606660382536887636438971467309070),(1331,11031603344631304355874),(1332,127008761258150),(1334,132506923581645),(1336,15704998003),(1339,131957301805245),(1340,176478126538784),(1341,127008760782983),(1342,1040450275608436886),(1345,8486511180284925698087),(1346,1049465171377447046),(1356,963872585442344983),(1362,12617969311018801094687),(1367,12322934001327489499150),(1368,9150620988537844391975),(1369,7600923336362504347663),(1376,8486466157489234174016),(1381,7969961829223346978962),(1383,34155733428273785071722518),(1384,1585329197751590944),(1387,1085494518957547689),(1390,819741997962567710),(1394,11437373169657520111647),(1397,11806425149670160719904),(1398,16926990787607296603275286),(1399,11806208974138932191257),(1401,23878056036510077672480790),(1403,2398328957001978265617),(1406,1035914782559445025),(1407,12322888959833724805134),(1410,13208337187768711438383),(1412,129206576603271),(1414,117570471193471488694116358),(1418,132506923409578),(1425,1022632166377712273343293677590),(1428,1085495068646301872),(1429,14508844018487257410486286),(1432,129206173704365),(1436,26296202859679909463449626),(1438,927827290380312637),(1439,108202661326189092844003375),(1443,68174083465271),(1444,1085496717980688557),(1445,10551893420373096783894),(1447,96722920708922994317451296),(1452,16108044400),(1458,16644522104),(1459,38219483530618670629929661365341126678),(1460,128655343992862),(1461,7600896314764337471503),(1463,1008893188419584033),(1464,1117010367815032890),(1465,15704768542),(1476,118761685377159),(1478,1058470170803527819),(1482,14362239062),(1485,711654511353274393),(1488,8265105217604838694970),(1490,16107069552),(1491,16643981427),(1495,1950076232918024206),(1496,68173412163607),(1497,136351925076083),(1498,9150593984536695742522),(1499,128657894359136),(1503,1008911882129981473),(1504,105563720744993),(1506,837736055037173815),(1507,1053947873035296801),(1508,1117005962520567865),(1510,1581102),(1513,1013428676904624273),(1518,11807033199941621514272),(1519,1080963973643771961),(1520,8486322008206566809616),(1522,12550373406),(1523,842241305341190159),(1524,475403130819014308693727895583),(1525,8855473083357954695207),(1531,1499182),(1533,1950076232918056982),(1534,96718677764131256539545629),(1535,31131869222130632009891854),(1536,1302574),(1539,10551893412126692392977),(1540,1040449725382910157),(1541,123314123386405014953541657),(1543,10588822942266880737311),(1546,1085491219214500000),(1557,2398324453952576544793),(1559,10551893420373029634070),(1567,34154552728566677006180377),(1569,1585329197751205905),(1571,34155733284153649193426958),(1573,12987016787981637378080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc0028477086d 0x43c38a810901e6 0x23ea002c58507ea 0x12ec45684cd0fc6) (w 0x171c29e8b9b129a 0x304097848d0312 0x74c3e6806f000a 0x44408788990e2a)) (q (w 0x69c0bf80f30212 0x10845d2830b0086 0x201417b843f07ea 0x162c28775002e) (w 0x22b45d382a90341 0x69c3e68b9b03f2 0x9c02189270312 0x1084060830b005e))) (q (q (w 0x42400b8805087e 0x16141fa810f0e2a 0x11dc21a8734805f 0x8840f2850706fa) (w 0x1bc09585c90bd6 0x1bd20bfc0f3034e 0x12720d0c13b044a 0xd4c1c3843907fa)) (q (w 0x10c0d0817f0f9a 0x43c38a802f0616 0x201421f83f50212 0x108453685850eea) (w 0x10ea017c01705ee 0x242409b417f887e 0xbdc536817f069a 0x5fe210843f002e)))) (q (q (q (w 0x6fc0a382b31159 0x62438a87cd0343 0x30401380dd095e 0xc2c02181a702fe) (w 0x20141fa8899005e 0x108400285850eea 0x68438a4027802e 0x1f3406080d90312)) (q (w 0xfd40888407047a 0x20140d384870b0a 0xbdc2108a6d0b0a 0x9c2888407002e) (w 0x16143ba83f5000a 0x141c68b8c800b 0x5c17b83f50842 0x1692002c3f50612))) (q (q (w 0xe1409b40178462 0xbe18483f4804f 0x2bba0bfc30b07e9 0x6860a38271105e) (w 0x1dd41c387cd0db2 0x1c542c28421005e 0xfd4180830d0f4e 0xb9c0bf80430b0a)) (q (w 0x14e441e891c837f 0x9c409381d38b8e 0x2dbc0c48ba700de 0xc2c179837b0086) (w 0x44423b8899139e 0x1dd400280f30212 0x1f341c68385005e 0xc3438a8421070e))))) (q (q (q (q (w 0xf2a093c58507ea 0x17bc36c420b880e 0x10c3d3825700de 0x49c0bf830105ca) (w 0x1f340df830d0e2a 0x1dd41fa8421070e 0xd2093c585005e 0x1f345d3834b147a)) (q (w 0x2ec048811705ee 0xc041fe81370a0e 0x1614210811313f2 0xd61fa8127005e) (w 0xb745d383ef1499 0x51c1b380bb025a 0x161421083010f4e 0x2d3a048c18907ea))) (q (q (w 0xbdc15989910046 0x108418085070f4e 0x18142c2877507ea 0x4246178b9b0b86) (w 0x1c54037809101e6 0x30418580dd0086 0x10ec4f081890f9a 0xff409b834d090a)) (q (w 0xd444c89cf1712 0x10842c2802f000a 0xd61fa8127125a 0x1c5415281d3049d) (w 0x3cc084810f0de2 0x9c2048c3f50b0a 0x58405d8715149a 0xe2c3d3830d0086)))) (q (q (q (w 0x24423c83010616 0x1f343f58189174e 0xd401b82f306f6 0x16140178775000a) (w 0x140a01ac3f5024e 0xd40938421074a 0x123c29c85f8806b 0xaec06381490d16)) (q (w 0x9c40e98994806f 0x2e6c1df87cd00de 0x1fac179847f1712 0x10c00282bb006e) (w 0x624063834d03e6 0x60423c83fd026e 0x10841fa81f7125a 0x1c540178775006a))) (q (q (w 0xd9a01bc58503ea 0x4dc01b8ba708c6 0x10841fa847907fa 0xde01a83f505c2) (w 0x2e940d68a25044d 0x7cc021802f0eea 0x2e2448087cd066a 0x16144968181139e)) (q (w 0xd421083f503ee 0x106417b4091806e 0x6044e7809114da 0x10841fa81f7125a) (w 0xbda048c037006a 0xcd42108a6d015a 0x1741b187cc8177 0x2114445821d1896)))))) (q (q (q (q (q (w 0x5844f886050c1a 0xd5c18087a70f9e 0xbc3ba800505ee 0x6040f9804303ca) (w 0x10841fa81f7125a 0x16141d387eb0676 0x2ec5d280910312 0x2ec2858035006e)) (q (w 0x1c52048c0370842 0xc041fa40bb8482 0x17a429c8682821f 0x2f9c15a82210bf6) (w 0x7940178775000a 0xfd401a81f30086 0x1e9c0488ba70842 0x1ad208bc585021e))) (q (q (w 0x8ac3e782350296 0x1a1c2d68be7043a 0x132c26684f90ae6 0x69c40283570992) (w 0x7940028117033e 0x24b40c081f30086 0xd421083f503ee 0x1e9c15a80370676)) (q (w 0x16140178775021e 0x1faa002c091174e 0x1ad42018ba50176 0x9cc24e83d30102) (w 0x1f341a98b09077e 0xdc19d810f000a 0x7942c2892d0302 0xd40f9804303ee)))) (q (q (q (w 0x1b62002c42107ea 0xde3e685cd04e2 0x67c0d384cb1009 0x2045d8886c8103) (w 0xdc31783b3067e 0xdf40f2802f0eea 0x7cc021806f09fa 0xe1c3e683f5006a)) (q (w 0x1a942c28421000a 0x4840ef40378b0a 0x1f4419f80808123 0x624045809110da) (w 0xbc3ba80370fd6 0x48427e837d03ca 0xd40f9804300de 0x141c387cd07ea))) (q (q (w 0x2262002c5850842 0x2f92017c0dd01b2 0x162c283f5000a 0x275a01ac38705d9) (w 0xcf4243403787c6 0x2b9401f84a68103 0x18044f386dd052e 0x1bf2048c0030b9a)) (q (w 0x57436186a1028a 0x43e15083a88177 0x1bc408bc47f0fd5 0x45a093c15302c2) (w 0x1e9c18387150292 0xc1c5cd4145824e 0x49e09387a7028a 0xa8420e890d0539))))) (q (q (q (q (w 0xa5412b819f0032 0x5162d3883d0526 0x60c0aec1131011 0xf3c21e80b706ae) (w 0x29f205bc0190536 0x10f20b0c13702c6 0x10da0c1c3570536 0x5860b18161058e)) (q (w 0xedc1e788890399 0xa840c181610a0a 0x58e186870e82c3 0x1b4a0d6c44b0925) (w 0x68a0d0c7a10342 0xc3407141a386ae 0x60c01681a2837f 0x60e14181ce805b))) (q (q (w 0x68e08881130c69 0x23620e7c1111379 0xb9c0d041d3909a 0x1f1c38782e50602) (w 0x24e418684fd0086 0x8ec184876f0616 0x11e44de800b054e 0x9e400781cf05d2)) (q (w 0x2602005cba5137a 0x582015c4af0056 0x69c06441a181b2 0x29c41786dc839f) (w 0x7ce00185a283bf 0x18720fbc0030e59 0xc2cc421b8006 0x89e00189f6844b)))) (q (q (q (w 0x2c3211dc00304b1 0xc003423d8006 0x90600185f4800f 0x302a127c00309ad) (w 0xc0e242598006 0x2a600180a8838b 0x244200ec0030039 0x68c1e740038006)) (q (w 0x220401f812884e7 0x183c2e685b9038a 0x1b4c24789170c9e 0x30407080e50ede) (w 0x1ccc3f983cf131a 0xebc21f800b0536 0xa92072c14f0242 0x1bb4369814f1316))) (q (q (w 0x1e8407280f30212 0xebc21f87e50602 0x3960b183090ede 0x3941398309037d) (w 0x59c3e340e58016 0x12942198085067e 0x50423c837d0966 0xa6c072847f0dda)) (q (w 0xeba042c3010f42 0x39404281a30966 0x27e45ac40858182 0x21438780dd0c6a) (w 0x11aa005c00b0536 0x2e072800b0966 0x4fa042c1210115 0x112c029408b8292))))))) (q (q (q (q (q (q (w 0x3961c483ec80a7 0x129208cc3470231 0x12b4538413f9292 0xe244a7830b05ee) (w 0x14b4114414180fe 0x64c0cb81c30a3a 0x1224281848304de 0x2cc25283a1093e)) (q (w 0x2402881070282 0xc2c1dd8827001e 0x8403f8389129e 0x50603f838907da) (w 0x8a42968b310a39 0x140c1f284c30746 0xeec4ad815d095a 0x1441c4807f0b36))) (q (q (w 0x1fc1f681410012 0x310c34e407f8712 0x1c120a0c76f0eca 0x1c4a0a7c04303c6) (w 0x15ec45c844901ae 0xcfc5428427085a 0x53416d415d8026 0x57a0a6c0570a4a)) (q (w 0x11fc072807d00e6 0x39403e8073134a 0x1294212811882c7 0x11fc4d2411980fe) (w 0x22844d9818c82cf 0x10fc217846712de 0x8fa0c6c3f70026 0x35c20941998332)))) (q (q (q (w 0x66600980430332 0xe244b7898116e6 0x58c039807f0042 0x39403e8119084a) (w 0x100453b82e48347 0x6fe5b985250a06 0x8e42bd80670ee5 0x1dbc24c82c50a12)) (q (w 0x12b4281876b0d3a 0x1cc0df81990d4e 0xfdc009847d009a 0xcfc007847b05a2) (w 0x4640c681a306d6 0x39402e807d02c6 0xe24010807f0086 0x5ca033c4a50012))) (q (q (w 0xdac0338b29064a 0xe240c684970346 0x1cc02e807f0086 0x1094252847f02c6) (w 0x1f401080090232 0x255c1c4847901ca 0x19e1c484a5084a 0xbb417b84ad0841)) (q (w 0x4661c481310712 0x1dbc3b683d10945 0x69c62341738d3a 0x1be438786970e16) (w 0x2fac4778194831b 0x172427a815717c2 0x1b7411f8b2b11ce 0x5cc49e805d01ae))))) (q (q (q (q (w 0x1a9c20941738602 0x5cc24e8195867e 0x58c072807300ba 0x105c1fb81190026) (w 0x841c484791012 0x19c02a807f0086 0x5cc0ca807882e7 0x58c072805d00fe)) (q (w 0x3c22380210026 0xe2423c83f70232 0x1e6072807d16e6 0x12fc330863f02b9) (w 0x6340d3849d067e 0x10c37c87050e16 0x22e445d88d882bb 0xcfc542857b0ee6))) (q (q (w 0x4c22d849d0056 0xb141d2813502ba 0x140c1f284ad0932 0xfdc20b8079009a) (w 0x464007844708f2 0x1cc03e816300ce 0x8403f80e500ba 0x22520b9c0090712)) (q (w 0x63601586dd0782 0x5041e882390a41 0x5cc0c6869d0ede 0x57428480130086) (w 0x126416283a5026a 0x13428183e5095a 0x11e41fb841700f2 0x19c08c800f088e)))) (q (q (q (w 0x174039807d02c6 0xe24010807f01ca 0x116c01541418012 0x5740a08765029e) (w 0x126416283a5026a 0x1e4256850307ca 0x11e422383f7082e 0x58c03381190026)) (q (w 0x174039804d00fa 0xe24007800901ca 0x1232015c07f0042 0x4943548a8300be) (w 0x23cc05c81590a4a 0x95c13780c1032e 0xa6c23d8483090e 0xbdc16583a3004a))) (q (q (w 0x12b428181b5138a 0x10c0108389001e 0x41c02880f300fe 0xac08681130096) (w 0x166c53880b2809b 0x12c01083890012 0x13424f802b0226 0x4340838142809b)) (q (w 0xf844d240678056 0xeec086810700ce 0x19e1c4802b0096 0xac089810d0179) (w 0x1cc1f28b6880e7 0x134086811300a2 0x2022039c3890056 0x134089805107ca)))))) (q (q (q (q (q (w 0x29c203cc02b0712 0x1f601580790226 0x3cc06b847b00ed 0x19c1dd83c10226) (w 0x844a7801300e6 0x1f402885030596 0x134015804b0712 0xac089807908ba)) (q (w 0x1040e4402b8042 0x1dd2020c3d50a26 0xad4525404b8612 0x1465a38292809b) (w 0x19e037817f0085 0x14fc2d380510095 0x4b44d985c707ea 0x51c3e6843f00ce))) (q (q (w 0x2734008404b8db2 0x1461e480928023 0x1e34018827b0d81 0x19e28981368063) (w 0xc1c0a483010a49 0x1de180803280e7 0x1ce24580730365 0x1e635a81510de1)) (q (w 0x1cc3ea83010efd 0xa8441940738156 0x1fe22f8bd280fb 0xc1c0398143094a) (w 0x1cc0b3815e80e7 0xbac14f4073860e 0x2de0b080b68127 0x23045e080ab0175)))) (q (q (q (w 0x42c10540ab80e6 0x161403c40b981b2 0x125c23d813307ce 0x11fc25981710276) (w 0x26c0ee803880f3 0x256409b4039812e 0x2efc2c48126812f 0x1ce039807901ce)) (q (w 0x1ce039830d0155 0xc440c283f50165 0x40c09c4079861a 0x59403c807501ba) (w 0xd2401c40758172 0x1e60fa829a8073 0x1e401c83ef0739 0x164038800902ca))) (q (q (w 0x83c05f403980ea 0x1640b2800f0202 0x1e402d82fe80f3 0x1c40808059017e) (w 0x252007c165001e 0xe4007819304aa 0x1d4004807100b2 0x59418683070626)) (q (w 0x1b440a481f0801f 0x30405b4039978e 0x1db406381f080b3 0x214a02dc6d10606) (w 0x116415d801904ae 0x1b4403b880b00b6 0xe601c83030eda 0x2cfc14b825704a5))))) (q (q (q (q (w 0x2a44cf405b834e 0xfdc07883f280e3 0x191a03ac2c101de 0x18045914077828a) (w 0x256343868100f3 0x1e632780790c89 0x10a204dc8af01ed 0x20f42d3863b009a)) (q (w 0x2a61fb89b2809b 0x2ae0bc81770441 0x18205bc64711b1 0x303c36e40b981ae) (w 0x6740f98658817b 0x35c0b088ec817f 0x3b436c40d98182 0x39624d8bf681bb))) (q (q (w 0x4a430482d3014d 0x1b0a073c523028a 0xf0c24840ed81ee 0x3c612c848e81df) (w 0x40607782bd0b4a 0x8940d880450441 0x238406a80d10bb6 0x236c5a5812b0462)) (q (w 0x183c2d685cd0006 0xc3c0218b6b0426 0x1e0425a8121051e 0xe3c7878d0e3e) (w 0x98c05c8145016d 0x107c47680030eb6 0xe3bf878d07ea 0x93c1be862f155d)))) (q (q (q (w 0x4845b582370186 0x2de1e4871f0f02 0x23b406c80771215 0xc3c046875b04c6) (w 0x1e241e480b70086 0xa843c6877f0006 0x2a4191400387ea 0xa8411e831501aa)) (q (w 0x1dc0e9812a80ef 0x112403782bf11c2 0x20f426a827e811b 0x4dc304855706be) (w 0x2294332867b0b3a 0xb4c03b83150636 0x162439c82a1096a 0x15cc0c1831a80ef))) (q (q (w 0xf1c41e86050ae2 0x4ac4b985c70b86 0x8c4116808d00ee 0x47c2c484410e72) (w 0xc3c021806f0892 0x147c00184b505fa 0x107c47682a114da 0xb4c4f3407787ea)) (q (w 0x51430485c7014e 0x2e417e8837056a 0xfd420f88ed00ee 0x126c4de40778006) (w 0x1dc001830f0086 0xad403c8c4a811b 0xbf42248837137a 0x23405988ed0172)))))))) (q (q (q (q (q (q (q (w 0xc1fa82a100ee 0x79c177400385b6 0x107c3e688ed1792 0x7aa03bc7cb0ef6) (w 0xa8c500841d124a 0xa840b0802d039a 0x112403a86c680f3 0x1efc3e5807911da)) (q (w 0x39a03ac3f50006 0x2cc06c88ed0892 0x1f1c03a876113f6 0x1dec3e587bf00ee) (w 0xe1fa82a10006 0x35c02640758042 0x2364323845d009b 0xe1c09888ed0892))) (q (q (w 0xc03a8bb30812 0x6ec044818080eb 0x1d415083e50962 0x5a400183870056) (w 0x67c11588c48007 0x137453481e10902 0x1bc252847b08fe 0xc3c021824b0542)) (q (w 0xc8a03ac00307ea 0xa8423d850b08e2 0xfd4001807500ef 0x1e6150831480eb) (w 0x29c044c1450c11 0x23423f81e0811b 0x2a63c6875b04c6 0x78441b82b50119)))) (q (q (q (w 0x2e4054847f05fa 0x1d415080b311da 0x129203ac00307ea 0x1094309408d87f2) (w 0xc03a8387094a 0x484460800382d2 0xe0018121145e 0x1d63c688d90efd)) (q (w 0x115410d8451091d 0x34c09640a981de 0x30e1e788ec816f 0x8e1a383db0045) (w 0x11ec23e84b3081d 0x34e001880881a3 0x6a06ac43f06e1 0x39e1e780d981c2))) (q (q (w 0x45c16980e90db1 0x1e3c07c88190de2 0x30406b80c2820f 0x25604a85728187) (w 0xe72085c97103a9 0x364086c7e912b2 0xa6c090801b01ce 0x9ac49984408037)) (q (w 0x1fac18780430956 0x84125878f0036 0x2bfc1e080dc81b3 0x170c31580d911da) (w 0x92c402812b0b92 0x23ac5fb40d98042 0x8409080d901bb 0x364072881281b3))))) (q (q (q (q (w 0x843c788190496 0x36608383f501a6 0x1ffa05cc0b911d9 0x396224808f1896) (w 0x42a073c05d1491 0x20643ba82b51762 0x36608380d90f1e 0xf7c133839f0431)) (q (w 0x3841c68720820f 0x36e1e782ed01b6 0x171c1be863b0235 0xc3c0218b4b05c6) (w 0x23b4106877b0f0a 0x840b580f301b6 0x48407980db1532 0x1e3206dc02102d6))) (q (q (w 0xe3c0ea401b8036 0x121c23f80c103c2 0xa6c00d82db08fa 0x34c1fa80d901b6) (w 0xdfc00083308037 0xe4c0fb86210c62 0x171c31d873515fe 0x37409485c90c56)) (q (w 0x484458844d0886 0x1dec2c387850f02 0x23b454c8021041a 0x34c3c680db0036) (w 0x162409083f501b2 0x164c074401b81b2 0x1e343bf81db0062 0x91434f40218eb6)))) (q (q (q (w 0x20b40218c07050e 0xcfc30287d10b86 0x12cc0f08373014e 0x1dec4ef802108fe) (w 0x127c060837d006a 0xf3c0f582ed0932 0xfd406c80d30166 0x3cc00d875b0f1a)) (q (w 0x1a2c2c9824c8043 0x1e343bf8bb50063 0x89c31b40db91da 0x2b9410681ab0662) (w 0x17432088a3095e 0x77c07a801d0c0a 0x11fc0f086e1014e 0x23b406b80db02d6))) (q (q (w 0xfd406c80f30042 0x34c3c2878d0e3e 0x7600d82630eb6 0x27c21f83af0815) (w 0x20f4124859f0ae2 0xbd417c8593034a 0x2bb44d785c703c2 0x1e0406c812903aa)) (q (w 0x1d6c3c2878d0e3e 0x2cc24f801d04c6 0x2144069801b07ea 0x81a010c01b0eb6) (w 0x69441e863b0372 0x75457685c705f2 0x23b406b89e71672 0x1d6c131801d0042)))))) (q (q (q (q (q (w 0x6c06c878d0f0a 0x6e06c858901a6 0x7609480f31095 0xfea00dc01b02d1) (w 0x6a010c29b12b2 0x4845e0847f114e 0x1b405b401b8036 0x27e019801a80db)) (q (w 0x202205bcbd30949 0xfd418180b30542 0x2d940d7814481a7 0xc140218b4b0b8e) (w 0x51206cc8ed01ae 0x171c2c48b65178a 0x35c1258b4b01b2 0xc1402180d311da))) (q (q (w 0xcc181883707ea 0x36601c8bb681a7 0x36e11082d5052d 0x26ac09b80090139) (w 0x2cc06d819f14d2 0x163c06c82a100f2 0x72004c0430606 0x163c01c401d909a)) (q (w 0x163c01d80d88073 0xc1401d8808813b 0x2eda069c3f501a6 0x1745d740398072) (w 0x106c24784950c9e 0x269c06080b5087e 0x112400e40d98536 0x245200ec38711b2)))) (q (q (q (w 0x26cc4ca85c70a76 0x36e15d80d70dba 0x37626e8ad700f9 0x2b61c383f90159) (w 0x2da070c2f10efd 0xc1404e40e9874e 0x1804004409d87ea 0xfdc55286410b5a)) (q (w 0x484475819b0642 0x27f4181833901ae 0x10c1fa80d300e6 0x16f2004c5890066) (w 0x3d6246812f05aa 0xa8404e80790011 0x2618283f50072 0x13c204ec2a101b9))) (q (q (w 0x38206ec2a100f2 0x2606981210012 0x3a405b846d072d 0xc1401d847f134a) (w 0x1cc09d81211012 0x2600483f501a6 0xee119822f0475 0x34e01a8ad10f85)) (q (w 0x92a070c0d70039 0x1f5c5b2808f003a 0xec432408f8066 0x2fe0be80be8077) (w 0x30a074c0251141 0x1914069410b81e6 0x4b45ff85c30ffe 0x34e090803511d6))))) (q (q (q (q (w 0x1f0c31d864501c9 0x2ffc2e385c31006 0x133c49141138dba 0x290c3e580bf052e) (w 0x1bc03585d30f86 0x2d92089c1210226 0x23b40898117803a 0xb5c079803301a6)) (q (w 0x3f407d82d90216 0x173a069c4f30b1a 0x1f845ff805d095e 0xb5c16c810b01a6) (w 0x34e2c6812101e6 0x2d94049855110ad 0xac08a87d7137a 0xcfc1ce87e9128e))) (q (q (w 0x126421e8959087e 0x30c059829b08d6 0xcc00481210606 0x163406b88ed0182) (w 0x1f0c3e0803a8127 0x1ac03285d305aa 0xee07a829700de 0x1f5c4de88fb1609)) (q (w 0xcc2c680b30932 0x4a42e3894d0b12 0x2ac40728a428187 0x18ec2d381210076) (w 0x19142e485eb0b8e 0x3d201dc1290b86 0x200c55884bf01ce 0xec258801d0932)))) (q (q (q (w 0xcc02180c311da 0xee09485c7129a 0x1ac032825f017d 0x20d407a82970976) (w 0x16343f087e51506 0x171c2d3894d0076 0xc0c06980930252 0xc14021803909e6)) (q (w 0xc0c41b80330012 0x24e00487468077 0xc140218bff0ead 0x27f406b80090242) (w 0x48c181833900e6 0x2fe16c82d70076 0x30e01d81210299 0x249c09b81ef06b9))) (q (q (w 0x1b1c3a780d3890a 0x69c07a805d00de 0x4840a480c30126 0x1cc4fe80d70012) (w 0x10c05f83030672 0x30e01c803b060a 0x17c0da83d701a5 0x2a0c07a805d0b9e)) (q (w 0x2fc18280430186 0x1cc4fe833901ae 0x48418180390076 0x494058403b8012) (w 0x19a058c1210536 0x3cc1e7406789ca 0x2fe06083030172 0x30e47680d7106d))))))) (q (q (q (q (q (q (w 0x1f5c41b88eb17fd 0x10c00481210606 0x39e079803481cb 0x3ee4768033022d) (w 0xb6405f80e501ce 0x251a05fc58d05ae 0x4841e7829b021a 0x2e42c680c10012)) (q (w 0x30a05cc58d0606 0x163418180b90162 0x30e0d380f48173 0x39609087d711d6) (w 0x16340048303004a 0x23c47640f58086 0x171c31d800901ea 0xc1405f80b90252))) (q (q (w 0x3ea047c03b0072 0x2fc05c808f0162 0xec01c858d060a 0xb645ff8092811f) (w 0x27f406b812305ae 0xb6c047833900e6 0x24e18280430606 0x27f406b800901c9)) (q (w 0xb6c047833900e6 0x24c18280430606 0x17406187d68173 0x2e4020812101a6) (w 0x35c18280430126 0x23c03989fd0672 0xc0c01d803905b6 0xc0c43440398012)))) (q (q (q (w 0x902047c0390077 0x1ac14b829504ea 0x12c201fc03f034e 0x3cc5fd409385ee) (w 0x23b425d80350cc6 0x2e6258801d0932 0x1804094803f0259 0x24c05c403f8b9a)) (q (w 0x69c019878d0efe 0x1dea05cc7850086 0x1dfc04780b9159e 0xcc3c68789099e) (w 0xc0c3ad83050086 0x2fe00480390f0a 0x35c01f864f00e9 0x127c21080b311da))) (q (q (w 0x1e141828043017e 0xc0c01c875b0012 0x4843bf82f10066 0x39c05840758072) (w 0xc0c3ad80d711da 0x24c03a80390efe 0x124a058c009060a 0x169c1e082950ad6)) (q (w 0x4b411585c70a6a 0x94434f805f078a 0x2e401f84cd0c9e 0x10c04981a70162) (w 0x1d6c0048785060a 0xcc3c6877f0606 0x98202fc0750072 0x17c414b81e90002))))) (q (q (q (q (w 0x171c2ce85a70bc2 0x21b40ff82af0572 0x2dac57988ad1696 0xfd41828043034e) (w 0x48402f877b011e 0x243c2871f0f02 0xcc3c683030eb6 0x48417884f30072)) (q (w 0xe640480390efe 0x1264258405f8422 0x69c01f86630976 0x1d6c1fa83050086) (w 0xcc3c684cf0606 0x243c4803b0f0a 0x69c0fc86c08077 0xec3bd83050086))) (q (q (w 0x1e143ad80330f1a 0x3a201dc0090606 0x17e090830300be 0x5bc08a8083027d) (w 0xac0908039006a 0x20dc15d809480eb 0x2d9447d81db089e 0xc0c03a88ed137a)) (q (w 0x17c2c480330012 0x15a03ac03b0b1a 0xc1403f80430406 0x17c2c4800907f6) (w 0x1d401c803b0b1a 0x1fe23f80388087 0x20e03f80f900c5 0x2d9410680f703b5)))) (q (q (q (w 0x20c09485c70c76 0xcc004804311da 0x1d401d858d00be 0x10fc05b869c8087) (w 0x3e41a088b1119e 0x1d8401286df11da 0x10c3b5876f08fe 0xe4004830300ea)) (q (w 0xee01d858d00be 0xdac04382431651 0x11f4252813517a6 0xac4ee81b51302) (w 0xec01c812107be 0x9ac51683fe8087 0x2f3203ac3fb0956 0x1dec3608b71048e))) (q (q (w 0x23b401980090f0a 0x20c04d8128810f 0x76c41b88ed010e 0x1d44768b65041a) (w 0xe4004830300be 0x10c1fa80330076 0x18c09e81da8013 0x26404800900fe)) (q (w 0x1ec17482f704b5 0xe1c49c84af0c22 0xe8460440398056 0x10e1e081ac8077) (w 0x17e3208601039d 0xdba038c34100e1 0x85c4194075842e 0x1fe10b8a2a80f7)))))) (q (q (q (q (q (w 0x9a2041c2170961 0x85c0e04087842e 0x12610b8048811f 0x24a03ec21700f9) (w 0x85c04e4093842e 0x26e03989fc812b 0x4a011c68f0045 0x27621f844b016a)) (q (w 0x2618380090a49 0x2c6004801b0a49 0x105430440b99802 0xa3c131877710d6) (w 0x69c3c684cf0012 0x219416a88cc817f 0x211411b81a7017e 0x5a205fc86b0c0a))) (q (q (w 0x2fc3eb40c38012 0xad405c8093137a 0x18540ed40938186 0xb6c4de824b0fae) (w 0x7f404980c3056a 0x79c342409396ca 0x5d205cc2b50de2 0xe1c14d803513aa)) (q (w 0x4c5d08030806b 0xa3c3c780350063 0x20201ac3f5056a 0xe1c017804110c2) (w 0x23dc02b402f8056 0x40c32780390c1e 0xbc00980b911b2 0xa3c60080350b12)))) (q (q (q (w 0x24c05880090036 0xc200dc0c3056a 0x2482017c2b5051e 0x228c4168295142e) (w 0xbe400b4031834e 0x29c18f88db0152 0x300401886050c8a 0xbc059829b0932)) (q (w 0x2c4147871f0f1e 0x47c1fa80c3056a 0x5e3eb801b0496 0x23dc0f0800f00ad) (w 0x12640188605014e 0xa3c00480b30536 0x179a007c3f5056a 0x133412682cf1266))) (q (q (w 0x234c03888550782 0x69c00780130336 0x5c2c487391802 0x6c1fa824b0fae) (w 0xad404980b1051e 0xb6c0aa82db0186 0x2b04076400f96ca 0x30409f8020802f)) (q (w 0x228c06482950026 0x76c0f080a70c0a 0xad460081a708fe 0x241fa87d70186) (w 0x6e058800f051e 0x8d460a83f10d55 0x54c031402f8456 0x6c061847f03b6))))) (q (q (q (q (w 0x2482007cb65001e 0x6e3ce804f1492 0xfa40a580670a69 0x3e019800e806b) (w 0x23a01cc3870119 0xa8401681610342 0x26f406f824a8083 0xb6c14780130892)) (q (w 0xa840618083056a 0x8541478c010082 0x24007800307ea 0x9bc087404196ca) (w 0x1374174807b0326 0xa8403c80dd0646 0x2400182151802 0x3c1fa80410007))) (q (q (w 0xc03b4041851e 0xa3c00780410007 0xe0c16d404187ea 0xc00480c30082) (w 0xe007828f07ea 0x3e2718a3313e5 0x742001c0330005 0x1a641bb40338a12)) (q (w 0xc404404188b6 0x1d2001c311106e 0x27c292405789d2 0x3c2001c0030012) (w 0xb34001400981de 0x19e180800280c7 0xa038c2650005 0x4440014077854e)))) (q (q (q (w 0x1ee084800280f3 0xa040c06303d1 0x144400140838612 0x23e1868002811b) (w 0xa049c2df0005 0xdd4001409f85c2 0x1e0318006814f 0x167a054c063040d)) (q (w 0x2d2400140b180c6 0x2e623280028167 0x9b2042c0850005 0x24b400140bf80c6) (w 0x24603180908187 0xa005c00b0005 0x18c01f40038412 0xec418a8564807f))) (q (q (w 0xbec18e40638512 0x1d7423f86df0eea 0x24403689fa8193 0x1b606b860115ca) (w 0x304450846108d5 0x5e00b87a48123 0x11602380450e61 0x11e1028a67017d)) (q (w 0x7943158a510e55 0x69c36e886d0b92 0x12bc3e640bf81ae 0x622069c05d00de) (w 0x62206ec585024e 0x145ca80bd0566 0x108404687a701a6 0x1e4a069c0670b0a))))))))) (q (q (q (q (q (q (q (w 0x69c06940df97d2 0x1c540468585100a 0x3742c287750b0a 0x16e02d842c81a7) (w 0x249c1e0805d017d 0x10b419f88d31302 0x169c31d82970a7e 0x35c0d389e70b8e)) (q (w 0x2e5440287150eea 0xbdc0468585000a 0x2fe21080d301e6 0x15c42b7844d03f5) (w 0x21ac29c825d1022 0x20f406b839b1076 0x1b742e186050b8e 0x88c04586c281a7))) (q (q (w 0x161403387a68117 0x12a41cc804481cb 0x17440e8866b008e 0x2bac10e82ab0402) (w 0x1fe43e687cf10d6 0x2e9447785eb0c0a 0x17242e181cb0b0a 0xc5c06b86dd02f6)) (q (w 0x1140028012808b 0x13cc25a856701ca 0x66c6254045811a 0x296a023c7cd0ec6) (w 0x1b62073c239079a 0x1ad405b843f01b6 0x1e9c3e6804701ce 0x2e9c477862b0c8a)))) (q (q (q (w 0x17242e18585174a 0x1400980d70dba 0x11e05f8045011a 0x1ce43ef82b501a5) (w 0x11c2c28005174e 0x2fc25a808d008a 0x11e5088714808b 0x1e9a022c0bf008a)) (q (w 0x12c1b440b78b0a 0x1400980d70b0a 0x7ea025c067016e 0x20ec0eb844d04ba) (w 0x2e9c15a804d0736 0x35c36e817b0b8e 0x12d404680050026 0x2fc072804b0a3e))) (q (q (w 0x11605f8047008a 0x11403785850f99 0x108405f8047011a 0x8040198502808b) (w 0x87415a82ab03ca 0x1e9c3e78aeb10d6 0x17ac30280670e72 0x1b742e485c311de)) (q (w 0xe1c5d284b5011a 0x142c287df0842 0x1e41aa88988097 0x12c02e84af124e) (w 0x16142108005080a 0x2e9a025c0bf008a 0x2b400987eb01c2 0x12c2c280050072))))) (q (q (q (q (w 0x52002c0bf008a 0x12bc1aa83e300f2 0x560158927036a 0x2fc02380050841) (w 0x332002c0830942 0x2411682310202 0x11630286450073 0x1ada002c0dd0009)) (q (w 0xacc36c86d317fa 0x23c0024047969e 0x12e043808c800b 0x13652186670d8d) (w 0x30a02dc34100b5 0x2e40714079870e 0x4b2043c2a102c2 0x19042e6806d0a2e))) (q (q (w 0x1fc0cf833f0856 0x234150821508e6 0x21a036c013000a 0x69c456402d805a) (w 0x1d743c9879d018e 0x290c61f407f8dfa 0x1fc361408784e2 0x145c037804c80ff)) (q (w 0x8dc302883b1146 0x22c3c9404d90d6 0x56c003408b8f2e 0x2643e681910142) (w 0x170c2db87290d8e 0x194035806f0b9e 0x21ac41d86050c12 0x112003c8a1046e)))) (q (q (q (w 0x1dbc36e883b0b86 0x1b4c3f987331026 0x1c2e987e50f8e 0xa62003c8a10026) (w 0x80413e88ef0066 0x22142e4817703ca 0x1bc5a58af31656 0x23411b84b5000a)) (q (w 0x1b1c15987608067 0x1ac0198bde80d7 0x854046808b000e 0x1401688a10026) (w 0x285403a40339182 0xa8404685670066 0x22a019c005005a 0x1e4608013000e))) (q (q (w 0x1e9400181450b8d 0x1410a875d0f26 0x3426f83aa8007 0x2cc190801f066e) (w 0x714363400d8542 0x17342dc87c10e52 0x1904032806f0c1e 0x341fb84291366)) (q (w 0x76403680070006 0x23446080331446 0xb44508013042a 0x13840134007800a) (w 0x3ac007807d007a 0x3600282a1011a 0x8dc40881450edd 0x1bc5a5883b0b8e)))))) (q (q (q (q (q (w 0x21aa007c005011a 0x1f1c3b087cb0112 0x8540468003001e 0x1c42064003800a) (w 0xeac09b84df06ca 0xc0598a6d012a 0x1c0068a23145e 0x234150802d1142)) (q (w 0x23445414003800a 0x21ac307806f0efa 0x1b1c0438760800f 0x21ac30285c3000e) (w 0x1c045688704800f 0x21ac306888b000e 0x2304046800300fe 0x1d72003c0050016))) (q (q (w 0x23437e879701be 0x19ca006c0050016 0x1bc002829b00a2 0x1ac002800b011a) (w 0x2304003800d15ba 0x7fc2d28008800f 0x170c5b3886d0c8a 0xadc15680c7034e)) (q (w 0x2acc3ce807f1102 0x1e5c3ae87930d86 0x230437e87230f32 0x1fb401c8804801b) (w 0x22b454181a70d9e 0x1914302806f1076 0x1dd2007cb4b0b86 0x1d9c3b286bf0072)))) (q (q (q (w 0x181432280ab001e 0x2d2c2e485c30bd6 0x1ada007c06f1076 0xf3c21f807b02b6) (w 0x31c36586d908d6 0x1401280c1000a 0x1a7200fc08d001e 0x2341158235006a)) (q (w 0x19a44878360804f 0xc6c4c385930cb2 0x8c433186870c0a 0xa54615803f1146) (w 0x290c3e187cd018e 0x1ca43df86c70ec2 0x13cc002801f0f82 0x11200fc51f011a))) (q (q (w 0xb645482951146 0x95c01884990399 0x11445182910536 0x1c5438386f3000a) (w 0x7ca018c08d034e 0x222c10f800900d2 0xc7c302860d108a 0xb406280cb0062)) (q (w 0x1be43858715034e 0x1c1c35c87010e0a 0x26046801f0de6 0xd3c0f28b15026d) (w 0x1b3c0d3829b10da 0xaa4002808d0566 0x1bc3ac8005004a 0x27c58a401f811a))))) (q (q (q (q (w 0x30414d83cf012e 0x7b456e8005003e 0x1c004875900d6 0xc00688c1000a) (w 0x193c4c14007811a 0x1b1c3b087c3007e 0x234002800f0f7e 0x1c540d3802c8013)) (q (w 0x1c0438286f90e16 0x2437987070d72 0x16c3674009811a 0x18ec2d3808d0566) (w 0x14c3b5400f929a 0x171c00787650d7e 0x1ac56e808d1696 0x1c00988a10012))) (q (q (w 0xc04688c1001a 0x2c40008080800f 0x169c2e882970bc6 0x2d9c2e3886d03fe) (w 0x2141568271034e 0x2acc3ce807f056e 0x1e643ae87930d86 0x23400286fd0e46)) (q (w 0x11fc4cb86de8003 0x5b401740098eea 0x2fac0d38be1037a 0x181418d8009115a) (w 0x13457b883b0b86 0x182004c06f1696 0x140468009010a 0xc6c23f8b3c8013)))) (q (q (q (w 0x21414a88a30c0a 0x23400487611486 0x13cc00180070002 0x265c23f86da8013) (w 0x1c5414a88a30c0a 0x30401088a0801b 0x1be438581a7001a 0x404680050012)) (q (w 0x262798003000e 0xacc00781710d91 0x1dbc23d8026801f 0x181400780c9046e) (w 0x2345a585c70b86 0x1d6400280910eb2 0xc000800900d6 0x2456e800709e6))) (q (q (w 0x1c00184f30002 0x1e7402f80168003 0x35421540098d86 0xd0414a85ff0c7e) (w 0x71c0048afd034e 0x3fc45080a31446 0x26c5e083390176 0x1c000813b00e6)) (q (w 0x6041808d0006 0x33c497400382ae 0x61c12b85ee800f 0xa1403784130032) (w 0x2dcc0018001011a 0x604780830002 0x1b2c3b28059000d 0xe0468073000a))))))) (q (q (q (q (q (w 0x1e5a004c8ab0525 0xa007c6fd01b2 0x2c007886b14f2 0x288c05a843f011a) (w 0xe00280010106 0x2e002800f0001 0x1aa401b80770031 0xac0468af701b2)) (q (w 0x1414d89a70182 0x401d84c6801f 0x7e1508332802f 0x61c046800716b1) (w 0x104c002801f000f 0x55c002801f0106 0x7c04180171142 0x27fa00bc0050002))) (q (q (w 0xb0c04e884b08ea 0x12c00c80550126 0x15c01184d10026 0x61c0028083011a) (w 0x86002808d00ae 0x23402b80230949 0x228401080050106 0x4041801709a2)) (q (w 0x8614d89d4802f 0x1e7400d803f0cc5 0x20c04686fd0eba 0x3cc418401b800a) (w 0x2341ce83d9008e 0xe1c05387531612 0x25e2011c02b000a 0x17449e88e70b6a)))) (q (q (q (w 0x234011848507ba 0xe1c05387531612 0x8e000802b000a 0x2c2401180a50119) (w 0x1d4c01088a10036 0x20c1c3802b014e 0x5c1998499000a 0x41438540258002)) (q (w 0x9435c86f90e1e 0x1d4c01088a10036 0xe1c19980a70932 0x401580050106) (w 0xee200dc017011a 0xd4c0d483810716 0x734565807706f6 0x14041829b0172))) (q (q (w 0x1c20940258056 0x127c01288a102ae 0x5c00080830036 0x63c0c580108037) (w 0x47428c80a71612 0x46002802b070e 0x127c07580250081 0x4002801b0022)) (q (w 0x3440054011802e 0x13c0db400b800a 0x171c3cf89e7002f 0x20c3ae81450b0e) (w 0x288c0058013000a 0x31c3d380110f4a 0x1b0c00080830eba 0x5c576400b8dfa))))) (q (q (q (q (w 0x2c3ce81a702ae 0x1bf4361875d018e 0x20c0088a23011a 0xa005c0050002) (w 0x23402480d1001e 0x404180111446 0x102a001c00b000a 0xe1c00a80a714f6)) (q (w 0xac00282a1003e 0xf044858a30801f 0x27ac11588f50982 0x17bc1aa8bdd00ba) (w 0x95c03b86090c8e 0x61c00c844f028a 0x20c0468007015e 0x2bdc0078413000a))) (q (q (w 0xac00180131142 0x20c0088a23011a 0x2dca001c00b0002 0xe0028003042a) (w 0xe1c03c80210815 0x4400080050056 0x3c24f8062801f 0x3e00280110006)) (q (w 0x20f431d844f0151 0x171c0e58ab1045a 0x1b741cd80bd1076 0xcfc0ec88b0802b) (w 0x12bc493821901e6 0x5e1c380830026 0x17405e801512f1 0x288c0468023002e)))) (q (q (q (w 0x5e00080830026 0x26c43b282190edd 0x158c34e801d107e 0x5c35f876b0ee6) (w 0x2bdc0098387014e 0x1400080831446 0x3c4508003011a 0x5e00580830022)) (q (w 0x15444580430779 0x2408385ff067e 0x113c12b805d1332 0x2bc0c38019002a) (w 0x104c041808d000e 0x3c00988a1002e 0x44001800b1446 0xdb2003c0010106))) (q (w 0x3414a85ff1116 0x1e44ae86028013 0x22845b9802b0536 0x1c2c0d380090182) (w 0xc00386b90df2 0x2340088a230016 0xa400280010106 0x67011e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h59 h61 h76 h95 h97 h109 h110 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4155,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1081 18),(R u109 Z2096 109),Z3579⟩,⟨Z344,(R u18 Z1305 18),(R u110 (R u109 Z2362 109) 110),Z3858⟩,⟨Z646,(R u127 (R u95 Z1583 95) 127),(R (R Z2748 u119 119) u125 125),Z3969⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1880 109),(R Z3121 u123 123),Z4057⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1155 u31 31) u55 55),(R u110 (R u98 Z2161 98) 110),Z3661⟩,⟨(R u1 Z411 1),(R u95 Z1379 95),(R Z2538 u97 97),Z3903⟩,⟨Z724,(R u95 Z1637 95),Z2871,Z3986⟩,⟨Z922,(R u110 (R u98 Z1942 98) 110),Z3325,Z4075⟩⟩,⟨⟨(R u1 Z206 1),Z1212,Z2224,Z3724⟩,⟨Z512,Z1413,Z2623,(R Z3924 u76 76)⟩,⟨Z780,Z1763,Z2932,Z4019⟩,⟨Z966,Z2011,Z3458,Z4106⟩⟩,⟨⟨Z309,Z1260,Z2255,Z3791⟩,⟨Z558,(R u95 Z1487 95),Z2681,Z3945⟩,⟨Z796,(R u34 Z1802 34),Z3007,Z4038⟩,⟨(R u82 Z1011 82),Z2046,Z3517,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4159,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2106,Z3616⟩,⟨Z352,(R u82 Z1323 82),(R (R u110 Z2381 110) u126 126),Z3866⟩,⟨(R u109 Z654 109),(R u127 (R u95 Z1592 95) 127),Z2753,Z3974⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1893 109),(R u63 (R u61 Z3128 61) 63),Z4061⟩⟩,⟨⟨(R u65 Z126 65),(R Z1178 u119 119),(R (R Z2193 u47 47) u59 59),Z3683⟩,⟨(R u1 Z421 1),Z1394,(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u64 64),Z3993⟩,⟨Z936,(R u98 Z1950 98),Z3335,Z4079⟩⟩,⟨⟨(R u65 Z226 65),Z1223,Z2229,Z3761⟩,⟨Z519,Z1438,(R (R Z2645 u119 119) u123 123),(R Z3929 u76 76)⟩,⟨Z784,Z1779,(R (R Z2959 u123 123) u125 125),Z4025⟩,⟨(R u18 Z972 18),Z2019,Z3464,Z4111⟩⟩,⟨⟨Z316,Z1274,Z2270,Z3800⟩,⟨(R Z563 u76 76),Z1501,Z2692,Z3955⟩,⟨Z813,(R u98 Z1827 98),Z3085,Z4043⟩,⟨Z1048,Z2053,Z3539,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3620⟩,⟨Z384,(R (R Z1363 u31 31) u59 59),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3881⟩,⟨(R u109 Z663 109),(R u127 (R u95 Z1598 95) 127),Z2778,Z3978⟩,⟨(R u82 Z906 82),Z1905,(R u61 Z3182 61),Z4065⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2211,Z3697⟩,⟨(R u65 Z443 65),Z1399,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z751,(R u34 Z1723 34),(R (R Z2907 u119 119) u128 128),Z4008⟩,⟨Z941,(R (R Z1983 u47 47) u55 55),Z3357,Z4091⟩⟩,⟨⟨(R u65 Z237 65),Z1228,Z2235,Z3765⟩,⟨Z525,(R u61 Z1456 61),Z2654,(R Z3935 u76 76)⟩,⟨Z788,Z1789,Z2965,Z4029⟩,⟨(R u18 Z985 18),Z2031,Z3489,Z4116⟩⟩,⟨⟨Z328,Z1285,(R u110 (R u109 Z2307 109) 110),Z3828⟩,⟨Z590,Z1510,Z2699,(R Z3960 u126 126)⟩,⟨Z823,(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),Z4047⟩,⟨Z1059,Z2057,Z3553,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4167 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1135,(R u98 Z2151 98),Z3637⟩,⟨Z402,(R u95 Z1368 95),Z2488,Z3899⟩,⟨Z677,(R (R Z1628 u31 31) u64 64),Z2795,Z3982⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),Z3317,Z4071⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1192,(R Z2220 u123 123),Z3716⟩,⟨(R u65 Z450 65),Z1403,(R (R Z2615 u55 55) u59 59),(R Z3919 u76 76)⟩,⟨(R Z772 u111 111),(R u98 Z1737 98),(R u61 Z2919 61),(R Z4015 u126 126)⟩,⟨Z961,(R Z2006 u111 111),Z3439,Z4099⟩⟩,⟨⟨Z275,Z1236,Z2242,Z3774⟩,⟨Z551,(R u61 Z1467 61),Z2673,(R (R Z3939 u76 76) u126 126)⟩,⟨Z792,(R Z1794 u97 97),Z2990,(R Z4033 u126 126)⟩,⟨(R u82 Z1000 82),Z2042,Z3496,Z4120⟩⟩,⟨⟨Z335,(R u18 Z1296 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3832⟩,⟨Z621,Z1515,Z2733,Z3964⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z3113,Z4051⟩,⟨Z1070,Z2068,Z3572,(R Z4151 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4156,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1082 18),Z2100,Z3613⟩,⟨Z345,(R u18 Z1306 18),(R u110 (R u109 Z2364 109) 110),Z3860⟩,⟨(R u109 Z648 109),(R u127 (R u95 Z1586 95) 127),(R (R Z2750 u119 119) u125 125),Z3970⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,(R (R Z3122 u123 123) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z117 65),(R u95 Z1157 95),Z2170,Z3665⟩,⟨(R u1 Z415 1),Z1381,(R Z2539 u97 97),Z3904⟩,⟨Z726,(R u95 Z1638 95),Z2878,Z3987⟩,⟨Z924,(R u98 Z1943 98),Z3327,Z4076⟩⟩,⟨⟨(R u1 Z207 1),Z1217,Z2226,Z3756⟩,⟨Z513,Z1424,Z2636,(R Z3925 u76 76)⟩,⟨Z781,Z1770,Z2946,Z4020⟩,⟨Z967,Z2013,Z3460,Z4108⟩⟩,⟨⟨Z310,Z1265,Z2257,Z3792⟩,⟨(R Z559 u76 76),Z1490,Z2682,Z3946⟩,⟨Z797,(R u34 Z1810 34),(R Z3016 u126 126),Z4039⟩,⟨(R u82 Z1012 82),Z2047,Z3521,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R u109 Z2109 109),Z3617⟩,⟨Z353,(R u82 Z1329 82),Z2435,Z3868⟩,⟨(R u109 Z657 109),(R u127 (R u95 Z1594 95) 127),Z2755,Z3975⟩,⟨(R u82 Z901 82),Z1894,(R u63 (R u61 Z3135 61) 63),Z4062⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R (R Z2195 u47 47) u59 59),Z3684⟩,⟨(R u1 Z423 1),Z1395,(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2884 u55 55) u64 64),Z3995⟩,⟨Z937,Z1958,Z3337,Z4081⟩⟩,⟨⟨(R u65 Z231 65),Z1224,Z2230,Z3762⟩,⟨Z520,(R Z1441 u76 76),(R (R Z2646 u119 119) u123 123),(R Z3931 u76 76)⟩,⟨Z785,Z1780,(R (R Z2960 u123 123) u125 125),Z4026⟩,⟨(R u18 Z981 18),Z2020,Z3465,Z4112⟩⟩,⟨⟨Z317,Z1277,(R Z2271 u76 76),Z3813⟩,⟨Z572,Z1502,Z2693,Z3956⟩,⟨Z817,(R u98 Z1828 98),Z3091,Z4044⟩,⟨Z1053,Z2054,Z3540,(R Z4140 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4164 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R u34 Z2131 34),Z3632⟩,⟨Z387,(R (R Z1364 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),(R Z3895 u76 76)⟩,⟨(R u109 Z664 109),(R u127 (R u95 Z1599 95) 127),Z2782,Z3979⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R u61 Z3184 61),Z4067⟩⟩,⟨⟨(R Z164 u2 2),Z1189,(R (R Z2217 u111 111) u123 123),Z3703⟩,⟨(R u65 Z446 65),Z1400,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R u95 Z756 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),Z3395,Z4093⟩⟩,⟨⟨(R u65 Z238 65),Z1229,Z2236,Z3769⟩,⟨Z529,(R u61 Z1457 61),Z2665,(R Z3936 u76 76)⟩,⟨Z789,Z1790,Z2977,Z4030⟩,⟨(R u82 Z997 82),Z2039,Z3491,Z4117⟩⟩,⟨⟨Z330,Z1288,(R u110 (R u109 Z2309 109) 110),Z3829⟩,⟨Z618,Z1512,Z2700,Z3961⟩,⟨(R Z824 u76 76),(R u98 Z1838 98),(R (R Z3096 u59 59) u64 64),Z4048⟩,⟨Z1064,Z2058,Z3559,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1151 u31 31) u55 55),(R u110 (R u98 Z2154 98) 110),Z3639⟩,⟨Z403,Z1370,Z2513,Z3900⟩,⟨(R Z694 u46 46),(R (R Z1629 u31 31) u64 64),(R Z2804 u126 126),Z3983⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z3318,Z4072⟩⟩,⟨⟨Z194,Z1197,(R (R Z2221 u111 111) u123 123),Z3719⟩,⟨(R u65 Z452 65),Z1404,(R (R Z2616 u55 55) u59 59),(R Z3921 u76 76)⟩,⟨Z777,(R u98 Z1739 98),Z2922,(R Z4016 u126 126)⟩,⟨Z962,(R (R Z2008 u111 111) u119 119),Z3441,(R Z4101 u126 126)⟩⟩,⟨⟨Z276,Z1238,Z2250,Z3784⟩,⟨Z554,(R u95 Z1475 95),Z2678,Z3940⟩,⟨Z793,(R Z1795 u97 97),Z2994,Z4034⟩,⟨(R u82 Z1007 82),Z2043,Z3498,Z4121⟩⟩,⟨⟨Z336,(R u18 Z1297 18),(R u110 (R u109 Z2356 109) 110),Z3842⟩,⟨Z630,Z1516,Z2736,Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R (R Z3118 u123 123) u128 128),Z4053⟩,⟨Z1072,(R Z2089 u45 45),Z3575,(R Z4152 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4157 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1083 18),(R u109 Z2102 109),Z3614⟩,⟨Z346,Z1311,(R u110 Z2368 110),Z3861⟩,⟨(R u109 Z651 109),(R u127 (R u95 Z1588 95) 127),(R Z2751 u125 125),Z3972⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1886 109),(R u63 (R u61 Z3125 61) 63),Z4059⟩⟩,⟨⟨(R u65 Z118 65),Z1158,Z2174,Z3670⟩,⟨(R u1 Z417 1),(R u95 Z1384 95),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨Z729,(R u95 Z1640 95),(R (R Z2880 u55 55) u64 64),Z3988⟩,⟨Z926,(R u110 (R u98 Z1948 98) 110),Z3328,Z4077⟩⟩,⟨⟨(R u1 Z211 1),Z1218,Z2227,Z3758⟩,⟨Z515,Z1429,(R (R Z2641 u119 119) u123 123),(R Z3926 u76 76)⟩,⟨Z782,Z1777,Z2947,Z4022⟩,⟨Z970,Z2014,Z3462,Z4109⟩⟩,⟨⟨Z314,Z1268,Z2261,Z3793⟩,⟨(R Z561 u76 76),(R Z1498 u125 125),Z2690,Z3949⟩,⟨Z805,(R u34 Z1811 34),(R Z3017 u126 126),Z4041⟩,⟨Z1023,Z2051,Z3525,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4161 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R Z2114 u97 97),Z3618⟩,⟨Z362,(R u82 Z1332 82),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3874⟩,⟨(R u109 Z659 109),(R u127 (R u95 Z1595 95) 127),Z2767,Z3976⟩,⟨(R u82 Z902 82),(R u109 Z1898 109),(R u63 (R u61 Z3137 61) 63),Z4063⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R (R Z2196 u47 47) u59 59),Z3686⟩,⟨(R u1 Z424 1),Z1397,(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2901,Z3996⟩,⟨Z938,(R (R Z1979 u47 47) u55 55),Z3339,Z4085⟩⟩,⟨⟨(R u65 Z232 65),Z1225,Z2231,Z3763⟩,⟨Z522,Z1447,Z2647,(R Z3933 u76 76)⟩,⟨Z786,Z1781,(R (R Z2961 u123 123) u125 125),Z4027⟩,⟨(R u18 Z982 18),Z2021,Z3467,(R Z4113 u126 126)⟩⟩,⟨⟨Z318,Z1280,(R Z2273 u76 76),Z3823⟩,⟨Z586,Z1503,Z2696,Z3957⟩,⟨Z818,(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),Z4045⟩,⟨Z1057,Z2055,Z3542,Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4165,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1121 82),(R u98 Z2145 98),Z3633⟩,⟨Z400,(R (R Z1366 u31 31) u59 59),(R u110 Z2476 110),Z3896⟩,⟨Z665,(R u95 Z1600 95),Z2783,(R Z3980 u126 126)⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),Z3195,Z4068⟩⟩,⟨⟨Z186,Z1190,(R Z2218 u111 111),Z3704⟩,⟨(R u65 Z447 65),Z1401,Z2594,(R Z3917 u126 126)⟩,⟨(R u95 Z758 95),(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨Z952,Z1985,Z3399,Z4095⟩⟩,⟨⟨(R u65 Z239 65),Z1230,Z2240,Z3771⟩,⟨Z530,(R u61 Z1465 61),Z2670,(R Z3937 u76 76)⟩,⟨Z790,Z1791,Z2978,Z4031⟩,⟨(R u82 Z998 82),Z2040,Z3493,Z4118⟩⟩,⟨⟨Z331,(R u18 Z1290 18),(R u110 (R u109 Z2311 109) 110),Z3830⟩,⟨Z619,Z1513,(R u61 Z2709 61),Z3962⟩,⟨(R Z826 u76 76),(R u98 Z1839 98),Z3111,(R Z4049 u126 126)⟩,⟨Z1065,Z2063,Z3560,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3641⟩,⟨Z404,(R u95 Z1372 95),Z2525,Z3901⟩,⟨(R Z695 u46 46),(R (R Z1630 u31 31) u64 64),(R Z2805 u126 126),Z3984⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 (R u98 Z1936 98) 110),Z3321,Z4073⟩⟩,⟨⟨(R u1 Z195 1),Z1200,(R (R Z2222 u111 111) u123 123),Z3721⟩,⟨Z478,Z1406,(R (R Z2619 u55 55) u59 59),(R Z3922 u76 76)⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2930 61),Z4017⟩,⟨Z963,(R (R Z2009 u111 111) u119 119),Z3445,Z4103⟩⟩,⟨⟨Z300,Z1239,Z2252,Z3787⟩,⟨Z556,(R u95 Z1484 95),Z2679,Z3943⟩,⟨Z794,(R Z1796 u97 97),Z2995,Z4035⟩,⟨(R u82 Z1008 82),Z2044,Z3500,Z4122⟩⟩,⟨⟨Z341,(R u18 Z1299 18),(R u110 (R u109 Z2357 109) 110),Z3847⟩,⟨Z632,Z1540,Z2745,Z3966⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z3119 u123 123) u128 128),Z4054⟩,⟨Z1076,(R u109 Z2091 109),Z3577,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4158,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),(R u109 Z2103 109),Z3615⟩,⟨Z347,(R u82 Z1316 82),(R u110 Z2370 110),Z3864⟩,⟨(R u109 Z653 109),(R u127 (R u95 Z1589 95) 127),(R (R Z2752 u119 119) u125 125),Z3973⟩,⟨(R u18 Z891 18),(R u109 Z1892 109),(R u63 (R u61 Z3126 61) 63),Z4060⟩⟩,⟨⟨(R u65 Z125 65),(R u95 Z1160 95),(R (R Z2191 u47 47) u59 59),Z3680⟩,⟨(R u1 Z420 1),(R Z1391 u123 123),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R Z745 u31 31),(R Z1658 u128 128),(R (R Z2881 u55 55) u64 64),Z3989⟩,⟨Z935,(R u110 (R u98 Z1949 98) 110),Z3333,(R Z4078 u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z1222,Z2228,Z3760⟩,⟨Z518,Z1433,(R (R Z2642 u119 119) u123 123),(R Z3928 u76 76)⟩,⟨Z783,Z1778,Z2958,Z4023⟩,⟨(R u18 Z971 18),Z2016,Z3463,Z4110⟩⟩,⟨⟨Z315,Z1271,Z2266,Z3794⟩,⟨(R Z562 u76 76),Z1500,Z2691,Z3952⟩,⟨Z812,(R u98 Z1826 98),Z3071,Z4042⟩,⟨Z1038,Z2052,Z3536,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3619⟩,⟨Z377,Z1341,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3875⟩,⟨(R u109 Z660 109),(R u127 (R u95 Z1597 95) 127),Z2768,Z3977⟩,⟨(R u82 Z903 82),(R Z1901 u97 97),(R u63 (R u61 Z3139 61) 63),(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1186,Z2198,Z3688⟩,⟨(R u1 Z426 1),Z1398,(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z4006⟩,⟨Z940,(R (R Z1982 u47 47) u55 55),Z3351,Z4087⟩⟩,⟨⟨(R u65 Z233 65),Z1227,Z2233,Z3764⟩,⟨Z524,(R u61 Z1454 61),Z2652,(R Z3934 u76 76)⟩,⟨Z787,Z1782,(R (R Z2964 u123 123) u125 125),Z4028⟩,⟨(R u18 Z983 18),Z2025,Z3488,Z4115⟩⟩,⟨⟨Z320,Z1282,(R Z2275 u76 76),Z3826⟩,⟨Z588,Z1504,Z2697,Z3958⟩,⟨Z819,(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),Z4046⟩,⟨Z1058,Z2056,Z3543,Z4143⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4166 u126 126),Z88,Z88⟩,Z1129,(R u110 (R u98 Z2148 98) 110),Z3635⟩,⟨Z401,(R (R Z1367 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3897⟩,⟨Z671,Z1606,Z2789,Z3981⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),(R (R Z3203 u46 46) u64 64),Z4070⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1191,(R (R Z2219 u111 111) u123 123),Z3706⟩,⟨(R u65 Z449 65),Z1402,Z2604,(R Z3918 u76 76)⟩,⟨(R u95 Z767 95),(R u98 Z1736 98),Z2912,Z4011⟩,⟨Z953,(R (R Z2005 u111 111) u119 119),Z3434,Z4097⟩⟩,⟨⟨Z262,Z1235,Z2241,Z3773⟩,⟨Z531,(R u61 Z1466 61),Z2671,(R Z3938 u76 76)⟩,⟨Z791,Z1792,Z2981,Z4032⟩,⟨(R u82 Z999 82),Z2041,Z3495,Z4119⟩⟩,⟨⟨Z333,(R u18 Z1293 18),(R u109 Z2320 109),Z3831⟩,⟨Z620,Z1514,Z2732,Z3963⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z3112,Z4050⟩,⟨Z1069,Z2064,Z3566,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1154 u31 31) u55 55),(R u110 (R u98 Z2160 98) 110),Z3644⟩,⟨Z406,(R u95 Z1373 95),(R Z2537 u97 97),Z3902⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2859,Z3985⟩,⟨Z917,(R u98 Z1937 98),Z3324,Z4074⟩⟩,⟨⟨(R u1 Z205 1),Z1202,Z2223,Z3722⟩,⟨(R (R Z509 u66 66) u76 76),Z1407,(R (R Z2620 u55 55) u59 59),(R Z3923 u76 76)⟩,⟨Z779,Z1746,(R u61 Z2931 61),Z4018⟩,⟨Z964,(R (R Z2010 u111 111) u119 119),Z3452,Z4105⟩⟩,⟨⟨Z308,Z1247,Z2254,Z3789⟩,⟨Z557,(R u95 Z1485 95),Z2680,Z3944⟩,⟨Z795,Z1799,Z3001,Z4036⟩,⟨(R u82 Z1009 82),Z2045,Z3501,(R Z4123 u126 126)⟩⟩,⟨⟨Z342,(R u18 Z1303 18),(R u110 (R u109 Z2359 109) 110),Z3854⟩,⟨(R Z643 u45 45),(R Z1548 u126 126),(R (R Z2747 u119 119) u125 125),Z3967⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1877 u45 45),(R (R Z3120 u123 123) u128 128),Z4056⟩,⟨(R u18 Z1077 18),Z2093,Z3578,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
