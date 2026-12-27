import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2546919 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 14362312790) (lf 548883) (lf 548883)) (lf 97318524526737) (lf 1540279456911474710) (lf 3457327)) (node (lf 46731190542357) (lf 66524279136281) (lf 121510733389981) (lf 3375473)) (node (lf 35736342749213) (lf 811075) (lf 9150634525732254580904) (lf 102265050841116)) (node (lf 11879653543) (lf 1504246261309063182) (lf 16712016089) (lf 12214640694))) (node (node (node (lf 1269903) (lf 15033401440) (lf 1269903) (lf 1269903)) (lf 32439150206995) (lf 53332287348761) (lf 3506497)) (node (lf 12215107735) (lf 3959840811) (lf 15101304993) (lf 3187075)) (node (lf 53330676293657) (lf 127008023060679) (lf 68727060930605) (lf 105563719991326)) (node (lf 129204361732267) (lf 62128917192781) (lf 8389566557) (lf 126456320278586))) (node (node (node (lf 10671497359) (lf 15436054630) (lf 10671497359) (lf 10671497359)) (lf 93091568025198314593337364) (lf 9150593986187843240136) (lf 3457359)) (node (lf 102815008792731) (lf 68723839311931) (lf 2007269) (lf 119856431841296)) (node (lf 811043) (lf 15638077641) (lf 16175145137) (lf 12482723875)) (node (lf 12684992683) (lf 132506252353681) (lf 3187075) (lf 133053792796736))) (node (node (lf 6493974569610265067656) (lf 101717107957911) (lf 120960977551514) (lf 3490145)) (node (lf 1302559) (lf 35738222010417) (lf 62129454243913) (lf 548888)) (node (lf 100617059377319) (lf 5436448843) (lf 112434528969722038816768052) (lf 123156980039726)) (node (lf 792729753094504590) (lf 5973385299) (lf 3326235) (lf 123159127523406)))) (node (node (node (node (lf 2617368583) (lf 126458467762266) (lf 2617368583) (lf 2617368583)) (lf 132503030849705) (lf 119311441748119) (lf 3309875)) (node (lf 30238247673875) (lf 66524816023577) (lf 1008927827197329564) (lf 3506545)) (node (lf 53328528793625) (lf 1745097) (lf 130307900334283) (lf 119857237147676)) (node (lf 12416589993) (lf 114363102478534) (lf 1024115) (lf 131953610063926))) (node (node (node (lf 1663131) (lf 16107044965) (lf 1663131) (lf 1663131)) (lf 133603213615283) (lf 53332287332377) (lf 3195205)) (node (lf 84626873552489231146975240) (lf 103916399648923) (lf 106994141370980030466244642) (lf 3391869)) (node (lf 123705863954589) (lf 126458200129735) (lf 1080994218402152620) (lf 119857371365406)) (node (lf 129205167055019) (lf 132505178595533) (lf 8389369917) (lf 136351925076026))) (node (node (node (lf 113810124972175) (lf 15704490090) (lf 113810124972175) (lf 113810124972175)) (lf 16443154611) (lf 1117015867454554312) (lf 3277139)) (node (lf 120409073885339) (lf 35738221912093) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 1482921) (lf 1663051) (lf 7852679219) (lf 14630469667)) (node (lf 12684992653) (lf 8855446076609772716176) (lf 3326211) (lf 14362001475))) (node (node (lf 7674638256168252850312) (lf 101167352135830) (lf 53332555817045) (lf 3309923)) (node (lf 1288047087694594062) (lf 1441187618644951072) (lf 66528037642281) (lf 15033171992)) (node (lf 100067236446375) (lf 7315529805) (lf 134706483601589) (lf 128654538260526)) (node (lf 96218677297294) (lf 7852499029) (lf 3490079) (lf 128656685744206)))) (node (node (node (node (lf 13745036271623) (lf 136354072559706) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 118761685926038) (lf 3473719)) (node (lf 47832447000599) (lf 136902151184567) (lf 1843297) (lf 3309941)) (node (lf 18143888220177) (lf 125358554317000) (lf 129758144512202) (lf 131951865233436)) (node (lf 15637881001) (lf 1712209) (lf 942187) (lf 105565599039546))) (node (node (node (lf 11611021453) (lf 16643981413) (lf 11611021453) (lf 11611021453)) (lf 133053390684339) (lf 66526963769369) (lf 3342661)) (node (lf 17044376608787) (lf 103366643826842) (lf 133056612303075) (lf 85771570872336)) (node (lf 106113677893777) (lf 7047094345) (lf 62129454063665) (lf 126454441230366)) (node (lf 4094009387) (lf 114912858284177) (lf 2040049) (lf 117660629778496))) (node (node (node (lf 13892968591) (lf 136355683172466) (lf 13892968591) (lf 13892968591)) (lf 16443220149) (lf 6241869851) (lf 3424599)) (node (lf 14698373275) (lf 106115557187757) (lf 128108608413863) (lf 9664692240)) (node (lf 1876149) (lf 129206509478091) (lf 133605898215603) (lf 1015843)) (node (lf 1433647) (lf 102158438020455122562727954) (lf 3514795) (lf 15435874371))) (node (node (lf 1812127763) (lf 35737953558581) (lf 68725718605853) (lf 3457383)) (node (lf 720663361889681550) (lf 12953559201) (lf 132506789404873) (lf 15704342552)) (node (lf 126456052433063) (lf 15906480331) (lf 2039929) (lf 11677958190)) (node (lf 35737416622121) (lf 14295916693) (lf 3260709) (lf 13825441870)))) (node (node (node (node (lf 1171597) (lf 128657893703776) (lf 1171597) (lf 1171597)) (lf 132504104607889) (lf 53332287348821) (lf 3375425)) (node (lf 30238650327047) (lf 1531963) (lf 1585320401054597152) (lf 3424633)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 129207784521898) (lf 10603487262)) (node (lf 58827831894059) (lf 62127843434569) (lf 876603) (lf 119859250413626))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 4094107701) (lf 123709622509769) (lf 3244363)) (node (lf 50029859659795) (lf 1548349) (lf 958565) (lf 102264245534736)) (node (lf 1008911880453062800) (lf 14564270279) (lf 1657386792259289136) (lf 136350046027806)) (node (lf 7315267629) (lf 123709085556881) (lf 1974465) (lf 15369502784))) (node (node (lf 26940249612303) (lf 1396146674501828630) (lf 121510733439131) (lf 3318163)) (node (lf 121508719763613) (lf 106115557138589) (lf 127558852591782) (lf 11677319192)) (node (lf 56628540153895) (lf 14698537163) (lf 133605831098546) (lf 11677491246)) (node (lf 1360113478899384334) (lf 133605361377491) (lf 3424537) (lf 16643981379))) (node (node (lf 5570256915) (lf 35737953558553) (lf 123709890978005) (lf 3211625)) (node (lf 87421510402190) (lf 869298094524989600) (lf 136905372803273) (lf 1015832)) (node (lf 3288670217) (lf 15906480269) (lf 1693419988130136120) (lf 113261912113206)) (node (lf 62125695688721) (lf 14832803989) (lf 3162411) (lf 128657222615126))))) (node (node (node (node (node (lf 1161964990027153414) (lf 123159932829786) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 132503030849709) (lf 1540279456911376406) (lf 3506479)) (node (lf 14228553877) (lf 35737953542169) (lf 123709890928797) (lf 3441009)) (node (lf 53328528793629) (lf 696397) (lf 9150666052578913616040) (lf 105563585773596)) (node (lf 12416524455) (lf 1504246261309030414) (lf 16712016057) (lf 15369420854))) (node (node (node (lf 1400975) (lf 15435874405) (lf 1400975) (lf 1400975)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3522881)) (node (lf 14362591383) (lf 3959840795) (lf 15101206689) (lf 3219847)) (node (lf 53330676293649) (lf 127008023109831) (lf 132507057873101) (lf 10603749406)) (node (lf 12550774955) (lf 62128917192777) (lf 8389566525) (lf 128655343566906))) (node (node (node (lf 11745239183) (lf 131957099724906) (lf 11745239183) (lf 11745239183)) (lf 12416622771) (lf 1008925627905638600) (lf 3490127)) (node (lf 120407194837147) (lf 68723570860061) (lf 1892455) (lf 123154966773776)) (node (lf 827437) (lf 15638143177) (lf 16174948529) (lf 12885426211)) (node (lf 15906218155) (lf 8855446076609906966728) (lf 3227907) (lf 136352327729216))) (node (node (lf 7674566190327676371080) (lf 101717107859607) (lf 990912328639266970) (lf 3514795)) (node (lf 18144022454295) (lf 1441187618913452080) (lf 66527500755017) (lf 13825064984)) (node (lf 127005338443943) (lf 6241755211) (lf 112434676543674628493180980) (lf 11677769774)) (node (lf 96768768688294) (lf 6241820755) (lf 3359007) (lf 13825253454)))) (node (node (node (node (lf 4764852231) (lf 128657491050586) (lf 4764852231) (lf 4764852231)) (lf 106114751783057) (lf 119311441649815) (lf 3391797)) (node (lf 30238650343447) (lf 106115288719541) (lf 1008927827197264028) (lf 3539313)) (node (lf 35736342749201) (lf 1876169) (lf 130307900334251) (lf 123155772080156)) (node (lf 11879653513) (lf 114363102478478) (lf 1024107) (lf 133053121708086))) (node (node (node (lf 1663147) (lf 16108003440) (lf 1663147) (lf 1663147)) (lf 133603213631667) (lf 66526426865689) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 133606435250403) (lf 3416479)) (node (lf 106113677910161) (lf 1646665) (lf 1067481769849749676) (lf 123155906297886)) (node (lf 15772016811) (lf 114912858316945) (lf 68727329366077) (lf 12483264570))) (node (node (node (lf 113811198713999) (lf 133057014022256) (lf 113811198713999) (lf 113811198713999)) (lf 12685090997) (lf 1794139) (lf 3293523)) (node (lf 12550660251) (lf 68723839311917) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 1876137) (lf 58829979639883) (lf 63228563054643) (lf 16107044899)) (node (lf 15906349229) (lf 1728595) (lf 3350935) (lf 14630469699))) (node (node (lf 7674638256168252833928) (lf 101167352037526) (lf 53332555817037) (lf 3342691)) (node (lf 1288047087694561294) (lf 11806208974138999439392) (lf 108807456308923179341512744) (lf 827416)) (node (lf 1035927981531660455) (lf 7315628109) (lf 1117027414004498612) (lf 131953073193006)) (node (lf 1450033) (lf 14564368595) (lf 3522847) (lf 131955220676686)))) (node (node (node (node (lf 40133852274697) (lf 14630748250) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 118761685827734) (lf 3506487)) (node (lf 30238650327059) (lf 136901614297257) (lf 1585320401323098192) (lf 3342709)) (node (lf 35736342732825) (lf 1630279) (lf 129758144512170) (lf 133051376877596)) (node (lf 15637749897) (lf 53331750412365) (lf 942171) (lf 12482797626))) (node (node (node (lf 1171471) (lf 16644874360) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 66526426767385) (lf 3162439)) (node (lf 32437673631771) (lf 103366643761306) (lf 827491) (lf 86871082516496)) (node (lf 123705863938193) (lf 7047159881) (lf 1657386792527921232) (lf 128653464518686)) (node (lf 3020251149) (lf 132506252353743) (lf 2040033) (lf 119859653066816))) (node (node (node (lf 113811198828687) (lf 16241361010) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 6107586587) (lf 3473751)) (node (lf 33537051025429) (lf 106115557187741) (lf 127008828350631) (lf 10469212184)) (node (lf 125356406571176) (lf 129207314784459) (lf 134156727894226) (lf 100067235512366)) (node (lf 26941189316623) (lf 120410953392339) (lf 3547567) (lf 15704342595))) (node (node (lf 3422740499) (lf 31339772813337) (lf 68725987057749) (lf 3506535)) (node (lf 87971601793174) (lf 12953526449) (lf 132506789404841) (lf 16107044888)) (node (lf 1384489) (lf 14832771277) (lf 66528306077785) (lf 102266795671606)) (node (lf 62125695688745) (lf 14832836821) (lf 3309861) (lf 119861129461846)))) (node (node (node (node (lf 1269901) (lf 131956428636256) (lf 1269901) (lf 1269901)) (lf 8855234388183685070992) (lf 66526426882133) (lf 3408193)) (node (lf 47830836371463) (lf 4094124083) (lf 12986944727638820388896) (lf 3449251)) (node (lf 53330676293661) (lf 98531217821732469624815622) (lf 1941613) (lf 95668115193886)) (node (lf 10994736881380184383522) (lf 62128917192783) (lf 745531) (lf 123157785346106))) (node (node (node (lf 25840603750407) (lf 131956831289446) (lf 25840603750407) (lf 25840603750407)) (lf 7852204085) (lf 136904298930391) (lf 3342667)) (node (lf 50031738740763) (lf 35738222026805) (lf 1876195) (lf 105562780467216)) (node (lf 319523) (lf 15638012103) (lf 16175177937) (lf 10604216350)) (node (lf 7315365933) (lf 132505178579089) (lf 1843393) (lf 126456722931776))) (node (node (lf 44532435656719) (lf 1396146674501730326) (lf 120960977617098) (lf 3375457)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 127008761233574) (lf 12214255640)) (node (lf 56628540203047) (lf 15772278987) (lf 2007157) (lf 113261375242286)) (node (lf 1360112928808026126) (lf 119861130461395) (lf 3490073) (lf 1015875))) (node (node (lf 5570453523) (lf 66524816023607) (lf 123709890977997) (lf 3309929)) (node (lf 1318945) (lf 581699) (lf 136904835670185) (lf 86871887822876)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 1693419987324829752) (lf 117659958689846)) (node (lf 62126769446953) (lf 1761367) (lf 3326251) (lf 131955757547606))))) (node (node (node (node (node (lf 1006706695) (lf 14630559834) (lf 1006706695) (lf 1006706695)) (lf 106114751783081) (lf 1540278906820018198) (lf 3522863)) (node (lf 1237015) (lf 66524816023605) (lf 123709890863261) (lf 3457393)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 1925227) (lf 10469531676)) (node (lf 11342766217) (lf 1504245711217672206) (lf 16711884985) (lf 126456051843126))) (node (node (node (lf 1663119) (lf 15436914790) (lf 1663119) (lf 1663119)) (lf 102816619602099) (lf 66526426882073) (lf 3547567)) (node (lf 14362787991) (lf 3959775259) (lf 1013430876934635680) (lf 3342715)) (node (lf 88521357631633) (lf 117661570236615) (lf 132507057873069) (lf 113260301500446)) (node (lf 129205167038635) (lf 62128917192721) (lf 8389501021) (lf 131953878499386))) (node (node (node (lf 13892722831) (lf 133056611369066) (lf 13892722831) (lf 13892722831)) (lf 12685058227) (lf 1117015867454570708) (lf 3539279)) (node (lf 12550643867) (lf 35738221977629) (lf 1612345848116297798) (lf 15369109520)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1085497268139327664) (lf 548899)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 3285391) (lf 12885917760))) (node (node (lf 7674638247921714299016) (lf 100617327796375) (lf 120410617757850) (lf 3539297)) (node (lf 18144022454287) (lf 1441187618913452064) (lf 66527500754985) (lf 14362001432)) (node (lf 127005875314855) (lf 5167996941) (lf 136905641320661) (lf 15369355310)) (node (lf 96768768688270) (lf 7852433491) (lf 3440927) (lf 15369617486)))) (node (node (node (node (lf 2617434119) (lf 131956025983066) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 118211661586583) (lf 3359031)) (node (lf 47830836387863) (lf 136901614297269) (lf 995415378645057692) (lf 3178869)) (node (lf 53328528793617) (lf 1745101) (lf 130307900137643) (lf 10469810204)) (node (lf 15637815465) (lf 114363102445710) (lf 1024091) (lf 136351656640566))) (node (node (node (lf 909820593553129612) (lf 16241279077) (lf 909820593553129612) (lf 909820593553129612)) (lf 102266796671155) (lf 66526963769417) (lf 3260741)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 128658297356515) (lf 3383707)) (node (lf 123705863954577) (lf 7047028807) (lf 1080994217999302828) (lf 10604027934)) (node (lf 15772115115) (lf 123709085573321) (lf 68726792364093) (lf 12885450816))) (node (node (node (lf 11745353871) (lf 136355548954736) (lf 11745353871) (lf 11745353871)) (lf 16443187381) (lf 6241869907) (lf 3342675)) (node (lf 14698143899) (lf 68723839311901) (lf 128108608643271) (lf 133050571571216)) (node (lf 1482925) (lf 12175328519691929477186) (lf 134706483716307) (lf 16241279011)) (node (lf 15906218125) (lf 47834460741651) (lf 3449251) (lf 15033172035))) (node (node (lf 1812111379) (lf 100617260679318) (lf 68725987057755) (lf 3359079)) (node (lf 1288046537603203086) (lf 12953559225) (lf 108807751456828358694338600) (lf 1875992)) (node (lf 126455515512999) (lf 14027432139) (lf 1103514964915290292) (lf 133052584837166)) (node (lf 35737416622125) (lf 14832804051) (lf 3178789) (lf 133054732320846)))) (node (node (node (node (lf 110512261177481) (lf 15369764960) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 118211594469526) (lf 3522871)) (node (lf 47830836371475) (lf 1116994424628740264) (lf 1585320401323098144) (lf 3252619)) (node (lf 53328528777241) (lf 47834058006599) (lf 129758144315562) (lf 136349911810076)) (node (lf 8560118009301034123400) (lf 62127843434573) (lf 942139) (lf 113262180548666))) (node (node (node (lf 25840603766799) (lf 1015909) (lf 25840603766799) (lf 25840603766799)) (lf 4094074931) (lf 123709622509781) (lf 3211591)) (node (lf 50029859676187) (lf 846779546229620890) (lf 860261) (lf 95667175669776)) (node (lf 123708011454621) (lf 7047028745) (lf 1657386792527921200) (lf 131951999451166)) (node (lf 7315234859) (lf 123709085573265) (lf 2040001) (lf 123158187999296))) (node (node (node (lf 927837191354318991) (lf 16644014200) (lf 927837191354318991) (lf 927837191354318991)) (lf 31339772698647) (lf 6107521051) (lf 3490135)) (node (lf 51131384569883) (lf 103916399665309) (lf 127558852821190) (lf 10603446296)) (node (lf 1368103) (lf 14698520779) (lf 134156727894194) (lf 102266258800686)) (node (lf 1360113478899417126) (lf 133605092925651) (lf 3457297) (lf 16107044931))) (node (node (lf 5570224147) (lf 66524279136309) (lf 68725987057741) (lf 3539303)) (node (lf 87971601793166) (lf 12953526433) (lf 136904835915977) (lf 16241279000)) (node (lf 3825541159) (lf 15906513101) (lf 1693419988130267224) (lf 105565330604086)) (node (lf 35737416622097) (lf 16443449557) (lf 3326245) (lf 123159664394326)))) (node (node (node (node (lf 1400973) (lf 133055940280416) (lf 1400973) (lf 1400973)) (lf 8855301943827363070096) (lf 53332287348809) (lf 3440961)) (node (lf 47832447049751) (lf 4094124075) (lf 15101305049) (lf 3539321)) (node (lf 35736342700049) (lf 118211393167559) (lf 68727060930667) (lf 100066161770526)) (node (lf 102816082665643) (lf 53331750412305) (lf 13946297028757492023354) (lf 12483076154))) (node (node (node (lf 43432789794823) (lf 133056342933606) (lf 43432789794823) (lf 43432789794823)) (lf 4094074901) (lf 136903762043081) (lf 3359055)) (node (lf 10404369013426366930962) (lf 35738222026797) (lf 1908965) (lf 9664225296)) (node (lf 352291) (lf 13490512009) (lf 16175177905) (lf 11677319203)) (node (lf 7315234829) (lf 123709085524113) (lf 136355549806784) (lf 128655746220096))) (node (node (lf 82209907429036952849072140) (lf 1396146124410372118) (lf 990912328639266970) (lf 3440993)) (node (lf 8117288054694580748428) (lf 864795044384964764) (lf 1908841) (lf 12482723864)) (node (lf 56628540137479) (lf 15772377291) (lf 68727597867093) (lf 117659421818926)) (node (lf 97318524477583) (lf 133055269994707) (lf 3522841) (lf 117661569302606))) (node (node (lf 15944596496403) (lf 31339772715033) (lf 123709890977949) (lf 3342697)) (node (lf 18144022470681) (lf 614467) (lf 9150666052579048063144) (lf 95667980976156)) (node (lf 7046897705) (lf 1695823) (lf 16712114409) (lf 119858981978166)) (node (lf 62126769446929) (lf 48934106488855) (lf 3359023) (lf 133055269191766))))) (node (node (node (node (node (lf 1543626759) (lf 15369715802) (lf 1543626759) (lf 1543626759)) (lf 97318524493969) (lf 119311441748167) (lf 3277107)) (node (lf 17044108140563) (lf 35737953443865) (lf 1008927827197329612) (lf 3482023)) (node (lf 35736342749209) (lf 1679561) (lf 59930564976683) (lf 113260167282716)) (node (lf 15637749927) (lf 114912858267791) (lf 1121530463204868280) (lf 128655075131446))) (node (node (node (lf 1400987) (lf 15705350250) (lf 1400987) (lf 1400987)) (lf 133602945179827) (lf 66526963769429) (lf 3178821)) (node (lf 48930482233367) (lf 103916399648939) (lf 1859683) (lf 3375485)) (node (lf 106113677910173) (lf 126457663258823) (lf 1080994218402152652) (lf 117658348077086)) (node (lf 12550791339) (lf 123709085573325) (lf 8389500989) (lf 133053390143546))) (node (node (node (lf 96217938927759) (lf 136355146301546) (lf 96217938927759) (lf 96217938927759)) (lf 12148170901) (lf 1117015867454570696) (lf 3162451)) (node (lf 14698127515) (lf 68723839311925) (lf 1612345848116297766) (lf 126453501706256)) (node (lf 1417385) (lf 15638012041) (lf 1990771) (lf 13825064995)) (node (lf 15906250925) (lf 8855446076609906933904) (lf 3293443) (lf 13825065027))) (node (node (lf 7674638256168252850316) (lf 101167352135846) (lf 1810525) (lf 3162467)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 66528037642313) (lf 14630469656)) (node (lf 127005875364007) (lf 6241787981) (lf 136905641320629) (lf 126455514972206)) (node (lf 96768768655502) (lf 6241853525) (lf 3473695) (lf 126457662455886)))) (node (node (node (node (lf 4764917767) (lf 133055537627226) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 118761685926086) (lf 3424567)) (node (lf 30238247673863) (lf 106115288719529) (lf 1008927826794610844) (lf 3277173)) (node (lf 53330676293663) (lf 1876173) (lf 129207851638955) (lf 128653330300956)) (node (lf 12416524425) (lf 113813011087502) (lf 1024059) (lf 12214829110))) (node (node (node (lf 10537279629) (lf 16242221170) (lf 10537279629) (lf 10537279629)) (lf 133053122248883) (lf 53332287234073) (lf 3293509)) (node (lf 1269787) (lf 103366643826858) (lf 133056343867619) (lf 9663873040)) (node (lf 123708011454623) (lf 5973352521) (lf 1974385) (lf 15369224222)) (node (lf 3288703019) (lf 132505178595529) (lf 14020088509751603462204) (lf 113262583201856))) (node (node (node (lf 13892837519) (lf 16107143280) (lf 13892837519) (lf 13892837519)) (lf 12685058197) (lf 6241869899) (lf 3359063)) (node (lf 120409073901723) (lf 106115557187765) (lf 128108608643239) (lf 136349106503696)) (node (lf 1876141) (lf 120410416455883) (lf 134706483716275) (lf 16643981347)) (node (lf 8707709976289488486540) (lf 63228026216531) (lf 3482023) (lf 827459))) (node (node (lf 3422724115) (lf 1515577) (lf 53332555816989) (lf 3424615)) (node (lf 88521357615255) (lf 12953559217) (lf 108807751488355205353373736) (lf 15435874328)) (node (lf 126456052383911) (lf 14832738507) (lf 1117027413064843444) (lf 136351119769646)) (node (lf 62125695688749) (lf 16443416787) (lf 3195173) (lf 136353267253326)))) (node (node (node (node (lf 13423149193) (lf 126458870415456) (lf 13423149193) (lf 13423149193)) (lf 132503030800529) (lf 1777753) (lf 3350935)) (node (lf 47832446984211) (lf 1116998273120764072) (lf 1585320401323032608) (lf 3375481)) (node (lf 35736342732817) (lf 56630687948871) (lf 1062978719843958954) (lf 10469998620)) (node (lf 1400875) (lf 53331750412361) (lf 876635) (lf 117660227125306))) (node (node (node (lf 43432789811215) (lf 1876092) (lf 43432789811215) (lf 43432789811215)) (lf 7852171315) (lf 136903762043093) (lf 3162443)) (node (lf 32437673615379) (lf 102816283967642) (lf 893029) (lf 100065222246416)) (node (lf 1008911880453079196) (lf 14027399367) (lf 1657386792527724592) (lf 133051511095326)) (node (lf 4094042157) (lf 132505178595473) (lf 1974497) (lf 12885729344))) (node (node (lf 1187857) (lf 1396146674501828646) (lf 121510733439179) (lf 3539287)) (node (lf 121508719730843) (lf 103916399599773) (lf 127558852821158) (lf 286744)) (node (lf 30239724216359) (lf 129207314800843) (lf 134156727763122) (lf 105564793733166)) (node (lf 1360113478899417102) (lf 133605361361107) (lf 3490065) (lf 16241279043))) (node (node (lf 3422773267) (lf 35737953558569) (lf 68725987057693) (lf 3178857)) (node (lf 87971601760398) (lf 12953460897) (lf 136904835915945) (lf 16643981336)) (node (lf 3825606697) (lf 15906611405) (lf 1693419988130267192) (lf 12214362166)) (node (lf 62126769446959) (lf 16443482325) (lf 3309863) (lf 15369683030)))) (node (node (node (node (lf 1663117) (lf 136354475212896) (lf 1663117) (lf 1663117)) (lf 1466419) (lf 66526963769431) (lf 3473729)) (node (lf 118209782210711) (lf 4094124059) (lf 15101305041) (lf 3162491)) (node (lf 53328528744465) (lf 127007486189767) (lf 68727060930637) (lf 102265185058846)) (node (lf 11745468587) (lf 62127843434513) (lf 8389566573) (lf 15369453626))) (node (node (node (lf 43433863667727) (lf 136354877866086) (lf 43433863667727) (lf 43433863667727)) (lf 7852236853) (lf 136904298930377) (lf 3440975)) (node (lf 10671595675) (lf 35738222026781) (lf 1941733) (lf 113259361976336)) (node (lf 417827) (lf 14564335817) (lf 16175145169) (lf 12214255651)) (node (lf 11879686315) (lf 132505178546321) (lf 3162371) (lf 131954281152576))) (node (node (lf 82209907429036952849072136) (lf 101717107957927) (lf 120960977617050) (lf 3473761)) (node (lf 8117414157133615939724) (lf 1581121) (lf 66528037642343) (lf 12885426200)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 66528305913909) (lf 119858445107246)) (node (lf 96218744414351) (lf 133055538430163) (lf 3244315) (lf 119860592590926))) (node (node (lf 29139004497941) (lf 66524279136297) (lf 121510733455517) (lf 3285391)) (node (lf 18144022470673) (lf 680003) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 7046766601) (lf 1504246261309063238) (lf 16712114361) (lf 123157516910646)) (node (lf 106114751783085) (lf 1540279456911474758) (lf 3440943) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8242bc3d9081d 0x1d5a42cc6c303f2 0x1aea42dc1f903fa 0x216e42d86b503ee) (w 0xc4242ec39b06fd 0xcdc1c5485f867e 0xd40eb4861871e 0x2196356866c90c7)) (q (w 0x1ab42f148678c32 0x39c434c6190bc7 0x21b634d85fe90d7 0x137c40f486f8cde) (w 0x10c43774871902e 0x21d6356861890e7 0x21de073886905cd 0x213440d84310de5))) (q (q (w 0x21ee1d5838a90f3 0xba4311c5d30c45 0x20fc439881690fb 0xba42e8862090e7) (w 0x1a6c34c487f8bd2 0x1a0a441c61d1103 0x1122442c6990d36 0x12ac26a4887867e)) (q (w 0x222e35685fc9113 0x1a64446c69b0cb9 0x15e4447c4990d33 0x224e08784989123) (w 0x196a44ac4df0ae9 0x226607588978bc6 0x225244dc6ad0d2d 0x1ab432d489d9102)))) (q (q (q (w 0x228634d861c913f 0x17f2451c5cf0ce1 0x226c30645fd90ea 0x229621886e490eb) (w 0x140a453c35708b5 0xf6422d48a9830e 0x22b61b6885e9157 0x1ab434048af871a)) (q (w 0xeac1d883109163 0xe3c43083288757 0x22d62e985ea9167 0x7a22ebc6630bad) (w 0x56c0ea48b78352 0x22ee11582689173 0x1ba245ec88b0d01 0x8ac15748bf884a))) (q (q (w 0x230e0fb82e89183 0x2316406846f0e21 0x231e30086870bcd 0x1c7a464c313071d) (w 0x200a465c71b0352 0x47c36f48cd8b36 0xe9408f8498919f 0x165c2cc879891a3)) (q (w 0x22be457838e91a7 0xd641c7802108c1 0x13640c8826691ab 0x42c36148d782ca) (w 0x4b407b48d9821e 0x237604f80f891b7 0x154a46fc27b04ad 0x23861ea841107ea))))) (q (q (q (q (w 0x14d2126c24d0add 0x104a0f9c1f309d2 0x14d2471c337067e 0x23962bd8885910a) (w 0x239e0f280250a29 0x3aa474c8c701d1 0x8b2475c1090116 0xfac45648ed8486)) (q (w 0x23be0b384d6915b 0x23c6173886901d5 0x1982479c04d0ea5 0x23de31088f58cc6) (w 0x1a1c32048f9892e 0x23f6331864291f7 0x173430748ff8c06 0x240e44b84969203))) (q (q (w 0x24163cc858d0f55 0x241e06280c70f31 0x18c247cc8f905cd 0x24262fa83050b96) (w 0xe22485c3ad0621 0x11ec485490d8646 0x18062e786009217 0xc42487c61f03b2)) (q (w 0x1ab430643a7874e 0x244e44185789223 0x96c48ac9110c31 0x24662e88612922f) (w 0x194248dc5e904b6 0x247e2f2891d8d36 0x1ab432749218806 0x1792492c6971247)))) (q (q (q (w 0x174c34549279202 0x246412e49298a72 0x174c302492b8bd2 0x24b648e863e8ba7) (w 0x9b2497c19f03c9 0x107c3c6493182ce 0x196a499c77f0ef6 0x1aac35449359246)) (q (w 0x17462e885e88d53 0x17a6065804f01e9 0x1dc449bc1ff02a5 0x17143034939906e) (w 0x1dc22e2c5f10446 0x54a2f8c939040a 0x189c18246078fee 0x24e641b81528fef))) (q (q (w 0x172e0a285cb0be9 0x3d22fac35908c1 0x13042aa493b809a 0xaba49fc4bb127b) (w 0x250e1588941804e 0x32c07a8023056d 0x764445865a928b 0x252647b82e6928f)) (q (w 0x78a4a5c0cf01f1 0x13407c494d8352 0x13c3d7494f8196 0x254e0d4851492a3) (w 0xb9a4aac4ab0a25 0x16d437b4957921e 0x256e356863c92b3 0x19bc264495d8cb6)))))) (q (q (q (q (q (w 0x258647d85e692bf 0x17344af49638706 0x21b6436860e8b9b 0x257e1c680250711) (w 0x202a4b2c92101d5 0x234e46987a30b36 0x7a24b3c35908b5 0xafc38b496982ce)) (q (w 0xb343b8496b8582 0xb34424496d8dfa 0x21fc075496f8e1e 0x1c2c05a880292e3) (w 0x12ec260855292e7 0x1440d381e492eb 0x76446380ea92ef 0x25ee2e7868492f3))) (q (q (w 0x25f63ae841f0edd 0x1c2c41084711005 0x7040e5851488e3 0x12fc1ba852c92ff) (w 0xc2418683c89303 0x51c0a682948793 0x26160fa82e89307 0x1824c3c3cb08c9)) (q (w 0x20224c4c01d0046 0xaba4c5c77d02b6 0x1a5c2bd498d843e 0x26461c8838c931f) (w 0x264e121824b0561 0x16fa4cac86d03b5 0xc2f689978d42 0x10c42bc4999828a)))) (q (q (q (w 0x267643a85789337 0xb9a4cfc1550995 0xa4d0c1d70bfa 0x15ea2dfc5c10b7e) (w 0x123a2e0c25b10ea 0x9ec37b487587da 0x9ec3ab49a384f2 0x33c22f49a58ea6)) (q (w 0x26a61d78310934f 0x14424d5c2810af1 0xa044cd49ad86ae 0x26be0ad84ca9337) (w 0x1842257c4bb095d 0xa428c49b18b9e 0xe3a4dac0271367 0x9428c49b786ae))) (q (q (w 0x245446f49b98046 0x137c2bd49bb85d2 0x22c6458863c937b 0x7922e7c5cf0c3d) (w 0x173c34249bf8352 0x1c82342c2e90b9f 0x8c07a49c184f6 0x9e437449c3804e)) (q (w 0x271e48a8258938b 0x7140f249c985ca 0x6040f249cb8382 0x26c64d88670939b) (w 0x75a4e7c3d708b5 0x228417248bd917a 0x1a84323460f8c1e 0x18de35086368c8f))))) (q (q (q (q (w 0x242a450c0910dd1 0xd5c232490b88f2 0xcf419d819493a3 0x1dac0fa86ca832b) (w 0x27560e881f713a7 0xada4e9c85b13a5 0xa043e149d7832e 0x104419c832693b3)) (q (w 0xc7420949db882a 0xf6423249dd8872 0x278628e853693bf 0xe3a337c69b0cdd) (w 0x11ec23049e38646 0x279e010838a93cb 0x116a4f4c47b0621 0xb0c38149eb88f6))) (q (q (w 0x79401380f48587 0x27be1f9831093db 0x238e1b988e30822 0x10424f8c31d0711) (w 0x226c31e49f38672 0x27d61b7845e9137 0xc42456c8ad0825 0xc421a2c3f5068a)) (q (w 0xa5a4fbc4350872 0xfb418849f9828e 0x27f623c89e893f7 0x3d24ffc4250af1) (w 0x26c412d4a018942 0x156c2bb4a038992 0x281e1ae8464940b 0x14da1d3c3ad074d)))) (q (q (q (w 0x24a430248bd917a 0x24a60c1816c8c0b 0xc1400189970c4d 0x20403e80130022) (w 0x4e08880ab015a 0x3d203ec2510add 0x129c2aa49978082 0x282e115826c9413)) (q (w 0xaca506c22b056d 0x24240a24a0f85a2 0x10409680f49213 0x12b625d84ac9423) (w 0x1252509c3390649 0xc342454a159292 0xe9424c44898912 0x285e33186888917))) (q (q (w 0x154a50cc3d90821 0xf5c22f8a1b87ee 0x287e1ab8388943b 0x1d9c18b875b074e) (w 0x288618987650956 0x1252511c47d08bd 0x27cc20a4a258842 0x17162e2814493e7)) (q (w 0x1002513c2370a92 0x274a514c0e7123e 0x24224e9c1eb03ca 0x225c24a41bd837a) (w 0x27d64fa84649457 0x1562516c08d01cd 0x134c2574a2f8456 0xd0419b84d89463))))))) (q (q (q (q (q (q (w 0x117c014845a9467 0x96449380ea946b 0x28e616682e4946f 0x14aa489c91305c9) (w 0x33c158452b86ee 0x119428782b69477 0x25742494a3d819e 0xcf619e8016947f)) (q (w 0x100c520c9350931 0x92412882ae9487 0x291e44b8498948b 0x223c2bd4a4981d2) (w 0x2482447c4df0862 0x292e516808d0842 0x293635780ff0da5 0x1052035c01700d5))) (q (q (w 0x27340f44a4f8646 0x29462dd82dc939b 0xba24f3c02913cd 0x285c3304a5390b6) (w 0x285e11585548cc3 0x138627083a30a65 0x49452ac0c301e9 0x1db41ec875e94af)) (q (w 0x1b6252cc5890b1a 0x25741bf4a5b8212 0x195252fc49914bb 0x249c12c49199232) (w 0x1944446849494c3 0x39c2298400911b 0x189435685eb0c9e 0x3aa229c6650cb6)))) (q (q (q (w 0x39a2f5c401123e 0xe6c2994a63948e 0x27449080e694cb 0x299e0d68a0c9243) (w 0x1ad2534c3970931 0x6040b64a6b873a 0x29be08186fc94db 0x1dc252dca5b0929)) (q (w 0x18c41824a718b1a 0x29ce2c787708c63 0x29d63ab81210db1 0x2bc0648a6f01cd) (w 0x11fc537849494ef 0x109436c4a6f88ce 0x183644f860c94f3 0xe3a53dc04f01f1))) (q (q (w 0x29c43af4a7d809e 0x2440908a4294ff 0x108436c4a818db2 0x2a1633186549507) (w 0x344543c58f0ea9 0x2a2653f84650ee2 0x2a2e207835b064d 0x29fa546c58d0ebd)) (q (w 0x2a265448a8f86ba 0x2a4633286231471 0x3d230ac6250c29 0x2a0c3ae4a93804a) (w 0x2a465488494952b 0x124a539ca730ea9 0x117a54bc5330cc2 0x196c2f28a6f14ee))))) (q (q (q (q (w 0x193c32886ad0d36 0x100a537c09d0806 0x1b640488115111a 0x117c233847f0dfa) (w 0x1d4c537871b019e 0x29be2da8756911b 0x1ad253bc327081d 0x16407d81eb00ce)) (q (w 0x12438d40598066 0xca41c44a998d6a 0x2a761cd85369537 0xe0a54fc16d04cd) (w 0x18fc24c853700b2 0x1ab434d865b0d02 0xe6c1ff864f0ca2 0x27407340599506))) (q (q (w 0xc5c1e580588ca3 0xdd41bc8a9b0eb6 0x148c3b5876106e2 0x1d743b283d70622) (w 0x2a24538875f07b2 0x16cc02cc51b0ece 0x199c35086269543 0xe642ae84a9060a)) (q (w 0x19cc2998895098a 0x1ab433186810d2e 0x137c1ff864f0caa 0x2a6c3ad8a79062e) (w 0xdd43b88a590eba 0x1cf43ac835f06e2 0x146c28285470ec6 0x1dbc3b58a890796)))) (q (q (q (w 0x29fa1afc7671542 0xe66544831107ae 0xffa1afc76506be 0x16dc1af462794f2) (w 0x1964348405980b2 0xd7e18285630c5e 0x1002327c4df0989 0x99a32ac65d123a)) (q (w 0x89c2aa4667851e 0x9c23045678ace 0xdc41bb8a598a32 0xc1253cc3d70622) (w 0x29e43af462b8c56 0x12ac544876514e2 0xc9426a405980b2 0x135445484da94f3))) (q (q (w 0x2a2612882b09153 0x1464550c0230715 0x2a962558aa386b6 0x13fa4f5c35313d5) (w 0x24d42494aa7830e 0x11242084aa98806 0x2ab601389f49557 0x15ba317c62f0609)) (q (w 0x2abe2a985590492 0x2ac6144811305c9 0x2a62559c6990ae9 0x125a54cc10f0246) (w 0xdc55ac38112ba 0x1645568514956f 0x1d7c3b2831106a6 0x18f442e4aad94e2)))))) (q (q (q (q (q (w 0xfcc22d4ab98d5a 0x2af606884649577 0x2a2c28a802708c9 0xab45434a8b886e) (w 0x2a0255fc51508ca 0x3ec24b4a81882e 0x33c22f80f308ce 0x964042809d0e36)) (q (w 0x1d4c540858704de 0x163c26e87550456 0x196c3088673098a 0x190c35686870cc6) (w 0xe6c42e863d0c82 0xd241ab875b062e 0x87c2a984a7157e 0x1d742b285570ee2))) (q (q (w 0x1d843b587571516 0x1d7c2d985b10b6a 0x2ab43b3805914e2 0x28fe51f885c8c83) (w 0x1d4c540c09d04b1 0x87c2c787550456 0x217444d88949517 0x2b0621a8a769137)) (q (w 0x144c561c02b0a21 0x2b1e0aa8266958b 0x2b263b3864f0ed5 0x2b2e2bd888305c9) (w 0x18444d28a8b0e35 0x1d54343822b019e 0xc5c564858f0ce2 0x1dc422f88a70eb6)))) (q (q (q (w 0x1d9c2db85bb08f2 0x2a2e2a984a70aae 0x2b363ad8357157d 0x163c3aa822b1119) (w 0x2b34446c75f062e 0x2a2c3b0897d0ee2 0x1dbc55680590aae 0x29c43af87670c82)) (q (w 0x28bc5434acd8eba 0x15dc56489a5094e 0x1ab433186970ce6 0x137c1bf863d0c86) (w 0x244a31ec7670ed6 0x4cc212828912da 0x129435a86d901f6 0x1d5c31e8391073e))) (q (q (w 0x1dc42db85bb0ed6 0x297a31ec767062e 0x43c28085450722 0xb7438d8147038a) (w 0x1d541578a3d0192 0x22342ac858f0a1e 0x190455680590eca 0x1d9c18b83490ee2)) (q (w 0x29c43af85b90eae 0x1d844be889b0ed6 0xd243ad83170c7a 0xfdc22d845f114e) (w 0x2ab4566855b0ad2 0x1d7c3b386410ede 0x1dc2280c75d14e2 0x229c3b0875b111a))))) (q (q (q (q (w 0xfd41f985571516 0x1d9c3ae8501082e 0x1d7c320876f155a 0x229c53b450194e2) (w 0xfcc1ae845a8c7b 0x29c43af850114ee 0x2afc3b84641955a 0x1d7c02c864106ae)) (q (w 0x18f2320c55714e2 0x140432083f507ee 0x14065568a710ebe 0x229a31ec89f0cd9) (w 0xb4c158464188f2 0x28fa336c0c10c87 0x119c3ad83170736 0x119422f834906ae))) (q (q (w 0x223618b885c8d5b 0x2a3244dc323081d 0x12ac561489f86ae 0x1642808a3d92aa) (w 0x1a1c32986268a03 0x244a313cac90ce2 0xdc07446718512 0x2a2e1898382947f)) (q (w 0x3a2556c27905d1 0x15b24b1c03712c6 0x13042b5456d8982 0x936260824c8ad7) (w 0x13f22b7c4c10add 0x12f427f44fd897a 0x140e25e850289ff 0x149a296c4bf0a59)))) (q (q (q (w 0x12fc2944527897e 0xd1626083448a53 0x13aa03ec3f700f9 0x12e42b144eb896a) (w 0xc6e17d831a8ac7 0x66a1a6c2fd0699 0x12d4276419b827a 0x13be25a84ee89db)) (q (w 0x88a2b0c4b90ac1 0xbfc1e84223827e 0x57e09d815e87a3 0x12a218cc2fb0631) (w 0xb7c4e944a98282 0x12e625c8a2693a7 0xa2e3c5c70005 0x170c00145c98b92))) (q (q (w 0x170e2f681448007 0x5122f6c5ef0289 0x182c12041458be6 0x17be31483048483) (w 0x1672182c62d0609 0x1a7c2ce45f38d4a 0x90635582408b3b 0x17522ecc69b0bb1)) (q (w 0x198c2ed45d58d0e 0x177631285dc8bb7 0x17e2305c6a10c65 0x1a842ce45f98d42) (w 0x17b635185ec8b3b 0xa2f7c6a30bdd 0x1a5431540038d2a 0xc1633f83048c4b)))))))) (q (q (q (q (q (q (q (w 0x171a314c6590c95 0x196431745c78cb2 0x178630b85e08c57 0x17222fdc6170bf5) (w 0xc0425445c98c2e 0x12ec25844a98966 0x1f6260807c8963 0x292a259c13f0971)) (q (w 0x1d941cc44b98212 0x108c20d862a8733 0x108e33484a88837 0x16dc2d986270edd) (w 0x28841a98511094e 0xf641a9875d0a22 0x14041e5805914fe 0x28f21ccc399061a))) (q (q (w 0x23b21ccc39900b2 0x162c3b8461784c2 0x18b615f82e48c4f 0x18be17385cf0a6d) (w 0x1002319c5c70c11 0x1da2325c579124a 0xe661cc86278c4e 0xcc201892d0709)) (q (w 0xfb450d4659810a 0x15541f785588cc7 0x1a1e4b080e88cff 0x172a34ac0e90e35) (w 0x15bc2ab469b8596 0x37c12780828d3f 0x15ea350c0dd049f 0x1a9617486a39106)))) (q (q (q (w 0x2822343c6870701 0xf2c22f46ab843e 0x192a441c401015e 0x70c296464b8122) (w 0x144450dc5191413 0x289e04284129443 0x192a525c0910801 0x19e4275464b8502)) (q (w 0x16243b84abf8bda 0xe64566c76d1587 0x148428f8908959f 0x2b4604280f29213) (w 0x2b4e1e5834908b5 0x14e2510c3571441 0xffa56ac2e90b9e 0x2c18d4ad7926a))) (q (q (w 0xc6e0be84ea8017 0xb9256cc6230c89 0xf7c2074adb8242 0xc8427884d495bb) (w 0x2b8619084d495bf 0x19a256fc4ab15bd 0x2c1bf46298c52 0x16e453a400b8702)) (q (w 0x29d62558aae8cd3 0x158a571c4ab0a21 0x8ee2ba857b0476 0x2b961c180070b91) (w 0xffc201807507a1 0xf44572864c95cf 0x1d61ff840300ea 0x31c574c35d08c1))))) (q (q (q (q (w 0x1404195830495d7 0xffc57383cb0c92 0x19263b687590ec6 0x1d9418883d70a01) (w 0x15d418d857895db 0x148c1a985108637 0x2bbe1a6837e8aeb 0x19f2578c3d91469)) (q (w 0xd4c5764af38b96 0x19a6334849495eb 0x2bde4ef80c7091d 0xb9457cc8f70929) (w 0x29d4184850095f7 0xc2457b4afd8eca 0xf64280835d060e 0x2bfe06389de95ef))) (q (q (w 0x18ea580c0d115d1 0x6b428c4ae595ca 0x1d541ae84ab1607 0x14b2582c7710b1e) (w 0x146402c81c3060e 0x2b32583c4ab15c6 0xd7452c4b05960a 0x136c19d84d69613)) (q (w 0x195632a84949617 0x15ba582cb050c4d 0x143c52285010612 0x8ac5178557095a) (w 0x2c344908752961b 0x33c37e871b0206 0x117c22d80af0192 0x2c145398767062e)))) (q (q (q (w 0x24863ae897d159a 0x1d41ff83e51129 0x19744ad89231102 0xc5c1cd84930cb6) (w 0x1f406482b094e7 0xc1c1848557091e 0x1da43aa85010456 0x12443b8858b0b1e)) (q (w 0x3d432c80f2961b 0x4945358a5e8cb3 0x296a32cc65901f6 0x274201891d0cba) (w 0x1d4c18b86590e36 0x2c143b38467161a 0x11941a4875d12fa 0xc1c184848f0192))) (q (q (w 0x2b342c587690a02 0x163c3aa84911242 0x2c043b446598ee2 0x24862c787550b16) (w 0x119c3344a5b8ee2 0x29cc3b5891d0cba 0xf2c1ff8a5b08ce 0x2c143b383170cb2)) (q (w 0x1d642258acd0a8e 0x25f43ae876f0e7a 0x21420a465994fe 0x8ba52dc3130cd3) (w 0x29ce1598a6b848a 0x2bc45664b05856e 0x240c0734b0d8cb2 0x162c57b8768961f)))))) (q (q (q (q (q (w 0x223a588c4910ee2 0x2c445664b138502 0x196653f8659161a 0x6b453fc0c50565) (w 0x19642db8760961b 0x2c5618984d49623 0x2ac258bc3cb07fd 0x2ac636c86fd12da)) (q (w 0x14b258cc8890ecd 0x115c53a4b1b834a 0x1d7a58ec765160e 0x24863b8858d1242) (w 0x2ac63ab847d1561 0x115c28c8b1b0a21 0x219456484a7155e 0x1d9c18b8ab10c32))) (q (q (w 0x1dbc3b28921163a 0x1da42c6875f0eba 0xc1c2c787550b16 0x16243b683990612) (w 0x2c4432c87610ee2 0xb440d282b29243 0x1d842dd89209623 0x147c29949218cb2)) (q (w 0xc8456e4b1b872a 0x2bc45464b1d8612 0x2c7e4908acd0ee2 0x2b2433a86231561) (w 0x2abc1898321094e 0x1dbc3b283d910ae 0xe6421c85b70612 0x24845668b1f151a)))) (q (q (q (w 0x16ec3b886590ec2 0x99a32cc6590ec2 0x11fc18849218456 0xddc5044b1f8902) (w 0x1fda504c5110a32 0x2c8657786378c6e 0x223420e831706c6 0x135a591c3e70736)) (q (w 0x16c43b54b2582d2 0x104c0198a8a964f 0x148c2884b2981f2 0x10f421b83109657) (w 0x2cbe27a84d4965b 0x124a570c4f515c1 0x29e2598c4730832 0x217a599c4d50672))) (q (q (w 0x116a42fc3f306e6 0xb041724b3587ba 0x2ce616082e6966f 0x2cee084808d1485) (w 0x25c259ec5c90c75 0xc245674b3f806e 0x294e5298756959f 0xce459984070a01)) (q (w 0x103a203c8890956 0x2d061ec85010676 0x2bd627a8af5160d 0xc425a1c08b01cd) (w 0x8ac1584b4586e6 0x2d262c58768968f 0x19641ec843d0a02 0x2d2e566858d0ebe))))) (q (q (q (q (w 0x228c26284a70a21 0x1d9c18b83ff0ca6 0x2bb41e5835315c6 0x2d363af850100b2) (w 0x105c26e83431692 0x2d2c3ae8acd0b1a 0x1c6c06786ac969f 0x2d4620b86d91676)) (q (w 0x169457784e10c6d 0x22342498b3106c6 0x247447d897b0cba 0x2d441e583ff0ca6) (w 0x1d8c1cd858f0eaa 0x1d7c20b87610eb2 0x1d9c18b85050b1a 0xdf45668b4f080e))) (q (q (w 0x19645938b4b0eba 0x18de5988074880f 0x101e3b884071691 0x2c6618983171631) (w 0x2bbc1ff83cd15c9 0x147c4ad89230c92 0x124c5548a970cb6 0xe6c3b4873d0eb2)) (q (w 0x2bd43b383171506 0x13743b885470a5e 0x1da43af8b410eba 0x13e45418b4c9697) (w 0x1d7c5a0875d09ba 0x23d4591863689f3 0x1a04344895b1246 0x1d9c2d283170a66)))) (q (q (q (w 0x1dac57a839b1696 0x13745a0875d09f2 0x151c39e87590ec6 0x1dc42c587690ebe) (w 0x18de57b8af089f3 0xc0c1e68b3d0699 0xe0c03a83ff000e 0x196c4ad892310ba)) (q (w 0x2bd61cd84931552 0x3d2591c97f0565 0x43c37e871b0192 0x2bd259ec0fb0236) (w 0x151c39e87591506 0x1d7c31b875d1632 0x13e43b8858b0ed2 0x19643b0840714e2))) (q (q (w 0x18de32c8b27159a 0xd242708b070ecd 0x23ec4bd885d1642 0x14bc3b487590ec6) (w 0x2a0c32444e18736 0x16942a384e10ca6 0x1d7458c847508e6 0x1d7c31b846715e2)) (q (w 0x13e43b8858b0ed2 0x19643b0840714e2 0x101e32c8b27159a 0x101a270c22b153d) (w 0x2cd2203c6590b66 0x13e65108a09061a 0x3d231bc32309a9 0x1bf435a80c30092))))))) (q (q (q (q (q (q (w 0x42408a811f0e36 0x2a6a32cc6d901f6 0x229a36cc3890672 0x13c34a46fd87d6) (w 0x33434a473d8066 0xffc1e58465015e 0xe241c583130066 0xfdc1f788a68d2b)) (q (w 0x292e2108a4a8ec7 0x13e2578c26f0b0d 0x2a6459e44f986ae 0x2c66330853695eb) (w 0xc62593cb1f08c1 0x3e20083ff001e 0x2caa18cc3f30df9 0x279c23046fd86a2))) (q (q (w 0x232259ac3571657 0xf2c05783ff0e7a 0x1cf61ab88a708c2 0x131a34cc6990929) (w 0x3aa272c4e502b2 0x19643af48c9813a 0x2cf606889de8cb3 0x16343af858f0eaa)) (q (w 0x16d41378a529683 0x324356854d0b0e 0xc241a083b1091e 0x28241b9885f15da) (w 0x1d843b2873d0d2a 0xd5c58387670ed6 0x29ba1d8c4070eb6 0x2d043ae83b115ea)))) (q (q (q (w 0x16343aa875f06ae 0x188c45a89230b1e 0x1dc43b086650cb6 0xec656684070eb6) (w 0x196234ac31d0a01 0x1d6c1d884950b1a 0x189c3b88761080e 0xdbc4f743b18ede)) (q (w 0x2d241ab8b068d5b 0x1d6c3aaca710ebe 0x294e5668771080e 0x29be1ec8af7114d) (w 0x1d6c2c6875f1692 0x29c65668771080e 0xe841c483130c91 0x167c2ae8a970722))) (q (q (w 0x19744918881112a 0x1d7c1ab84df0cb6 0xe2c02286b48c93 0x19242498391074a) (w 0x151c203875b06ae 0x2d243af87670ed6 0x294c538875d0b1a 0xec456687610ee2)) (q (w 0x19263aa87708763 0x2a5235ac0d114cd 0x16343b4875f14de 0x1dc4203875b0b16) (w 0xec63b08acd0762 0x154a3aac35b0715 0x1dae1ea87678aca 0x21ea34ac695081d))))) (q (q (q (q (w 0xfac280487b86a2 0x1bf418f8311112b 0x1bf63b284ab1112 0x26a2529c5b10761) (w 0xea455049a98752 0x1d9402c83110a2a 0x1dba02cc69507aa 0x21f4332469594a6)) (q (w 0xc441ea850090fb 0x2bf431345018eca 0x2d22313c57107d6 0x189c22084f10dfa) (w 0x101c3ad83b1159a 0x1a542b88a710ee2 0x1b645478b488c4f 0x1dc4203875b0c4e))) (q (q (w 0x2254220462794e2 0x29c431383af1692 0x101c3ad83b1159a 0x11063b886950ae2) (w 0x16602c83510a01 0xebc1a8c31d12bd 0x101c3ad8b4900b2 0x227c54d40598ee2)) (q (w 0x2bb45464501954a 0x101c3ad85010752 0xe22280c7711692 0x1dc4203875b113e) (w 0x155c12682688c4f 0x2c344b646fd8456 0x1bf44d282e50572 0xf2c54387570ae2)))) (q (q (q (w 0xc4c20183ff010a 0xebc18487710c4e 0x2d2449184070eb6 0x199432d86230b72) (w 0x25f43ae8771092a 0x189e02c85010ae2 0x43c38d89e701e9 0x3ec2dc87571532)) (q (w 0x16428083af0c4e 0xec456687610882 0x16634a84070eb6 0x12621d8c36f13f5) (w 0xc4c4c84441883e 0x22d4491873c8a03 0x1d8424c86650cb6 0x1642338b350722))) (q (q (w 0x1d745a484070eb6 0x1dc4236875f14e2 0x1d7454180590ec2 0xf7a313c76114e2) (w 0xd0c454469587d6 0x2acc24c46fd89aa 0x1cf618f8b2e8e37 0x14e23aec3750621)) (q (w 0xe9424588958cc2 0x1dc42368658913f 0x16431384070eb6 0x137c29c40598ec2) (w 0x196618e88568c4f 0x2ac418988671591 0xd5c5108389094e 0x19243b4875f166a)))))) (q (q (q (q (q (w 0x16cc3b7858b0b1a 0xe6418385bb0b6e 0x2b3c1d38ac30eda 0x1d94203875b00b2) (w 0x22c51b40598ee2 0xe9458c848a8733 0xd0c0c68502880f 0x1d6e25588a88c93)) (q (w 0x1d862b7814d0a59 0x162c3be83570f0d 0x17e40cd47658b1a 0x48436d47698b86) (w 0x1dcc2cd877c8edf 0x1e3a3b8c0cb019a 0x1adc09286ff08ee 0xf643c54867873a))) (q (q (w 0x248c20085910ef6 0x21443384990cb6 0x3e407a87870ef2 0xf2c012835d06b2) (w 0x1dc4233845f08c2 0x25b62c5878e90cf 0x1e2c4bec5890f1d 0xf2c200877b07b2)) (q (w 0x25b43c3835d08ca 0x248c3b880f9010a 0x269643384950cb6 0x27ee15c82b30ee5) (w 0x7d40eb82e7053a 0x10447980230d6e 0x188c2e989a50066 0x1dc443384950cca)))) (q (q (q (w 0x1d4c47981e490cf 0x1e3a4d2c1eb03ee 0x29be3be8a538b1a 0x14f40f2486790ce) (w 0x21f424c4a718a2a 0x2a0e0d382b290fb 0x1e34543c4310db5 0x147428a8786951b)) (q (w 0x2ce44fd4a8f8a36 0xd2454749fb85ce 0x25ec47d85370702 0x27ec0cb81d6952b) (w 0x1dd24fdc6230ba6 0x7e40fa87890b72 0x11b4230877c9533 0x47436d4aa188ce))) (q (q (w 0x2a4623b8a90954b 0x2ac616684771429 0x1b6a559c11f0db5 0x163c3b948d191a2) (w 0x2b26144878c9587 0x14da566c5b51519 0x943bc8a8f073e 0x2a944fd4a8f809e)) (q (w 0x1adc0118a8f0d16 0x1e240fb80211422 0x16ec2db87750f1e 0x2a8424b4a8f8066) (w 0x1dbe3b789fb0cca 0x27ee3c68a8710cd 0x94019876f0f1d 0x1de41ce8a990042))))) (q (q (q (q (w 0x1adc547877f009e 0x2b344684a878082 0x1e3c3c48a950cbe 0xe7454387750b72) (w 0x8c35b87791532 0x1dfc0198041009e 0x6a415b48d1951e 0x234646888f2950f)) (q (w 0x2422479c4ab0a31 0x1e12273c4e709d2 0x2a644f044e9937a 0x6b40d387870ea6) (w 0xbc456189098566 0xe9424d865f12f6 0x4ac35b85b90f12 0x1e3c09386ff08ee))) (q (q (w 0x3d407d85b5151a 0x16ec3bf88d10ee2 0x26f605280f88937 0xada547c51f0a6d) (w 0x8843b98a95835a 0x904008821f0b92 0x15cc273807f0152 0x10ac31885370a72)) (q (w 0x1e1c54780130866 0x1e0439f877713c2 0x18742ec861b010a 0xa24175861f12f6) (w 0x7f436d85b30f1a 0x4b435b85b70f12 0x1dd43c782cd01f6 0x3d409486ff0936)))) (q (q (q (w 0x46468877101f2 0x1e1c009c5970ef9 0x1de41c5875506b2 0x1e2435b8011073e) (w 0x3d42db812d0946 0x4a008c8d10ee2 0x4e468838b06b2 0x234400987550f0d)) (q (w 0x3d407d88668027 0x126c3ba88d10ee2 0x2b0a054c0110efe 0x7dc4d28753034e) (w 0x125c332862305ce 0x1dd4008877f01f6 0x23443b880f50936 0x11b42fa877c8443))) (q (q (w 0x443bf877108ce 0x16c411087888483 0x886008877f151a 0x1dcc09289090d6d) (w 0xae416682c10dfe 0x125c32f897b0442 0x2a342d887890482 0x1dc407a80fb0152)) (q (w 0x1dfc24d877511a2 0x1e3c00983910022 0x3d407d89fa8027 0x1dc4008877f11a2) (w 0x2782054c49b0eea 0x7f43c382e70b9e 0x49423086b706ba 0x11dc23686ff0efa))))))))) (q (q (q (q (q (q (q (q (w 0x3ec433822108ce 0x1dd4468877101ea 0x16c43c4839b0936 0x1dfc00987790152) (w 0x1dba054c78f0022 0xe743a98a990072 0xacc35b802b034e 0xb0437f8773024a)) (q (w 0x2a415c878f059a 0x443bf80130ef2 0x1dc407a849b0eea 0xa2457d401191a2) (w 0x2dc2e440138862 0xa1416382e48153 0x7b40f885c28443 0x2e605c85c68483))) (q (q (w 0xbae24284830621 0x10ae0f681f10289 0xacc219c245056d 0x128e3c181528937) (w 0x139e1fa83eb0aa5 0x1bfa3b7c5b70efd 0x23436d47718206 0x234610781e490cf)) (q (w 0x139a484c1a90565 0x1441c749a58956 0x27340b781e893f7 0x1c72547c1ab151b) (w 0xfcc4f44a998022 0x2596046896493d3 0x3d2550c16309ad 0x263a552c0c10252)))) (q (q (q (w 0x8a4157498f9246 0x25764ae8380959b 0x11162228309088d 0x18c033818b0679) (w 0x7dc26f86a48317 0x19742cf889c867b 0x111e26f8493152e 0x1a9657184ab1435)) (q (w 0x269459983430621 0x58c0f14a1b8956 0x88c2c78562952f 0x182611b86090d22) (w 0x117a348c1190df5 0x1172567c31107e6 0xe241c7885f0042 0xebc1c4445d86b2))) (q (q (w 0x2a8e1ba8aa295db 0x136c26e81550b81 0x18140ec4af589aa 0xce44fa8ace8c0b) (w 0xb72567c4150822 0x2bf60e28af7848a 0xba2583c265056d 0x1a542094917922e)) (q (w 0x11841f68b448d2b 0x2cce19b8b2f88ca 0x15642a982490459 0x22b6456838c9673) (w 0x15625a0c3d90ab1 0x2d161ec85530492 0x15625a4c1b11331 0x2d161ec8b45045a))))) (q (q (q (q (w 0x9aa5a5c1a71609 0x9e448b4b4d82ce 0x136c0c38168922f 0x45c1734b4f89aa) (w 0x27143bf4b51857e 0x206c1db86c2938b 0x14b25a9c1f703ea 0xc8c26d4b5586ee)) (q (w 0xa5614a82f896af 0x2cce1c78b330715 0xc425acc0cd01e9 0x5545194b5b8642) (w 0x2d7e1918b4e96bb 0x20925b0c1f90d71 0x2d8e25d84bd0c6e 0x293a556c1f71559))) (q (q (w 0x22b619189e3115a 0x95a2fec5fd03a9 0xb2527c6191222 0x11825b2c1c3039a) (w 0x72c2964b679412 0x2dae190841296d3 0x11825b6c2b91341 0x2dbe55e83dd07da)) (q (w 0x29625b8c2f10561 0xfb41ee4a599412 0x2dce0ad881687bb 0x1462194c3390651) (w 0x1aca1b8c51306e2 0x1afa5bac039007e 0x2dd65ba8725006a 0x14e25bbc3170705)))) (q (q (q (w 0x16343d94b79873e 0x2dce5b9877e96f7 0x10024aec95d0931 0xb343854b7d813a) (w 0x1c8408686ba96ff 0xd4c4f24b818f6a 0x1c94059870693cb 0x11dc24a4b838f2a)) (q (w 0x2e1e0458970970b 0x28da5c4c5250a25 0xe6c1c04a37813a 0x2e360fb87ae9717) (w 0xdc42898b690565 0x17362e6863e971f 0x2e463d7803f0e41 0x2e4e366820b0f81))) (q (q (w 0x24da5cac82f02a5 0x1e7c0a94937840a 0x2e6606782b6972f 0xaca5cdc02103c9) (w 0x2e6c1594b9d8196 0x2e863978152973f 0x9325d1c7b902a5 0x15e25d2c5550cfe)) (q (w 0x2c2c1924ba78d32 0x2eae25584da9753 0x2eb63dd83170f61 0xaba5d7c4ab09ad) (w 0x60c0f14bb18496 0xfb41ed4bb38312 0x6744e582b2976b 0x2ec61218bb0976f)))))) (q (q (q (q (q (w 0x2ee61ce83a50fd5 0x11be236846f0e2d 0x1b9a5ddc0cb0f35 0xe025dec8110862) (w 0xd2c1c04bbf92b6 0x2f0e06782b29783 0x2aaa5e2c9e513ed 0x2aae183830d07be)) (q (w 0x11bc38484771025 0x3d401182b288df 0xc5c3bc4bc78196 0x2f2e18b87849793) (w 0x3ca5e6c02513bd 0x6a428c4bcf814a 0xc2c25e8a7897a3 0x10845544a798976))) (q (q (w 0xc1c184848c97a7 0x11c6237847097ab 0x7925ebc0a10821 0xc425ecc1a70086) (w 0xf1a1dcc3b9077a 0x125a1dec3c5060e 0x137c29a43c58736 0xffc496837e878f)) (q (w 0x2f6e33f8310925b 0x2f7638e82790da9 0xc425efc1210da9 0x32422f43bf877e) (w 0x2f8e236872897c3 0x2f9637d81150da9 0x2f9e1a183391111 0x135a5f4c1650459)))) (q (q (q (w 0x163439d4beb89ee 0x2fbe2818b2497db 0x7625f6cbed0e51 0xd745f64bf191fe) (w 0x2fd65d2826897e7 0x2fde38f858f0e75 0x12ac5f98519035a 0x192e212864a97e7)) (q (w 0x1c7a5fcc26b0459 0x13c41884bfb8b1e 0xd5c1c54bfd8a46 0xed4025838a97ff) (w 0x2a3400e80649803 0x5c60b881850096 0x300e3d484250db9 0x22fa602c3410a05))) (q (q (w 0x108440f48bf883e 0x1fd2603c8bf0dee 0x301c3ff87f5914a 0x30261a58848914b) (w 0x302e37184210fb9 0x3036207833b14ed 0x99a607c02303c5 0x10c439542318462)) (q (w 0x1b542da85bb0e72 0x6ac4734c118e42 0x303e60781e691cf 0xece1d983c116e9) (w 0x1b52609cbf30e6d 0x3f45a14c158122 0x305e18b8a429687 0x1a0424985a50a6d))))) (q (q (q (q (w 0x124a60cc95b0cb6 0x17ec31d4c1b8b4a 0x163c60ec34d0336 0x19942e981d70b1a) (w 0x14dc28f85211836 0x17ec0a1819a8a3f 0xd3431c863b0c4a 0x163c598849308ea)) (q (w 0x174c47a81d70b1a 0xc5428f868b0d12 0x30641c0838305fa 0x48c39541438736) (w 0x1de218ac8d90d66 0x219c3bd451f807e 0xafc08d88f88a43 0x189621c89e8857f))) (q (q (w 0x2a9a295c4bf0a55 0xc545c04689897a 0x1fd645f87f48ef7 0x2ff22a4c5490c11) (w 0x25d45574609897e 0x22fe2108b3a90cf 0x4a46cc11b1561 0xe41c140138242)) (q (w 0x1c5a47cc317073a 0x15524f4c8210206 0x1b72553c67f0ade 0xd5c6004aaf8116) (w 0x2cc6233845e9563 0x2cca59dc3251111 0xe743684b8186ae 0xe743834bfd8fe2)))) (q (q (q (w 0xa2c0a94c018d62 0xc5c2644c19851e 0x306e25f8ac48993 0x210260fc3171259) (w 0x1c0a610c7f1062e 0x9c5cd4c23822a 0x135c5858502984b 0x30a62dd872a984f)) (q (w 0x2152615c39b182d 0x27b2616c84109be 0x154425749ed809a 0x13b657984ec985f) (w 0x2bce361839f0fc1 0x1b5246dc04711b5 0xdc42964c31823e 0x137c4234c338a26))) (q (q (w 0x20cc0a94c359072 0x2ea65d484da986f 0x119261cc35b1165 0x305a61dc4b10aa2) (w 0x6a45cf4c17873a 0x1a6634c857a987b 0x54a00bc347002d 0x250a61fc2d1059e)) (q (w 0x8ac5d24c41859e 0x2a9c0b284ac9887 0x311e1158921188b 0x27da624c4250da9) (w 0x6044904c4b890a 0x12ec60c4c4d89c2 0x313e25d81529833 0x15b2628c22502a5))))))) (q (q (q (q (q (q (w 0xe7c3f643ef87de 0xbdc5cf4c538d9a 0x315e1ec855298ab 0x118262cc0b10b91) (w 0xd7455e4c5b8192 0xacc16b8c5098bb 0xce44f74c5f856e 0x10124f7c411082a)) (q (w 0x8942b64c61862e 0x844e5456d8456 0x30ca631c2af056e 0x26e445b4c6585a2) (w 0x31a60e281e298cf 0x31ae61981c70a25 0x99a636c1f90d65 0xf2c5984c6f82ce))) (q (q (w 0x8c015838a9663 0x9ac0b28c5098e3 0x162c3994c7384d2 0x131a63ac73b035a) (w 0x162439b4c7789be 0xadc0688bec98f3 0x8ac63c4c7598ea 0x2a5a63ac73b18ea)) (q (w 0xc5c3924c7b840a 0x1d618b807498fb 0x65254dc3571535 0x2a6c50f86b302e2) (w 0x1ccc3948391074a 0x1cec2c5858d088e 0x107c1fd87310e6a 0x1ca41ab8b3c82e3)))) (q (q (q (w 0x1cdc2c5858d0e66 0x2e840b887270b12 0xbbc17682d1059e 0x1bec23b85b50e72) (w 0x111a0b8c73b05a6 0x5c4392839b1822 0xb7c39885b50e72 0x1cec395847718ea)) (q (w 0x16e439a82d30df6 0x1cdc5f9873282e3 0x2cf62c4858b032b 0x31ea0b8c73b02e2) (w 0x2442e04bf38352 0x313a2e0c281084a 0x313a608cbb11766 0x285a63ac28d0526))) (q (q (w 0xac4ef4a899512 0x1bb40a94c7f804e 0x320e41381529903 0xa3c642cc4f154d) (w 0x1f940a94c878522 0x1f9c0ad87789913 0x323601c87ec9917 0x323e2ca85910f45)) (q (w 0x1b9604e808b0dc9 0x1aba501c15b1405 0x1e5a08cc119022a 0x324636e871f011a) (w 0x1bba290c6e50a41 0x1de2372c15b0116 0x1b0a5e0c7871782 0x54a649c1050212))))) (q (q (q (q (w 0x20940a94c95902a 0x325e0ad8978904b 0x23fe0eb88ff0701 0x32663c6815b107d) (w 0x215a567c3d9159d 0x215a1a1c33b0686 0x303264dc337067e 0x198c42b84cd06b2)) (q (w 0x277c1a183110d5a 0x30361ec845f13ea 0x32761e2803f1131 0xe1264fc1f505cd) (w 0x27412d4ca1807e 0x32962c788209947 0x6b428c8c2f056d 0x2082617cabd01a2))) (q (q (w 0x30bc653c8190b16 0x32a6652879b0986 0x32ae401858d1041 0xd7440c4ca99952) (w 0x20842c6858b1006 0x156c3554ca99952 0x19bc2bb88df098e 0x2de2355c8811202)) (q (w 0x15fc50b46858d0a 0x6944604cad9886 0x26c64d884c6995f 0xb9a634cc691821) (w 0x41c3744cb183ee 0x32d604889169967 0x32de13c810705c9 0x14f6289853d18d5)))) (q (q (q (w 0x1f821bcc3790a59 0xfc4bc4cb9807e 0x7d401a89709977 0x275442d87be997b) (w 0x1bbc083873090b7 0xabc12f81e293ab 0xb440d188c0997f 0x330e11585569983)) (q (w 0x271e13c89c71559 0x1e5a4fcc14d13f1 0xd7428c4cc58b1e 0x3326239862a998f) (w 0x1a6a665c28915b5 0x22142bb42c7858e 0x22164ad8b8a8d37 0x30cc29e81cb173d))) (q (q (w 0x1ff2666c1a90a26 0x11cc3184ccf8b12 0x65c619447388ea 0x2a9c0d68a4499a3) (w 0x29a2669ca170456 0x11d4664442d885a 0x3326290872694d3 0x9d613f82750b95)) (q (w 0x318a13fc35d0d49 0x6346074c63834e 0x33564778167184e 0x14d266bc129178d) (w 0x125a2d5c5770b56 0x187c4bd85370b4a 0x3d266cc62111ea 0x33144004cdb808e)))))) (q (q (q (q (q (w 0x33760d581e4998b 0x125a497c043125d 0x1440f24cdf88da 0x2ea2671c1ab19c3) (w 0xd245c54ce58956 0x30be1ae8c2e99cf 0x1462674c0bf132d 0x31741ae82b70aa2)) (q (w 0x6b42c687f301a2 0x162c66288010ff2 0x1fce4008ccf1002 0x333e02283590715) (w 0x2f1a62ac2f118a9 0x2faa675c2d3024e 0x7f45bc4beb82c6 0x156433f83da99db))) (q (q (w 0x33c60aa825c99df 0x337a0f0c15503c1 0x55446f4cdf874a 0x33d604c85be99e7) (w 0x33de2f182a301cd 0x13ba67cc39b111d 0xcb626384cb065a 0x33d2277c0b70b7d)) (q (w 0x12a41964cf58126 0x158e3478562865b 0x2cca347c8c703ad 0x33ee28c89b9004e) (w 0x145267ec1a10a29 0xefa0e3c1bf038e 0x59c60743bb8776 0x9141258266877f)))) (q (q (q (w 0x340601281c699ff 0x340e2c5858d1015 0x203a682cb7b0f89 0x18cc1114d078b12) (w 0x18ce44c84988447 0x1fba44cc1a714fd 0x125424b841f073a 0xadc0e082dc94ff)) (q (w 0x177c05e4d098562 0x16242b045df8006 0x18ac34983690b5e 0x9dc138842b0b96) (w 0x231c0ed436983da 0x1932349c0eb0ac3 0x1e41e880bd0bc2 0xbec17f8404817b))) (q (q (w 0x74c0f380588bc3 0x74e0f5803302aa 0x1de09f80770445 0x4fe04e8a610ca1) (w 0x2732111c44d1451 0xd4478444d80a2 0x341e2c68d06918f 0x342e2c585891089)) (q (w 0x26ba686c2cd0e0d 0x7d44634d0f862e 0x125420f86ce918f 0x30042204a7f94fe) (w 0x2ff42204c018e2a 0x29fc600847710aa 0x1afc1cd86ca94ff 0x164c4294c019772))))) (q (q (q (q (w 0x2062683cd071026 0x13dc26c4d118b16 0xacc0e58af69a27 0x345e1fb856c9a2b) (w 0x346613c80911391 0x1264236839d0fbd 0x13ec1884d1b892a 0x347e10081e49a3b)) (q (w 0x147c38e4d21833a 0x268c56486da8a3f 0x268c4ec86de9593 0xfec2908c149347) (w 0x305601f80ea93b3 0x85c0a94d23811a 0x25d441742138426 0x7d401c89a0842f))) (q (q (w 0x2a760fb8a9c9a4b 0xf12693c35d0a29 0xf12694ca9d0cc2 0x1b0244ac39b112a) (w 0x1cea695c6d108da 0xb344274be397c6 0x23dc4614d2d8e22 0x21b446f4d2f878a)) (q (w 0x2fc45bb486d83b6 0x1ec2594bf182b6 0x34ce2c788129a63 0x9aa118c1650461) (w 0x764174815504de 0x34de0b289209a6b 0x244a111c4510445 0x125269cc5a90b42)))) (q (q (q (w 0x2c3a111c4530446 0x230c69644538722 0xb1c2394d3b85ca 0x34fe23b87129a7b) (w 0x1e926a0c24902a5 0x35164278d438b1e 0x76a699c59b1a65 0x265412e486f90de)) (q (w 0x25fc2968514932b 0x256c49180749a8f 0x13260ad84c880eb 0x3526427858b1085) (w 0x352e40985971091 0x107c2bd4d039a06 0x16344064d4d84f6 0x9ec3f74d4f909e))) (q (q (w 0x9ec61b4d518ef2 0x6140b644a38946 0x2124236880a9aa7 0x355e10f825c9aab) (w 0x54a6acc1030e05 0x16646414d5b837e 0x16644224d5d972e 0x21226afcc8f0f4e)) (q (w 0x16643f44d618b22 0x166438f4d638f2a 0x4343584d658e66 0x165c4084d678206) (w 0x31b439a4d69908e 0x22d40ec80e918db 0x163c3d14d6b8ba6 0x16642c587aa8f47)))))))) (q (q (q (q (q (q (q (w 0x27a64f4873a9adb 0x35be3d281991085 0x35c6399858b0e75 0x1a466b386910d65) (w 0x359e3ca803f0e3d 0x1afa5b0cb610f49 0x1cda6b9c7eb03f2 0x34cc4824d758b2a)) (q (w 0x35de25f8152920b 0x35e65cb858f1271 0x35ee2ca858f10a5 0x35ec3d585890f4d) (w 0x1b062c686c09afb 0x1b426bfc58d1011 0x146c45e46c18d82 0x3fc38548bd832e))) (q (q (w 0x360e2c6877c9b03 0x361637981210f7d 0x361e2c9859b0f4d 0x362608781090dbd) (w 0x361c3cc8595101d 0x2f7e0878bde9b0f 0x88e04684210445 0x42435782111901)) (q (w 0x40c3694d8b821a 0x2f965f28d8d8212 0x291a6c7c82b02a5 0x20ea6c8cd230736) (w 0x10c43f74d93862e 0x10c43d44d958dc6 0x1b3c21886ae9b2f 0x125424b8d95073a)))) (q (q (q (w 0x1b1636281529b33 0x464369811f0d61 0x23cc0e18ae28233 0x1be421888549b37) (w 0x365e6cb86dc9b3b 0x367e37c8d230e75 0x163c38f8d230db9 0x367e33288b51b3e)) (q (w 0x368638384770fe1 0x126424a846d17f9 0x36642368d9c9b47 0x1be421088009b4b) (w 0x368e6d28da29b4f 0x125c6ca839b10f1 0x30c243cc491092a 0x4243574c31821a))) (q (q (w 0x309a618cc310d66 0x16245ca4da584be 0x37c1fc80829b53 0x299c256408381b6) (w 0xfe6051826881bf 0x350a6d5c58f0f29 0x12646d5839b0b72 0x350c6cf8daa9a87)) (q (w 0x4c410882f89a87 0x1e8e6b687a29b5b 0x1e8c1ab890708c1 0x350c233844b0b1e) (w 0x350c2c787009a87 0x220c5164d4388ee 0x248c33288b5011a 0x2fea441c4990cb6))))) (q (q (q (q (w 0x350e6a18daf8212 0x1c926d5cd231b55 0x199445a8dab1b3e 0x1e8a6cfcd43092a) (w 0x248c2018313136e 0x3ac01984950cb6 0x125433288b5011a 0x36bc5fd8d9f1a86)) (q (w 0x2fee2dc884e936f 0x350e08487f11b22 0xe446b68b351091 0x2cca441c1091106) (w 0x3ac1ab80af0066 0x35b445a8849145a 0x220c23384950cca 0x1cec084808d1a86))) (q (q (w 0x18ca441c9b7106e 0x212a4dbcb751802 0x108408487ed1b22 0x367e11583f8966b) (w 0x36463ca8d910f49 0x220e21088831209 0x36ae42185990f49 0x30e26d7c31712c9)) (q (w 0x12ac6694db19372 0x36ce1688cae99a7 0x31045538cc1189d 0x36de2da822b1b6b) (w 0x162459a4db99106 0x36be01f8dae966b 0x10846a185b91669 0x342c6b08852966b)))) (q (q (q (w 0x12ec62883f89a17 0x36ee0688b109ac3 0x36ec6274d619ac2 0x342c27c8d610516) (w 0x220c1fd8b350b72 0x220e6dc8d071b72 0x350c2dc858f1b21 0xfe26a1c4210212)) (q (w 0x154450443f9851e 0x287a6b0c46108ca 0x12e453183130722 0xd5c1fc8d61015e) (w 0x23421083fb0212 0x1e8c42443f98b72 0x350c1fc84b99ada 0x12ba1fcc9051106))) (q (q (w 0x357a118c1490462 0xfec59a85b909f2 0x220c14783f90462 0xfec6cf4231920a) (w 0xfe61188883051e 0x13e425780a318e5 0x16e4685814b028e 0x2cd4683828f07f6)) (q (w 0x8c6118888307f2 0x29d447082651681 0xf644ba84ab184e 0x39c44b887887f3) (w 0x13e622d80af08ce 0x276c042835d1ac2 0x1192441c3f9153e 0xfcc24744f989f2)))))) (q (q (q (q (q (w 0x124420b89b70262 0xd144db888700c6 0x7c20b83f5146a 0x13e442b8355004a) (w 0x15642ab808509a6 0xf64248826904ce 0x39c01f8b82803f 0x199458f88b501d6)) (q (w 0x99426c88790642 0x28d45678c0d08ce 0xf644ba84f90052 0x134c2738866868b) (w 0x2141358a19082a 0x16d41ec801f068a 0xc241fa8a76803f 0x9844ed4345849a))) (q (q (w 0xd161ec83450aae 0x21e612683f71469 0x13e2441c3d91105 0x219c0428a1d0052) (w 0x7e00f84ad13b6 0x1fcc2da83d91106 0x8c408481d10b72 0xa441fc83449107)) (q (w 0xa455d8448868b 0x2b3c20a84110642 0x154c2ab84ad04c2 0xf644ba834510f2) (w 0x220c14885b9198a 0x1fca1a2c2310922 0x31fc61944498462 0x13e243cc1470956)))) (q (q (q (w 0x276c04284f986ba 0x21e61ec85b510f2 0xf6443c85b5003d 0xd1414785b90892) (w 0x114c4f3401f8212 0x2bc0b6826b010a 0x9363b1824c82db 0x155c13088e313cd)) (q (w 0xfe4233816d049a 0xd5c45389df0b6a 0x5b61ec89750b72 0x936191845d1135) (w 0x12b4433866312cd 0x5b42da824d068b 0x14520b6c3d912ea 0x31fc4f383f99302))) (q (q (w 0x9341a2835713be 0x25d40b681470b6a 0x7c2dc87f307b2 0x7e118810903a2) (w 0x34ac4098bbd1a35 0x35ca0b6cd991b46 0x2dd460081d90706 0x7e00f8904849b)) (q (w 0x10521a2c2db1b59 0x351220ac26b09a6 0x2ec40944498736 0x103434f40bb8f56) (w 0xd6c3aa838f0792 0x52462286668793 0x11761458c8688a7 0x2c3c03083c91801))))) (q (q (q (q (w 0x34400d802108e2 0x61417882d3015e 0x31344a18a670292 0x1fcc2da8cd3153e) (w 0x11744908269010a 0x8ac24885b91b66 0xa3c2da8c468793 0x8ac1e48c411b6e)) (q (w 0x8c408481d1003e 0x199e6d48938803f 0x1a7e3f6839d0d99 0x1ea43b1c58f10a9) (w 0x213c2c4884a90f3 0x12641cd8da09107 0x16243f84887892a 0xd6448648e18fda))) (q (q (w 0x1bf44548c05163a 0x130c1918b630c6e 0x1bf61ab8a588c6f 0x2142454c01f1af9) (w 0x296642a89678b12 0x18ce01f839b0c65 0xaca531c2251881 0x11c45154abb8346)) (q (w 0x2c4405780d101ce 0x2142488c4f068a 0x250c0d68c649457 0x298c5158c2704ca) (w 0x2c762c489389457 0x99433382d11285 0x28ac2588a63184e 0x250a515c085136e)))) (q (q (q (w 0x28ae51582ed04c2 0x2cd65888c4f171d 0x146451886950829 0x6b459a80d10052) (w 0x1056134826b044a 0xc4c63984bd09a9 0x2bc1268197141e 0x174c6b5895b03b6)) (q (w 0x300424c86650cb6 0x936135815516ea 0x73c0688aab0a4d 0x8440d18031141e) (w 0x12c4126866705a2 0x12441348225082a 0x3a40578aba8063 0xe6c24c8665116a))) (q (q (w 0x199c470803f1106 0x28ac018828b05da 0x22a42dc85b50fe6 0xc60848231003e) (w 0x6b44f180211669 0x18dc2588a6306b6 0x8c42da80310fe6 0xc62dc88a9003e)) (q (w 0x73e58881a51365 0x342a126c2250ccd 0x2a7c12681cf839e 0x73c333424d895e) (w 0xc4257824d0516 0xc6454801f03a2 0x73e169813105f1 0x22d4075803f11c1))))))) (q (q (q (q (q (q (w 0x73c44188870cca 0x2432126c9b7042a 0x12c41ad81ad07f2 0x31cc042824d16ae) (w 0xa3c0a5814702ca 0xfe66178d0a849b 0x8c43f9824d1a0e 0x42445480310b72)) (q (w 0xe745df4031803e 0xc8c20942318cb6 0x16d44b38d9c849b 0x7e0188431003e) (w 0x2e92018c323115d 0x7c5fb44159b4a 0x8ac0b8894289ab 0x1cec24884d518f2))) (q (q (w 0x12b4621401f803e 0x102c5094171995e 0x1b742c786f88817 0x2b12293c01f09ab) (w 0xb6416d8c4f1aee 0xbe40e381528c6f 0x71e54f8637044e 0xbe410d81bf0a79)) (q (w 0x7e444f41bf8c6e 0x18de00f89588437 0x1bd2333c22b1285 0xb4c33386958b12) (w 0x1bc2443c01f0a4e 0x149c66988a98b16 0x7c37c86370ae2 0x22be00f86f90d2a)))) (q (q (q (w 0x301c263863d0929 0x114c55383c9094e 0x248427081550292 0x11dc34a84910456) (w 0x1bcc26f88870da6 0x74445786ef0b72 0x1be431b85710a4e 0x5c434a43c9803e)) (q (w 0xa3c64082d1115e 0x15c429383c90516 0xf2600f86f90c6e 0x1be41e488871b19) (w 0x114c6da43c9803e 0x3172293c22b19a6 0x341c6858b0107ba 0x18f647481d68c6f))) (q (q (w 0x7e00f83c90da9 0xf2636e84210f2d 0x213a443c59b1779 0x30ca10dc6d10436) (w 0x16e40df81471386 0xddc35041bf824e 0x14540a3852d061a 0x6fc25d84ab038e)) (q (w 0x8c01280190b72 0x12e409380bf01ea 0x366a0dfc01f03a2 0x12fc46e81530052) (w 0x89c0b28ac51372 0x12ac04f826904d6 0x7e401c8142838f 0x163c35c87a50f2a))))) (q (q (q (q (w 0xe458a83828287 0x1b4410d87f109ba 0x29fc32d895b0286 0x141448286fd1802) (w 0x71c3f988a50956 0x16d400f85b90922 0x111a0a1c1bf0232 0x1ea43d083a508ee)) (q (w 0x163c35c87010f4a 0x213c616821a838f 0x1a8602787548437 0x16d410dc1c70435) (w 0x16e40a181bf0232 0x27c50c88868287 0x50c20b8d97114a 0x12e42da801f0922))) (q (q (w 0x1045ac41439afa 0x1bf60958905037f 0x3da0a1c01f0286 0x1172443c041013e) (w 0x98400c808305b6 0xa2c05f80f301ea 0x12ac20a42db824e 0x50c16d801e882b)) (q (w 0x3344ba8ace85b7 0x229410d48af87b2 0x50a10dc1190922 0x105425c48e185ea) (w 0x16e40a1828f0522 0x3cc01080f6882b 0x16e410d80f7813e 0x7c16d88e1082a)))) (q (q (q (w 0x7c37e81430522 0xe43f741439afa 0x3234366421b8d9e 0x5e0c9801685b7) (w 0x216a0e6c1cd06f1 0x12f4606437983a2 0x1bf6100892e882b 0x33a242dc25313b1)) (q (w 0x89454448e1824a 0x24be6c58d8891d3 0x231a276c4b509d9 0x42c65e48c78216) (w 0xda613d836892b3 0x29524b3c4ab0aa5 0x18dc6be4127824e 0x25d608d8a908c6f))) (q (q (w 0x3ca4d9c02516dd 0x3bc5b849b78196 0x3be17a822b04d2 0xacc4e1c1ad1a15) (w 0x7c0a180ef05e2 0x28ae0678d0693b3 0x7c0a180ef13b2 0x33c4d980f481df)) (q (w 0x7c0a180ef1a0e 0x32c53384529367 0x16d4115852709c2 0x50c00f81d11366) (w 0x8ac660845c88a7 0x114e0a184531366 0x27c0a180ef136d 0x203200fc01f08a6)))))) (q (q (q (q (q (w 0x70c0a940ef878e 0x70e26f889e8287 0xf1e35c811f0db9 0x7c41085891039) (w 0x149e1898a1e88a7 0x190a229c5bb08a5 0x32a440b46438192 0x20643cd8cd31367)) (q (w 0x114c410858b0b1e 0x31f4398401f803e 0x1e8418b879488a7 0x276621286f8936f) (w 0x7e2da85bb003d 0x1b22531c8fb16ed 0x6660cc8d6f03f2 0x1ac22c9c5931005))) (q (q (w 0x293436a4a7f820a 0xb441678c36949b 0xb441678b949513 0x293407e8a7e9523) (w 0x2a7e1cf8b7694ff 0x1e6a2f0c5e10f91 0x72c6194aab994a 0x1fe421286f09577)) (q (w 0x1b3c10d8a9e958b 0x2c460b0894c8437 0x1e5e3cb841f0f35 0x2c5616881a91865) (w 0x1fc4610803712c9 0x200439d86d10df2 0x227620f889c966b 0x1a443618d810e55)))) (q (q (q (w 0x2d5e0288c388d23 0x2d8e410841f1001 0x21525b8c589109d 0x3f43854b838b12) (w 0x30162c68802977f 0x17c2603c313144d 0x29da2f8cb970b1e 0x27dc53b4b9787aa)) (q (w 0x1bda606c3d913d6 0x3bc4084c3381fa 0x1bec08886b281df 0x1e82526ca7f149a) (w 0x70e3d487a50386 0x181c61b841f1929 0x31066ba871e94ff 0x30ae3cd8c2b0f29))) (q (q (w 0x2062622c7970f51 0x162623c79b0b32 0x69c62a401f803e 0x6a463582f8989b) (w 0x12bc6268d0b162a 0x342a58ac5b9003e 0x2c5417982ed187a 0xb446424b15803e)) (q (w 0x24840b08943059e 0x5c422e4c4d8456 0x2c541158c4d05da 0x89449b4171803e) (w 0x2c560b38267077e 0xbb460c819d197d 0x335425d8b1505e6 0x5c600f85b902e2))))) (q (q (q (q (w 0xf1c0e14b159afa 0x17c20e1c6b91b2e 0x8140ff81d1044e 0x24145ac80a2878f) (w 0x99c0ee826905ee 0x7c0b88b15078e 0x3674616889e878f 0x70c2c7884f0da2)) (q (w 0x13e61ec84f88387 0xf1c07b8c310385 0x16e40f582f70416 0x358207bc171003e) (w 0x24140d5835d1736 0x7c0b885b90972 0x30aa0e1cb1501ee 0x1fcc04287a119c6))) (q (q (w 0x290c6718c2085ef 0xbdc2c786d1074a 0x3ec25c841f003e 0x70c13480850fe6) (w 0x5c42dd80f705f2 0x21e40b885b91a8a 0x13e439d42f782e2 0x12e4482858f19c6)) (q (w 0x338c27c871e878f 0x27c25c8905078e 0x70c134808505ee 0x3ec00f81710b72) (w 0x70e58a80f705f2 0x10c0f281ab0971 0x7c07b81c305ef 0x168438d40f782e2)))) (q (q (q (w 0x1ae426f83a5088e 0x239a0e1c7ab0f42 0x197c4bd85330a36 0x1b4461683a50916) (w 0x351425c81c30b1e 0x5c400f85b9083e 0x21e43f980f705de 0xbc44f68c3102e2)) (q (w 0x70e00f80f705de 0x31fc0f28b9b1799 0x1b9c2c686f885e3 0xbc40b88904878f) (w 0x3dc17781c3162a 0x10c66e41c3803e 0xbbc0b882f6888f 0x2aac0e1801f01ee))) (q (q (w 0x35f207bc1710b76 0xefc25d8937044e 0x3dc0b3826719aa 0x3de0b8801f0b72) (w 0x73404181c71669 0x239c6718c311736 0x117425686fd033e 0x303c4f6825f174a)) (q (w 0xbd4179828b0b72 0x2c542dd88a505da 0x20e07b8171003e 0x5c400f82f11209) (w 0x2c5404180f705e6 0x20c17983be8107 0x5c455580f7003e 0xa2419e401f8b76)))))))))) (q (q (q (q (q (w 0x36245ef87208107 0x5c608f86ba81ef 0x67e3c881210db9 0x299c25688e9154d) (w 0x12442de41c38456 0x163c3cc41c7803e 0x11461c425f8b1a 0xbbe0cb8b6c85db)) (q (w 0xb9a179c2b70562 0x119c32a42f58bfa 0xbde23284610796 0x1b7a19ec0450ea9) (w 0x3ec4cb817182e2 0x1c0c08a86de88bb 0x356439044f9817e 0x17c60d58cc68a67))) (q (q (w 0x14cc08d810f0df5 0x46c09086d28a67 0x237227cc4f9017e 0x163442a45fd809a) (w 0x162c42a46559022 0x7ac5cd46fd908e 0x1d5602188d08e37 0x6ac4dc853d03c9)) (q (w 0x8240b081e2913f 0x341c0e1890493db 0x2cd60158b6e962b 0xaca5acc35d16dd) (w 0x2eb43d74b35966a 0x342c5808d7c96db 0x35f462e8d0a975b 0x115c5814c19962a)))) (q (q (q (w 0x342c6be8bad1832 0x12e25d6c4af162a 0x281c60ccbad0386 0x26a41c44a07962a) (w 0x30842c789b69857 0x36c425d8c2a936f 0x248c1ff8313136e 0x118423384950cb6)) (q (w 0xf5c3f9835d083e 0x70c50383cb07b2 0x30645d68b15038e 0x1f1423b8702940f) (w 0x12bc4da8a06962b 0x844594bad9a16 0x29145534c198052 0x281c1158a17004e))) (q (q (w 0x116a522c4ad175a 0xffc24a83cb08ce 0x17942f1891d0cb6 0x291425c4c4d81d2) (w 0x5245d884e0948b 0x3144a1897f05ba 0x2ec61158029004e 0x2914503801f120a)) (q (w 0x9c5384c55975a 0x3154538c0290042 0x315652281c7140e 0xfc632c58f0fe1) (w 0x3134635cbf71ace 0x30e420f89b717ee 0x14ec5ff4c4d8fe6 0x123c18483f314ee))))) (q (q (q (q (w 0x148c62683d908b6 0x9c06680c70a2a 0x2ec402c80290042 0x281c0578491003e) (w 0x31545d68a45038e 0x71c5038a4514e2 0x48c09086ae838f 0x3ec22e89970a77)) (q (w 0x11760e3801f01ee 0x13e2503c3b70679 0x7c22e80f7003e 0x198c24341c7838e) (w 0x13e602588d088bb 0x1952468c3b7199d 0x2cbc50f4a45838e 0x41c3714bad86ae))) (q (q (w 0x31360668a7a9763 0xe3262ac1a7056d 0x16ac1714c73804a 0x219431186810d2e) (w 0x3445b74c798cea 0xd54068846096df 0x2cae1ac8b2a86ab 0x243e46181f7121d)) (q (w 0x14d2549ca9308c1 0xf4c1d34c7d83ee 0x32161ac8b6e9903 0x282242dc85b1991) (w 0xec633188670762 0x1ac2643c1170d5d 0x1b4a646c113023a 0x3345744c87990e)))) (q (q (q (w 0x2d6e5ad885695d3 0x1ae2652c1a71519 0x26e407a4cbd83fa 0x7360e68514997f) (w 0x330625d84bf0a21 0x1c02643cc8d190d 0x1dd2646c6dd0226 0x325c3ba49a39346)) (q (w 0x33163908b910f76 0x1ac2663c08b0df1 0x1b42358c10b0202 0x9e459f4cc9806e) (w 0x1b7435c81fd0116 0x3ec09a81330f22 0x1ba4649872a826b 0x43c3de4b3f9862))) (q (w 0x43c3d94c319032 0x4243734c938e52 0x44c3874ccf8e52 0x44c3844cdd8de2) (w 0xce38dce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652358),(5,827042477460455760500823244872),(7,846849518089030855946956030024),(8,12215115830),(9,4464548965583463874585),(11,1908873),(15,16644579511),(24,69823878775441777262977166),(44,1425454),(53,62871522110316105037914252),(58,562165413741641321675455296180960576946210),(59,34456821090472030252523526),(62,136355885326525),(65,299615645461891771488432029721),(84,123615100291544634567647238),(92,122407096840658888262115334),(93,981886981669904411),(94,34457706651298201522634779),(111,8966153572544257908890),(119,911198831170274988814479605808),(123,105563720261665),(140,85771571437601),(147,986394431937814670),(154,4564002723181297032928555589623839),(159,26296202859679909463449626),(161,1067478468093370536),(162,14905419600110310195234),(175,10847144912192706764806),(182,106394622693045905440645152),(184,864770299802419233),(197,7674741838959682371724),(202,1040418382992457758),(204,594281947880267333963476230187),(205,1342130966965354539),(207,864793389546553377),(222,18112759891526742782501742838389424141),(223,120407261962385),(225,9150679561725776683162),(227,1117019163706990689),(230,1080993116742566029),(231,7121285486749087408273),(233,3288653839),(240,792729753094307879),(249,13577348635934796931113),(265,1085492866602901649),(267,15369650290),(269,55500299371676765250809424672625123375),(272,11806479223652350337056),(273,3579078225696647274521),(280,13023838208638473871374),(285,931043344219167655751412547668),(288,117269494144196338226946082),(294,1040450275608486038),(295,66498742218954119836770444),(303,14631256189),(314,123617129618052973334986786),(319,8966198612941531209932),(330,614076597093140548022477062304),(351,29319845686888028321480733),(353,7084252354570109820987),(355,123617277192009961460531234),(365,8929151952371149299727),(373,1026944424931295389),(374,1058472370632253585),(375,57128054056024804384047118),(376,1094495120404119727),(377,463043377573595008880301309966),(378,19647258394225192691089440),(379,542278793642921171429886263318),(386,14794739153262386675778),(394,1008893187613794337),(396,1058466323519676623),(397,931039717331005828323848421448),(404,126458401571015),(406,59822521789457141373682874577469112358),(414,129206576603281),(417,1094502817254269129),(418,869295894763380881),(422,1486246157188956235),(424,118211460325577),(426,120960977576123),(431,2515308503280075497729613917339700),(436,2329486767356351424437063343924869841002446768916767563810),(440,129207784546474),(444,1080969473349263407),(460,16926990841650492131713038),(467,1026944424327389391),(469,1026937277300465809),(472,614091710584585831724839837896),(473,8892344068353730928655),(476,1026944424327389329),(477,1085492868750647441),(478,1080987069898670224),(479,127005875372207),(482,12987016787981905813536),(483,1785880),(484,963872581348958266),(488,12470512453668838203410),(494,133055739773139),(503,134706416476340),(508,133056343793851),(515,34156139337730741036646417),(517,119310837670039),(522,1094502817254269082),(525,122408203798455938494070850),(529,222109000089699),(533,122105197422654854925770786),(534,12987052816778052313120),(537,851283146058317978),(544,12987052816778589241376),(546,136354476007638),(547,129204428857489),(548,1080966171660525647),(550,113811198918825),(553,8486430102296889712670),(558,8966135556498762973388),(567,119857237205085),(568,123159933321309),(569,123315045737123898500644930),(580,123160135155868),(581,12987016787981636993041),(589,102816485294234),(593,74960116241692341310070841),(596,194621209395299),(598,15705358563),(599,16242229475),(600,16242262243),(601,4316799350066922192914),(604,1917114),(612,108202698242195238399959087),(618,1523736),(624,73450729886136926427529384),(626,13208413748962376736809),(627,133605831155925),(628,931000429492393648415188647990),(629,13282160193960348811304),(630,297137347494716228791800496162),(631,117570471193471488694116358),(636,1085481321395208337),(638,1117024664621465768),(639,1080992019110232232),(640,113808983597127),(641,1117024664621220008),(655,7600878300365559554063),(656,117659958239255),(659,1058466322915647559),(660,131957302050988),(661,130307833176236),(662,131957301805228),(665,864778000343506977),(669,79171347292193),(670,129207784317098),(676,1819518576525467666),(688,1292558934397468686),(689,14757953769650516557876),(691,1121529913046130869),(693,136355885498548),(694,1103498469489172659),(695,136355885252788),(698,1085496717980950733),(713,123159932985440),(718,14352125398379102158906),(725,7627097172625338603273428251639856),(735,1751936541212688390),(736,4464580488031405129753),(737,14315123789751604543522),(738,2312442300355490579888528234397714),(739,1823994135250616326),(740,1842008533760098310),(741,15089887040847405711394),(742,1508763056686546982),(743,3023169),(744,3514655),(745,3547439),(746,3481873),(747,3514641),(748,3449113),(749,3514649),(750,3547417),(751,222849156487367541195838472198),(752,188030850195478),(753,3383583),(756,113812004143263),(757,26599578134303431016497166),(758,14499591230488700059682),(759,14499591248083033849922),(760,129207784661167),(761,15053101673180065120314),(762,120960977592474),(764,3186987),(765,3350827),(766,968374536943952026),(768,3481903),(770,34155991687194967395319822),(771,963869287847886934),(772,8892398125847945208020),(773,3187015),(774,2892087),(775,1400655222267117600),(778,3547447),(779,102266997989527),(785,3547457),(786,8412728729038447386839),(787,13577348635934461657136),(788,2908499),(789,14942313105852063088706),(790,11806208973589243494429),(791,34156139261156903793066016),(792,15052993570294320398402),(793,279803768576604364068803043350),(795,1982678),(798,14508844018487257410519054),(800,8670983144970466771151),(801,986394433817034909),(803,3187027),(804,1117024664621359281),(805,4464634531228745654297),(807,13208413754460270772294),(808,10551929453568162258970),(810,16644784248),(812,8966104026902922125513),(816,3023201),(817,133605831188693),(819,133603280773303),(820,118211594469399),(822,869297544366383261),(823,3449191),(824,36574286084320138514137113),(831,133605831123122),(834,279805883864684250897179738129),(835,24181431311140196295327758),(836,1080992019110232231),(839,1292559484488859662),(840,1008893188419747873),(841,14206428078128464511811598),(842,16241369112),(844,36573843403009611417452576),(845,36574286196933771651383344),(847,8929151952371149709393),(848,129206576603295),(849,1445722007819452472),(850,8966198612941531087050),(852,3416445),(853,8539496118570289373311757392994342),(854,1026942225639629000),(856,702640711069343775),(858,1094503916765667511),(864,14630912016),(866,810742502202146832),(876,8486479672687237652682),(882,8485749997727039873047),(894,16644915320),(909,96218677207089),(926,1121523315976560841),(938,132502896590993),(941,614091710584585833374241325254),(942,1067478470241165512),(944,9150688574425945243852),(945,16643981371),(946,932356735510749238),(947,1121529913046376658),(948,262473513614047507931055063074),(949,1121529913046393045),(951,132503365746742),(952,6715317457702084681759),(957,1008911880251637793),(971,8265105217604838694970),(977,15704998013),(1017,1753174),(1018,123159664599129),(1019,14315123807345938333762),(1042,1035926881885814886),(1067,1094495120471548102),(1068,8264925050529462878257),(1069,963870386419064855),(1070,12322934001327489499206),(1071,125359158403281),(1072,113813011112078),(1073,11142049619144025038865),(1074,3383655),(1075,1117026313418997970),(1076,2629919),(1077,1445673074652561430),(1078,299601136580997818180438376462),(1079,1616818107568144398),(1080,9150621011627119288416),(1081,1117019166458298457),(1082,1008927826727501980),(1083,19647258394216945615585302),(1084,16644522104),(1085,1058459725644046478),(1086,29319698112935438443741216),(1087,1292568830941724704),(1088,3449209),(1089,16242311280),(1090,15237519564973598654478),(1091,968374535937319057),(1092,1094503917638443206),(1093,3383599),(1094,100949475365906288218857546),(1095,299615645461932312132019552281),(1096,36574286124865180886564896),(1097,12986944725439260139551),(1098,34155991763780352463994912),(1099,2892063),(1100,103366643802269),(1101,1040450275608510671),(1102,127243907148985244444270679),(1103,15772434607),(1104,1008859098928046103),(1105,3481959),(1106,136354475982937),(1107,1058466873409683663),(1108,15704498200),(1109,1094495670428688586),(1110,8523422700980246069390),(1111,1094495120403980438),(1112,3023183),(1113,1035945575932575886),(1114,3547423),(1115,1058448728514674830),(1116,11142297321521979711530),(1117,1094477526137757846),(1118,71635164107590728847581198),(1119,3579060207452397232153),(1120,1094478076094898346),(1121,11806425149669892284448),(1122,8855419025868775497821),(1123,2398346971400487747601),(1124,10551929453568162258958),(1125,8670739917045080899614),(1126,123159932829755),(1127,864744459064320017),(1128,132505849684113),(1129,15705260218),(1130,120960977592518),(1131,1040440377856114857),(1132,4612122915974116933661),(1133,1013406134097330321),(1134,968374535870169230),(1135,11437526296992653131814),(1136,10671595665),(1137,8412710711340798976150),(1138,36574175493949131160223792),(1139,129758144102575),(1140,8966135536155247419546),(1141,10551974489564368805902),(1142,102266998014131),(1143,1044962122311065775),(1144,19647258394216945615552526),(1145,1094503917571096746),(1146,3514721),(1147,2892097),(1148,100949106403997718168330257),(1149,3481935),(1150,3514703),(1151,24181431311148993462222862),(1152,3449143),(1153,1292586425543950368),(1154,1786042),(1155,86322065391674),(1156,1058449279075868826),(1157,8412728729038447321295),(1158,1040449725382910154),(1159,34154552733070276633559054),(1160,3383607),(1161,36574286084320138514333728),(1162,2629943),(1163,19647073926779507122053142),(1164,2810167),(1165,1292563883072208918),(1166,3449175),(1167,2810143),(1168,1094477526137757862),(1169,3383639),(1170,3088727),(1171,2547999),(1172,126456253759655),(1173,1292563332980850710),(1174,26599578134329822517215302),(1175,6641625096034969722911),(1176,1040432131183337622),(1177,9150593984536427307062),(1178,2892119),(1179,1026926829993599151),(1180,98967590600828),(1181,96218006151322),(1182,133606032556210),(1183,16309330098),(1184,103366643826843),(1185,12617998514),(1186,102816283885727),(1187,1589797059895279630),(1188,1589806406616612896),(1189,986391133402873998),(1190,1058448728581857446),(1191,102816082550934),(1192,864778549226750016),(1193,1062978718233223343),(1194,1094504467595583658),(1195,19647258394225192422604814),(1196,2398328957001978265617),(1197,3383631),(1198,29319698112943136232964110),(1199,13960339654),(1200,2744607),(1201,24181431293125797785845777),(1202,26599578080260235488075790),(1203,1099011915513651410),(1204,1040432130981970062),(1205,85766269542459),(1206,12214689846),(1207,1053928081825734717),(1208,19647110820264355939139598),(1209,8265123215508995563547),(1210,4612122915974116999197),(1211,113812004274351),(1212,14508844000472858901004302),(1213,3481969),(1214,12214755382),(1215,129206173802669),(1216,131957301846188),(1217,136351858475181),(1218,11806208971939372072977),(1219,120410080493651),(1220,792727553399988360),(1221,8486484158686758821927),(1222,103366643761203),(1223,1544801199621603384),(1224,113812742193233),(1225,102816753819802),(1226,16624574905800796888285198),(1227,87971601793169),(1228,247607957051759260403119570950),(1229,13872496542762679066649),(1230,1400686012351053880),(1231,1612380482732572742),(1232,19647258394225192691040270),(1233,1116998272918487097),(1234,1094503917571219669),(1235,990912328639144095),(1236,1085492868750647503),(1237,13872496542762075086873),(1238,1062978719844098255),(1239,13208332681418425950255),(1240,1400676665629884454),(1241,15436873824),(1242,15772434587),(1243,1035941176475836487),(1244,15772434575),(1245,299601136617913825975664427040),(1246,963870386486984846),(1247,1058448728581857422),(1248,7084261359569871495198),(1249,16241877163),(1250,1008906378532102201),(1251,279794095952431733781381193750),(1252,19647258430258388293386262),(1253,103915594293390),(1254,96218677321870),(1255,1094495670428672202),(1256,1058466323049865370),(1257,8855202846491604951089),(1258,1035914782559445025),(1259,102816283836459),(1260,68177841823831),(1261,1035946125889749142),(1262,1013428127551529110),(1263,1094495120404332698),(1264,13577366650333239574576),(1265,1040449725315760270),(1266,1058469622188712090),(1267,13960339611),(1268,1008893188419584033),(1269,1058469622188753101),(1270,1085468127255675049),(1271,8412710711340798935190),(1272,968388282987135177),(1273,118211594494102),(1274,120410617782426),(1275,1026944424662982860),(1276,136352328261805),(1277,113813011087535),(1278,1026944424931451080),(1279,13872496542762007986201),(1280,1013431422864801934),(1281,31435871654542306642878486),(1282,1693488158186733624),(1283,132506923425937),(1284,1080993118353596618),(1285,1094477526070509718),(1286,1094477526070542490),(1287,869297544030929050),(1288,123705729695889),(1289,119311374598343),(1290,29319845722916825407553568),(1291,1099011914909311159),(1292,1094495120471548054),(1293,601709892008019875145216278732),(1294,1094498968963555482),(1295,1058466322915647686),(1296,8855495625552529318092),(1297,1013430326775750810),(1298,12986944727638752886809),(1299,118761685827607),(1300,26599578134303431016529942),(1301,133053457621147),(1302,10551929440923711389721),(1303,1094498968359362743),(1304,133056142303399),(1305,127007620407462),(1306,14765744338),(1307,26296202859679909463449614),(1308,11806479192865420607517),(1309,986391685037965471),(1310,133606502392039),(1311,10551893412126692425745),(1312,1544788004408262688),(1313,29319698144468883111936022),(1314,1117019166056308833),(1315,1292586425275514912),(1316,29319698112917294823981070),(1317,12618009843415447429145),(1318,86871888756769),(1319,1445686270402904102),(1320,1013413832088191132),(1321,12214558774),(1322,986376289995956366),(1323,986375740105826446),(1324,16644980856),(1325,118211593429015),(1326,1589814654229102662),(1327,29319698112943136233275424),(1328,1292563883072307222),(1329,15680196381248863199246),(1330,13577312604388730871887),(1331,1094503914618151066),(1332,122408351372412926619615298),(1333,133053592027315),(1334,126455716888743),(1335,14631223350),(1336,132506923163803),(1337,8929066404873313271962),(1338,74962366992199753001500882),(1339,8486475169637500305608),(1340,127008962691278),(1341,113810125045910),(1342,113813011087519),(1343,74961665921321318558793817),(1344,11437373169657520209951),(1345,103366643802266),(1346,3514711),(1347,1058448728716075162),(1348,9150454359204419666040),(1349,1504311682318065678),(1350,1035927981598785678),(1351,1058472368484507790),(1352,8929093430319905046642),(1353,990912325283471514),(1354,129205167079578),(1355,1040428282691272873),(1356,12214255646),(1357,71032878391039350506381512),(1358,111225344855148633803726895),(1359,100949475365900790123339790),(1360,1044962122311000233),(1361,1067482319471370445),(1362,1013412731167154318),(1363,1117026313418735794),(1364,29319845722928921377816598),(1365,15033909344),(1366,96718234826095207838384153),(1367,837701420219359255),(1368,8670983144970063831185),(1369,819708462119526417),(1370,29319845686895725909377038),(1371,240188175867049786649616834577),(1372,15237519564973598654534),(1373,8855504637700055998634),(1374,120410617757883),(1375,2271889873848535090615370251567138),(1376,69521536631065378811396296),(1377,102266796220470),(1378,1053959968669909081),(1379,101167352135719),(1380,136351656190009),(1381,36573843362462369485094944),(1382,1094478076094881962),(1383,8966144560948835467414),(1384,87971601793047),(1385,120960976576587),(1386,34155991687204313848217632),(1387,1589819052812550214),(1388,2744641),(1389,11806353092076122865689),(1390,8929206035155875692742),(1391,8966203116541158547657),(1392,1121523315976626377),(1393,1094504467595583690),(1394,6775144348107096136484854834585618),(1395,846853145309220565352855535686),(1396,129207382007967),(1397,129207382007965),(1398,1085481323207401670),(1399,827043686533867342118183862342),(1400,1121530463204868153),(1401,8265069165717538734161),(1402,571996609764109550677930729494),(1403,864795044317855900),(1404,1445708812874612768),(1405,29319845722916825407619104),(1406,864795044317896860),(1407,1094495120404332701),(1408,129207382007995),(1409,129207784521915),(1410,1089973926376063130),(1411,6899906535768877908119),(1412,129207784669403),(1413,127008761258150),(1414,129205234262173),(1415,29319845686869884500394006),(1416,8670811988390934077609),(1417,299615645461932312131952443417),(1418,864776896872423488),(1419,1540347076943732806),(1420,1589832798117167152),(1421,13577366650333038239821),(1422,98967590600819),(1423,1026942225773822109),(1424,454634856505781752285016908601761049657410),(1425,8670879544584166523034),(1426,8560329705972183711912),(1427,8412701696994047139994),(1428,827009236169709322316370542671),(1429,120960977600719),(1430,1121521666105204940),(1431,8412701700842472407194),(1432,120406858768467),(1433,8412701699742960402574),(1434,8929210537654179291290),(1435,11806479192865622130720),(1436,1094498968359354550),(1437,73450914556265487358607560),(1438,127004197232670),(1439,123155906691105),(1440,1094498968963571890),(1441,10551785325185745502233),(1442,8966135553749580988598),(1443,1094478076094898330),(1444,2028404386888390116774549011972102),(1445,1089973926376104090),(1446,1040432681274695830),(1447,1040455772025569454),(1448,11806208973588706598929),(1449,67707557569739948162424879),(1450,131957301944492),(1451,1058472370632253615),(1452,8929282597998741119130),(1453,601708682971479263127449272524),(1454,127007620407335),(1455,8523413693780991590574),(1456,8855274904080005603375),(1457,1008923972597653593),(1458,1067464173972308110),(1459,8855495625552529277082),(1460,131957301805245),(1461,1040450275608436886),(1462,8486466157489234174016),(1463,1089991520709853371),(1464,16107069552),(1465,8486511180284925698087),(1466,927828394320977935),(1467,12322888959833724805134),(1468,13577312602188029493265),(1469,119859653353536),(1470,12617969311018801094687),(1471,8264843975289668640829),(1472,8670996655768945770638),(1473,16643981427),(1474,12987070831177165439005),(1475,160949132097932079029763121166),(1476,1085496717980573866),(1477,12322934001327489499150),(1478,7600923311624432263215),(1479,8855495625550381531290),(1480,7600923336362504347663),(1481,8929021365024385925136),(1482,1089970077414260850),(1483,73450730016758360065032392),(1484,986391134678106271),(1485,96768768688283),(1486,103366643761311),(1487,846779546095444138),(1488,810742502202261534),(1489,864790096045736000),(1490,1117026313418776754),(1491,36574286124867380446691360),(1492,1040455773099507878),(1493,1094503917571063974),(1494,71032804604059206840533146),(1495,1094503917638443174),(1496,927784408554151967),(1497,101716571013289),(1498,121510666354899),(1499,842269349196808334),(1500,1080977166776803345),(1501,1008893738108059706),(1502,1117012560865607769),(1503,8264843959342521901081),(1504,827014676003959742973000204302),(1505,986391685037899935),(1506,71032804631087402815512730),(1507,103366643679391),(1508,7600878270131204579382),(1509,8486321976872633163830),(1510,1094495120403939471),(1511,963870386554134682),(1512,1058470170803527855),(1513,29319845718421472788291606),(1514,121510666248348),(1515,972895731106365598),(1516,102816149790865),(1517,8966144564796388343986),(1518,819741997962567710),(1519,86867928686625),(1520,990912328639144093),(1521,981871586695684126),(1522,86871888371745),(1523,1094503917571219657),(1524,8523233530552564129959),(1525,1121523315976298665),(1526,14631026718),(1527,614090803558139179633424580776),(1528,255041945181199821217651351566),(1529,8671010152272834715817),(1530,9150679559526484951190),(1531,12483543070),(1532,6863017556719449718934),(1533,12953026672),(1534,927820696397815889),(1535,1058466322915647630),(1536,1080977169931051089),(1537,1116994968142667834),(1538,123159933067360),(1539,118761684787223),(1540,1053910488633172043),(1541,963883576465236046),(1542,4929207435027467398317500863725768),(1543,11812593830),(1544,8375664084311025746090),(1545,1058472916629209118),(1546,10551893420373096783894),(1547,255044967790932804960025493521),(1548,126458200187035),(1549,15772459234),(1550,32039854976035748107878443),(1551,31133086873891927057096778),(1552,1035941172315086919),(1553,7084252339176946802713),(1554,11812593819),(1555,9150666051479267508390),(1556,106113476067358),(1557,8892357580805170086086),(1558,1117019159747502185),(1559,129208053096635),(1560,8634085138372831223839),(1561,1116958680500396061),(1562,9150639029324163661929),(1563,1116991675178483832),(1564,1058472370632253582),(1565,8634098664021563957402),(1566,1058449279075877039),(1567,1026926830597660840),(1568,133053390503966),(1569,9150679559526753444023),(1570,9150593984536695742522),(1571,128657894359136),(1572,711635267551420446),(1573,8412728729038313152669),(1574,120410416078998),(1575,124806650757288),(1576,8412557571359201657000),(1577,8929151952371149840465),(1578,102816284008602),(1579,1099011914909573335),(1580,123615100178952994481725446),(1581,990912328102273181),(1582,129207314825403),(1583,68915671624569631903293594),(1584,12618036865013211848726),(1585,102816284008621),(1586,13825065019),(1587,1058470169796796582),(1588,68613513974664914764382374),(1589,927843788423290895),(1590,8855148803289835233310),(1591,1040432681274720431),(1592,13960339627),(1593,114363102486726),(1594,1121521114201645228),(1595,13208413754460270772262),(1596,888878731603387024313852297264),(1597,1040437628540108969),(1598,13577312604388730609711),(1599,133605361377451),(1600,68917073739273562312286415),(1601,1053941280395296874),(1602,1089991520709894331),(1603,85771571175457),(1604,927840490828922958),(1605,8486430115490425069607),(1606,837755296960430113),(1607,15704998003),(1608,963872585442344983),(1609,8043645194133748531233),(1610,1008905284121591904),(1611,255032272593907155633241767950),(1612,9150620988537844391975),(1613,1094495120404390089),(1614,279803768724178316658479456278),(1615,11806208974138395328529),(1616,12322780866295170981919),(1617,11437373169657520111647),(1618,1035930730847658126),(1619,15705309280),(1620,15033229408),(1621,15034171488),(1622,1094498966815842487),(1623,8966176069101918019757),(1624,11806425149670160719904),(1625,1008859097451470879),(1626,26296534901072137126412313),(1627,11806208974138932191257),(1628,8265069139324829949967),(1629,23878056036510077672480790),(1630,6862837375893064073265),(1631,1058470167984726170),(1632,15772459210),(1633,1099011913835569335),(1634,38219483530618670629929661365341126678),(1635,68173412163607),(1636,648586521364127759),(1637,11806461196059701379097),(1638,1080993118353318063),(1639,981871586695659553),(1640,1080993118353195051),(1641,9150679564477508575415),(1642,9150666051479267631279),(1643,1013413282802032797),(1644,97020909219052508233990176),(1645,788217906391629969),(1646,1053928081825734689),(1647,106390084321065885076029457),(1648,113811266068650),(1649,981870486714064929),(1650,8966176092743230144678),(1651,12323339334091253866510),(1653,106115422740637),(1654,13577312602188029632529),(1655,1094498968896454834),(1656,1396207697397170198),(1657,11437733493362508881970),(1658,14351864157160289329175),(1659,15237276345301798739990),(1660,299615645461932311582263738393),(1661,8670996659618042208458),(1662,1062978718233125037),(1663,103916131229862),(1664,129204495949967),(1665,1917146),(1666,14631305280),(1667,1982682),(1668,7084391996402779259034),(1669,1982698),(1670,7600761188634916823101),(1671,108202661326189092844003375),(1672,128657893859424),(1673,1121523314097201318),(1674,71635939204162631087915162),(1675,1103503417291497651),(1676,26296534923593984359268377),(1678,9187528012779088347305),(1679,788225053955334286),(1680,842269349196734606),(1681,86441406191725022686732313),(1682,23878683284360327426474001),(1683,129758144454826),(1684,279807093454708262015361998880),(1685,981863890114289680),(1686,1080949679992610877),(1687,279803768724178326555694850080),(1688,4316911943906366947368),(1689,1785915),(1690,6491118844266153468700924303376398),(1691,8966158054153451397289),(1692,37783396393906147640672288),(1693,96722920708922994317451296),(1694,20771215915288153484462613428554760226),(1695,8928926761944420720733),(1696,1103507265045233832),(1698,16107651184),(1699,8855495613456760414378),(1700,16108044400),(1701,15705260156),(1702,113643491624268673533354039),(1703,16107913328),(1704,9150512902143969075257),(1705,126455515504777),(1706,1053962166686457949),(1707,1396214294466838550),(1709,1026919682966642856),(1710,1053944579467083944),(1712,73451099037210425460940954),(1713,128656686399566),(1714,128655343992862),(1715,7600896314764337471503),(1716,136355147104376),(1720,15704768542),(1724,102266662387880),(1725,1982523),(1726,1982650),(1727,126458467950694),(1729,119858982264886),(1730,1080969471202172961),(1731,16242131130),(1735,1080962878159519856),(1737,8855473044873370263623),(1738,1117005963795832910),(1739,1116994968679555130),(1742,136347764138073),(1747,117656066465881),(1749,131957100331120),(1751,255042247670909137507758366745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546919,get4 s2546919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a639481010e11 0x1c0c36f80fd0e41 0x346e08386d281fb 0x350e3de81210de1) (w 0x2bd265ec1251979 0x198c2464af58502 0x356651e84ab06ee 0x357e3f782890dc5)) (q (w 0x32de65b808b10d5 0x121a60dc4bb1835 0x125a6b5c3070612 0x47436142318462) (w 0x200a29dc53b0dd2 0xddc22e4c939926 0x1aba22eca3d0956 0x12ec5534a3d820e))) (q (q (w 0x22c64e4d6d82a2 0x40468d4c9d8212 0x1c9408586be9a37 0x12f459246bf8f5e) (w 0x1caa6b7c4bb0296 0x14cc3da870b0202 0x1ed4659872a8a67 0x39a6b9c0f71967)) (q (w 0x7dc1714d759236 0x14ec0b887b49aef 0x12ac1908b4e82e3 0x362656482e89b03) (w 0x1bea6c2c39b1b09 0x3f468d86d50226 0x343668687f081fb 0x1452560c3ed1581)))) (q (q (q (w 0x65c31e4d1b835a 0xdbc68d89049b17 0x3564560848d06ee 0x12365ea84891a06) (w 0x1b72560c58d0f89 0x9e43c44bd58502 0x56c35b4d598de6 0xe7455b46c78d8e)) (q (w 0x67e0cf879a956f 0x363615c81970569 0x2ab2689c1631a25 0x1b8c0908af995f2) (w 0x1f843d787eb0ef2 0x22560fb88949b23 0x315255bc10d156d 0x3666115866701ae))) (q (q (w 0x2e7a6cdc0c11275 0x367e17281eb0572 0xadc6cc855117ad 0x366c44c80d7171e) (w 0x16dc60d89f70942 0x340c0d4848d090a 0xddc1b7895281af 0xfb41f98a76890b)) (q (w 0x121453bc48707e7 0x340c06b8d6b08ba 0x36041d84c1b920a 0x1aaa6ccc4ab1ade) (w 0x335c39d46ab84f6 0xb8c0ec82b9007e 0x9ec355861d0bfe 0x215461681f702b6))))) (q (q (q (q (w 0x1fc43e288410f1e 0x241402c858d1a9e 0x340c60d85b71b32 0x70a60dc5bb091a) (w 0x123460d8cd3018a 0x346a0e1c9051a06 0xfcc243837706de 0x11746b589051837)) (q (w 0x70e68181c319a7 0x306e22e8d6b1835 0x1e220e1c5b30385 0x34ba66bc83b02b6) (w 0x1b7268dc12104f2 0x6b44824d998212 0x340c0e18cd29b37 0xb8c2d380ee8387))) (q (q (w 0x137c355861d0d06 0x2034404815b03ee 0x35c2db8d810ebe 0x201c681848d05d6) (w 0x9ec4098d330f32 0x70c408877d0f66 0x34cc3cc8d031836 0x21bc26340d78386)) (q (w 0x1d7c0cb815b007e 0xddc1b784850a2a 0xfcc26f84a7090e 0x20341d887291012) (w 0x16e46758d6b08ba 0x123440880d70b76 0x1e643ef88071a06 0x35e0e1877d1a66)))) (q (q (q (w 0x346c37340ef8b66 0x16c4406436f8f66 0x119c242875f06de 0x11744018a770f32) (w 0x1f7c68180ef1ad6 0x35c0e1877d1a66 0x3bc2da80d681df 0x1e644838a6681af)) (q (w 0x340c69980d7091a 0x246c60a40d78386 0xdc0fe897081df 0xdbe44786f08387) (w 0xde41cf80390c09 0x1aca1d8c7bf0d76 0xba208bc6fb022e 0xdbc41c43f39b3e))) (q (q (w 0x11764348cb086df 0x16208bc6b1022d 0x216c38e448583ca 0x56c4ca44878a42) (w 0x1ac648f8404891b 0x243237dc03701d5 0x22d437d475f869e 0x216e60383828f33)) (q (w 0x21be01b81fd11e1 0x223e214842f0c61 0x162483c8f70931 0x21a4074491b877e) (w 0x29de0598b51132b 0x1a0424b836b0a6d 0xe0a603c3a10cb6 0x11ac24b4c1b807e)))))) (q (q (q (q (q (w 0xe9402f4cd38726 0x34ce1b683c280bf 0x317a6b5c9611715 0x1a3c0754d818192) (w 0x2d226cfc0350d1f 0x75c038800d02ea 0x174c07580e903b2 0x17225a4c239116a)) (q (w 0x3a40ec8071001a 0xfc2f1888b182a 0x1c64838984801b 0x13b26d0c5b110a1) (w 0x16b4429417d82fa 0xba45a482e689db 0x1b407345ad8c46 0x34d2036c0870156))) (q (q (w 0x21425a4c6230ba6 0x29546c34d358b6a 0x3ec02080f50182 0x361e37a811f0d9a) (w 0x361c38981150de9 0x1cdc08486f49b0f 0x16ec40e4d879b0e 0x2a526d2cd871b47)) (q (w 0x1045524a958196 0x1b3408387371afa 0x1bd40898713023a 0x361c40e8da50f82) (w 0x36960d489cc9b0f 0x32c26d4c39b120d 0x115c5044dad859a 0x16762ce87f69b63)))) (q (q (q (w 0x36ce2f289011945 0xce619f8339143d 0x118219fc1f910c5 0x23436f4863819e) (w 0x78c68081e89b6b 0x34060d3826518a2 0x2a326dbc1c70f85 0x27340a94db98352)) (q (w 0x11826ddc1a7176e 0xe741184dbd81b2 0x136e0b384da8463 0x2e3a68acd150a29) (w 0x3b26dfc5130a4a 0x100a6dacdb50d62 0xe441bf4dc19232 0x371608386f89b87))) (q (q (w 0x371e36f80910ee9 0x348a4d1cac91345 0x1e643224dc9820e 0xe044b08a3e8f33) (w 0x1ba44b98cb6947f 0x1ed24b9c7b50efe 0x125a65bc1190a76 0x41c48b4dcb88ce)) (q (w 0x35fc4204dcd8116 0x373e48a8ca29aff 0x13f21f9c1a907e5 0x35443d744fd831a) (w 0x109404684009aa3 0x374e0fe85369ba3 0x28b268fc1a11a3d 0x2d45a14dd5820e))))) (q (q (q (q (w 0x375e1f98058816b 0x2ada6ecc46d0929 0x21fc0744ab78696 0xba4298849890ff) (w 0x220430c865b0af6 0xaca298c5e50bc6 0x2f9c59d4ddb85a6 0x26f601189bc9bbb)) (q (w 0x6340198a8b09b1 0x2a2e0b18a9703d2 0x37326efc16f03c5 0xf9c0de4de183ee) (w 0x125c02e817f066a 0x17c24586050a6e 0x23d42eb83a5180e 0x76444586810c06))) (q (q (w 0x121c4b8405f83f2 0x6f61d2849682ff 0x126211ac2350b89 0x23d40de448b8736) (w 0x5ee0bd8abe8baf 0x2f6a302c21f19e5 0xcde44484ab066e 0x2afe16b82d502a5)) (q (w 0x12423f87710e39 0x1dfc55986b70756 0x7623b8c7831216 0x125c33285d316ba) (w 0x1dc43c4877f03f2 0x11841d783ad08ce 0x843a986b7165e 0xe443c18051008a)))) (q (q (q (w 0xeb61c780330712 0x180c2e888c91ac9 0x76c0cc8b608ea7 0x2cfc3a9419983b2) (w 0x28cc0aa82b70332 0x30ec02c87f3075e 0x242c47989df165e 0x11401083ad169e)) (q (w 0xe246b78023009e 0x18c20ccc38f0066 0x28fa1c4c419083a 0x13a43c643ad806e) (w 0x13a61ec822e875f 0x2bba3a9c4210931 0xffc18183cd15ca 0x16644ad892300ea))) (q (q (w 0xc5c24c865b0b36 0x6dc11e89988607 0x1b40558179000a 0x5e607580ad05d2) (w 0x9a20bfc9a302fd 0x20ac6288d8f0496 0xcc4e541b782c2 0x28e430c85e301d2)) (q (w 0x1cd4080826904de 0x213c05782a90196 0xb5c38882d10f7e 0x2834441423d836e) (w 0x6de0db81c1047a 0x2304441423d9506 0x25021e6c19d036e 0x58441583cd18a2))))))) (q (q (q (q (q (q (w 0x9ac0dbc23d036e 0x2ecc0e28d8e847b 0x69c0db824b03c6 0x84541423d847a) (w 0x6dc0d3823d03d2 0x7e2da801e836f 0x31520bcc17905c9 0x624607423d8196)) (q (w 0x363c0db8263079b 0x7a4021821c8ee3 0x524441c1a7181e 0x6dc13187710516) (w 0x1dc643582e48517 0x1cd415c80af020e 0x21411e82af056e 0x6740db826104de))) (q (q (w 0x1bcc14887bf0516 0xa4416889f88523 0x984145819d055e 0x21da145c267036e) (w 0x7ac16787bf0202 0x20ac4e58b9b02a6 0x1c4405787350572 0xa2c0b080c50042)) (q (w 0x6dc042823d056e 0x1cd408588f0847b 0x24dc02686cb0f7e 0x78c019804303d6) (w 0x8f4112826503d2 0x6dc042882b0572 0x99401081e8847b 0x6dc11e82af0566)))) (q (q (q (w 0x33a43d941b7834e 0x1ea413d8790847b 0x1cdc6c388c88517 0x6b453942918f16) (w 0x7dc0ea42d1952a 0x75c0758c6c8d97 0x2a5a388c5d3116a 0xf841e848778412)) (q (w 0x2a721f0c403080a 0xa7c4d049418b9e 0x2654173463d8c7a 0x18f414e82a5132b) (w 0x4dc0334999807e 0x27e60fb899880cf 0x2142519c35719f5 0x25046584a3f8b66))) (q (q (w 0x241e4838cca9283 0x2e1a539c35710c1 0x14c1484ab384f2 0x26ee13d89ba95cb) (w 0xe625aec8f5092d 0x271a5b0c279020e 0x2bc6c54b878122 0x1525edc2f3055e)) (q (w 0x3a2603c3bb1352 0x2f6c05782b908ba 0x307222ec1f705e6 0xe0402e83630366) (w 0x2e760d68b9c97b7 0xd3260ec4df1405 0x3465083950c76 0xe5601a8978801b))))) (q (q (q (q (w 0x306a628c27904b5 0xba430c895b001a 0x8e43b4400d83ee 0x23c44b881750362) (w 0x23220bac68f12f2 0x1be260dc09d0d62 0x31b64108717022a 0x21d6230887508c9)) (q (w 0x342a437c10b10dd 0x8ac13284af18ce 0x15b4186852c98cf 0x12c420585870a2a) (w 0x319c5f58d1309ee 0x984115814713da 0x15b60288025034e 0x2a0c60781c51105))) (q (q (w 0x842b685b104ca 0x80c0a9456d803e 0x8944f681e31107 0x1cd45bc86b2981f) (w 0x205c08486ee98cf 0x1aba679c73119d3 0x1a5437c4cfb8842 0xe262e483888d2b)) (q (w 0x341a633cc670e49 0x2d646854d6f8456 0x32c04f822b1ade 0x2cd42048abc96b3) (w 0x34344784b3581a2 0xb9a686c7250f5e 0x1eba696c7bf1a5a 0x1fac38387f11b5a)))) (q (q (q (w 0x213c0fb87c49adf 0x2e365c687ea9b17 0x1c9439588950e41 0x22563958be30e6a) (w 0x22d41738c150e41 0x2f8c3954d8f8c46 0x30544b08ca097c7 0x378e2c687de92c3)) (q (w 0x28d46834de58fe2 0x8ac68b822507de 0x69c2b681e887df 0x1184683456d84ca) (w 0x12f468e8c5e9a2f 0x2dbc23f84090b0e 0x345c6838481157a 0x1aa204c021004a))) (q (q (w 0x21d41838373026e 0x2bdc0a38d170912 0x8ac1f7840915fa 0x942da85b304c2) (w 0x2d642b680550032 0x342a02ac0210566 0x1ed2035c4af171e 0x344683440996fe)) (q (w 0x102c26c806b0913 0x64c0c6806080d7 0x1dec0628c5f005e 0x102e25e80fb0a66) (w 0x317c68384f707f1 0x2bcc40d43f9897a 0x19141c085339802 0xde45ba8d0d1b1e)))))) (q (q (q (q (q (w 0x19c1a08d3296ff 0x724016834916fe 0xae41fc8afd15ee 0x16c4042822b0566) (w 0x154205856d00b2 0xb65ac85b50b66 0x7ac1c885391a59 0x14e2031c06100c6)) (q (w 0xde469683c515e6 0x35bc00b813700c6 0x178c4bd86190cb6 0x11c444a80e70bce) (w 0x2bc068801b018a 0x21426e840b005a 0x16d42b680590b66 0x5e02a85b116b2))) (q (q (w 0x8ac00b806b0b0d 0xfbc2d8826504c2 0x161c59a8d06802f 0x3ec030877a8037) (w 0xc3456e80a2805b 0x8c0328b2f0786 0x156193802b003a 0x1c44347868b18cd)) (q (w 0xb402a837916ea 0x13ec27b8193031a 0x137425e858102a6 0x68c00e802b0036) (w 0x65c01182a7055a 0x15b402c83ef002e 0x89411585b50b66 0x2d642d88261010a)))) (q (q (q (w 0x6e11589c2802f 0xb606880c508e1 0x54c01081cb0565 0x12bc26684f7071e) (w 0x342c1ad85151606 0x89411584bd0036 0xc8c051401b802e 0xd6c58184af09b2)) (q (w 0x2d6400b82650456 0x5e1158d0b0036 0x210200dc1a90a25 0x1863d080558b1e) (w 0x1e6a031c46d156d 0xa4c69b4065919a 0x1ae1cf838280cf 0x54a09bc33102f9))) (q (q (w 0x100a0bec1831326 0x89621081c98122 0x98601389691831 0xa9e1c7836d0719) (w 0x206c42c89790e55 0xf0e268868886db 0x2c5a1f7c01704d5 0x235c4918cc30626)) (q (w 0x244c64486190ab6 0xae416b82d51996 0x48411581c70cce 0x1b8c14489750e0e) (w 0x16dc3f087dd083e 0x1ebc3f885b10fde 0xf645f043f9803e 0x4c233846d0fbe))))) (q (q (q (q (w 0x25d438386670572 0x7c3d784310512 0x1fc43f783f90dc6 0xfe62d885b70fc2) (w 0xf544d48c731855 0x1bda205c3231136 0x35b420584cd838e 0x163440844d18456)) (q (w 0x229227dc85501a2 0x13462d8841709a2 0x21436f853b1485 0xc4c26987f31416) (w 0x26a41c789e30cfe 0x8c0158391076e 0x16c41158d6d18e2 0x282c0428aa88adb))) (q (q (w 0x19fc3f9831309a6 0xe444d489e3071e 0x279c01680290042 0x8ac6b6856d056e) (w 0x16c426684d10b62 0x31c44f382b6899b 0x133626686e889a3 0x32a440b83371a21)) (q (w 0x208426883a90a7e 0x15b62d8822b1ada 0x26a41fa83eb1985 0x8ac6b684d10816) (w 0xae41c8890687d7 0x484115866709a2 0x188c64f440b8862 0x1b3c4bb866500b2)))) (q (q (q (w 0xe441db85430932 0x102c33384d10572 0x102e2d8822b0242 0xcdc2a1c58b0f79) (w 0x35b426883a90a7e 0x229420585b10f8a 0x13342d8822b07d6 0x37c33f43378ada)) (q (w 0x71c26889a909f6 0x8ac6b6856d066e 0x7c2db83f90b62 0xcde16b870681bf) (w 0x12b454380d11bc5 0x24a41158cad0fe2 0x199c46c83368753 0x1fc426984131816))) (q (q (w 0x15fc3f08153142e 0x1f942d9828d0b0a 0x24c402c81f70306 0x1ebc131822b0752) (w 0x98e06f87eb003e 0x60c333824b052d 0x162c3f44297803e 0x72c4aa83378fe2)) (q (w 0xa5a0d1c6670346 0x9444a1426384c6 0x59411581a31912 0x285c25583368347) (w 0x1c6c02c41a38346 0x178c30c8cb105ce 0x1c1c392810101ce 0xadc05780c50196)))))))) (q (q (q (q (q (q (q (w 0x21400f87af0456 0x262407a86be852f 0x1c921d4c0fb0046 0xea417a43eb9762) (w 0x1646a98a6d03ee 0xa5c0cb82ab034e 0x7c3d787eb0572 0x8ac131826902aa)) (q (w 0x8ac4a180df0346 0x31fc05c87de8347 0x1f1c39280a301ce 0x100a05cc0850e8e) (w 0x2e404f87dd084a 0x248c0af83130bee 0x2426188d70bc6 0xbd425686191342))) (q (q (w 0x1646568cb103ee 0x1fbc1e681ad0752 0x6240c782930dc6 0xaac0e08c8902e6) (w 0xae41258297032e 0x282c49080851286 0x94c3f587af0346 0x2e606f822b003e)) (q (w 0x57e2bf8c75142d 0x28c2de8aa514a1 0x33fc65684ad13c6 0xac490815f0cce) (w 0x199c0e081ad0046 0x178c0738bec82bf 0x34144618619031f 0x32c04280af01a2)))) (q (q (q (w 0xadc01081e900b2 0x68e490826f0456 0x68c172886b0e69 0x32c06880fd1a0a) (w 0x57c15b80af018a 0x199c15c892104de 0x125a0afc0850456 0x1645a98cb1118a)) (q (w 0x7ac4e98c25076a 0x84013839105ce 0x1620d1c65b0c32 0x63c0d14263984a) (w 0x2bc33382b901fa 0x341406880cb018a 0x21411584d101a2 0x12b42068a2e831f))) (q (q (w 0x54a0d1c38f1166 0xa5e2aa88e90982 0xe3c0d1816509a6 0x299c0e080230056) (w 0x8ac0af818f141a 0x313c49e415f8cce 0x28340e0817d031f 0x5f612581830456)) (q (w 0x134c6278c631251 0xa4010838f195a 0x9a40c1824b02fa 0x8ac333815f04da) (w 0x2e606f801f0172 0x9a4136817d168d 0x44c37840df8456 0x5f61558b9a82bf))))) (q (q (q (q (w 0x12520d1ca4f1185 0xfc2d6426d883e 0x99e1f782668753 0x15121e6c6671a15) (w 0x7ac0fb88430776 0x14ac69282f50d92 0x340c413846102be 0x8c0158b330fd2)) (q (w 0x34402c8a0d032e 0xf5c2568167099e 0x285c66181550e1e 0x33fc16a87bd1a06) (w 0xf3415c82cf04a2 0x57e4138d0b029a 0x28c43180d914a9 0x342c68182dd07b2))) (q (q (w 0x57c68580df0147 0xaac01581c10046 0x1f42318d028777 0x330c51784ad00ce) (w 0xaac0158d0b0776 0x7c0af81c11906 0x19c0688a0c80cf 0x340a033cd031a16)) (q (w 0x19c333415f81a2 0xfc34940679a16 0x369c17b43bb8202 0x3d450080fb1042) (w 0x1fc440083bb0e76 0x340c5998c7f08c2 0xb3c16a87c50e2e 0x2140aa84bb189e)))) (q (q (q (w 0x199c0e082ab032e 0x16401580231a16 0x59414b8165034e 0xaac49080670b16) (w 0x342c13486670382 0x8c0e080a280cf 0x12b400f88e9145e 0x199c155802b00ce)) (q (w 0x2832033cd0b04d2 0x342c033829782be 0x1ecc11e877080cf 0xa5c685423d8e52) (w 0x50e25f8142852f 0x2af20c7c18f02a5 0x704011802b0146 0xa3c6818d0b0cce))) (q (q (w 0x199c12581c1031e 0x19e0338d0b052e 0x342c033815f01bd 0x1e442cc87bc80cf) (w 0x1d043c985de8147 0x2ac14f800501a6 0xb94075806d015a 0x195c31188b50bba)) (q (w 0x2340838a290802 0x19e03384b881a7 0x57e35c85990d91 0x63e38085990e1d) (w 0x1c0c39080ff0d75 0x40c40c4117822e 0x35c44f4858b0e1e 0x3ec1588bc70192)))))) (q (q (q (q (q (w 0x40e2dd84b91a06 0x1c3c40c81150de1 0x92c2c58c6c8497 0x12e42dd810305a6) (w 0x92e08986f88207 0x316a147c02314a9 0x37146b842978056 0x1c5c06482b7051e)) (q (w 0x12e407d87c50496 0xa5a125c1031a06 0xa3c6b88c3108fa 0x12e407d80c9056e) (w 0x40c125858b1a06 0x92c2c587bd19ba 0x43c41041038206 0x92e618858b0f8a))) (q (q (w 0x2aca147c1a51711 0x40453b4297820e 0x5ee25a817a8203 0x88a130c02104c1) (w 0x32c6dd42238212 0xb8617083688557 0x1261da80490715 0x70a0e3c571038d)) (q (w 0x13415541c38216 0xda60d48dbe8557 0xeee01a81f51329 0x340c1e6c0d10971) (w 0x1004698857887df 0x102e4b6878687f3 0x155c158807d08bd 0x118e68184b91a16)))) (q (q (q (w 0x1da266cdd10df1 0x2b45408237000a 0x1be404e82810c96 0x185432888c913b2) (w 0x133432b88b50bba 0x151c42a84630796 0x12e414c81031a16 0x1f6c033840b07de)) (q (w 0x13362da87c488c7 0x340c0158dbd1311 0x133e25c82b70562 0x2c9a27dc03f00b1) (w 0xac68184cf002a 0x342200ac4b9056e 0x20dc49c80150b6a 0x12e415b82b10382))) (q (q (w 0xfc59987f0802b 0x5416787c508ba 0xac02c85b11a92 0x340c08181a70046) (w 0xadc1588463106e 0x12e200ac4b907de 0x7e45fd41c1834e 0x1644638d9f0f8a)) (q (w 0x5436881970382 0xac415c809d0206 0x19c20583ef056e 0xeac26840158972) (w 0x118423287f107da 0x1a3c01586d1007e 0x340c08180591b3e 0xadc0cb8837013a))))) (q (q (q (q (w 0x12e4033840b07de 0xadc0d3801503d6 0x367a00ac4b907de 0x363434741c183ea) (w 0xac59943ab91e2 0xcc01f87e9056e 0x340c25c81030756 0x19c205809d07de)) (q (w 0xeae00a858b104e 0xb9413d85b1108d 0x1fa460a85e30c32 0x40c15882b911a2) (w 0x2741f78d030972 0x542c580670816 0x1ef41d581f71a92 0x10021d5c0150b16))) (q (q (w 0x118e2f2891d130e 0x118c2da8ac5108d 0x118e04e83fb01d6 0x118c01f8b330fd1) (w 0xeac15b80230056 0xfbc68184b90206 0x162c41380670816 0x16e46a443ab802a)) (q (w 0x18040e0833f0f7a 0x1b2401a80eb0bce 0x27400a858b0756 0x275c08180670816) (w 0x315200ac3ef0972 0x5402c84b907de 0x40e2da8846802b 0x342c4ef802b056d)))) (q (q (q (w 0x12e406884b91a06 0x543f983ab9a06 0x33c4de82b6802b 0x12e468180151ae2) (w 0x152200ac0670756 0x2e9a1d5c06f0c56 0x10940694463883e 0x133e6b580ea81a7)) (q (w 0x9b2268c9c10e39 0x1cac172852b91ee 0x274630453f8e42 0xb1400480768a93) (w 0x23243288ca31502 0x188c45a861505ca 0xb160e98ca28013 0xe2a2b6c281174d))) (q (q (w 0x370a2bfc8610eba 0x8ac46945858692 0x554133406780ce 0xf0e19d83c28bef) (w 0x2dda325ccc90e75 0x25822e6c3170b9a 0x26dc2624689862e 0x108452f468b90ca)) (q (w 0x2f945df86e88e0f 0x1c6e4dc8da48e23 0x1d76373808b0ef9 0x216636e82890f51) (w 0x21ae550818d152d 0x3da44acd2100b1 0x16d465940f78b6a 0x6846ef40f781ee))))))) (q (q (q (q (q (q (w 0x231660488128343 0x1ce2463c23300ed 0xa2c3b944d189a2 0x1efc13d884c8517) (w 0x2bcc1d648cd8f12 0x1cac3f0881b0d86 0x200c3f088190696 0x1cd40fe86b28697)) (q (w 0x16942eb48d38e42 0x7f4173862f0c42 0x235e65c872a8baf 0x1b8c3f78d950105) (w 0x1fc2041c7e70fd6 0xfc3f548e988da 0xa0467c48f78e6a 0x1c0416687aa920f))) (q (q (w 0x294c4c5492992d6 0x1f7a498cd7f02b6 0x82444148e991d2 0x24f618b83fe9107) (w 0x11924b0c05103d1 0x273a1eec46107ba 0x287c1ab83a71216 0x14440a18518874f)) (q (w 0x6b46a38b0c8287 0x162c3e2496986b6 0x163c3e2496d8f7a 0x33c4c4c79112ef) (w 0x97448c84049317 0x265604886ee9327 0x1cc24d0cd930fd5 0x1e2a4dec785013a)))) (q (q (q (w 0x2f4a4e0c7730b2a 0x2b0c3c749c38122 0x12546c28492939f 0x10044ca878493a7) (w 0x36c42a949d7927a 0x10844e987ae93b3 0x196c26a8a250242 0x32a44ec84a70d16)) (q (w 0x16c423385b50b66 0xd0450f806109ba 0xd0c3f9833b0972 0x15f427a89051afa) (w 0xd064c384048677 0xd0e41a858f0f39 0x129c25584c500c1 0x4844bb44c58972))) (q (q (w 0x1eba2bec4d5033e 0x215a345c7bf0736 0x22244db87f3087a 0x12e44828d7d0626) (w 0x261e1ae8afe92ef 0x125a4eccc650f29 0xe0c4ad865b0afa 0x27a6555884f0736)) (q (w 0x256c32d819f092d 0x163c3d2839b0706 0x2fda4f4caab13d2 0x241407d810f14aa) (w 0xb9c2d385369403 0x282425384cb03a6 0x21944bd885d0692 0x196c32f862312b6))))) (q (q (q (q (w 0xe6c50083c50cca 0x119c3d587a50f22 0x39a505c0330972 0x30c1748bf704aa) (w 0x132c23281d3015e 0xd2450484a70a9a 0x22d44ad886510ba 0xf14332865b0c46)) (q (w 0x163c42787c51402 0x12e448284671416 0x24d451241d38066 0x1fcc26a857d044a) (w 0x27a40e9806116b6 0x16d42d98aab091e 0x16c42338d7d0b0e 0xc2c1848307120a))) (q (q (w 0x74e4ec833b12ee 0x2aac3f984491385 0x74c21f843d09aa 0xcec4bb85b108ce) (w 0xcc1c241d393b2 0x30c23280f90692 0x21404683cb17ee 0x256c491840307fe)) (q (w 0x274c26a87f30cb6 0x7c4828417087a 0x153c56384ca811b 0x21741a48a09094e) (w 0x125c32d895b10ca 0x213c3e2839b1402 0x119c6be8a0b0b1e 0xcc00f84b90b62)))) (q (q (q (w 0x10fc13f8060887f 0x123c046858713d2 0x16c42338d7d1556 0xc2418384b9120a) (w 0x7c4ec833b12ee 0x2742046c1d3139e 0x28842c3854d018e 0x16cc247808d0672)) (q (w 0x35f418383090676 0x23625c89050b62 0x51c29680270a29 0x21d41fb858709fe) (w 0x12ec58f84ab0622 0x14520e9c3571412 0x74c1bb837318e2 0x279c4ef41d386ae))) (q (q (w 0x12ac0e9885f0db2 0x35f41ab8a090976 0x23425c89050b62 0x1f146c582be83a7) (w 0x7f422386d084ff 0x9fc15f805903d6 0x2c7c38b85b50f8a 0x2414233858f106e)) (q (w 0x35141cd808d0972 0x74c4ec8aab0b62 0x16422386b884ff 0xb9c6d685d703d6) (w 0x351425c85b50f22 0x188c380839b0f56 0xafe6a283c50cca 0x28e419dc5b50f21)))))) (q (q (q (q (q (w 0xafc494833a887f 0x135215fc9d91556 0x1c0415f833b822a 0x74c13f879f163e) (w 0x24142d884671556 0xe4454d41d3811a 0x23d41e284970fe2 0x46c49482e50c42)) (q (w 0x185c2da89ef0f8a 0xf5c1fb89670aae 0x12e42338d7d091e 0x2c7c38b85b11a8a) (w 0x27f40e9826f1556 0x145213fc837120a 0xafe5718a9b18fe 0x1994311862d0999))) (q (q (w 0xcec137858f078a 0xddc1b982bf13b2 0x2aac0e9827f06a6 0x35f458f89fd0e2e) (w 0x351425c890508ce 0x9fe2c788370b62 0x2aac15fc5b50af9 0x11c0748bf68677)) (q (w 0x21c26a40478066 0x3a4587803d0b8e 0x21c52b8bf6810f 0x7ec0a286d1008e) (w 0xa7c15d82bd03fa 0x34bc17282e900b2 0x1d443ed8343120a 0x188c1cd826f0b1e)))) (q (q (q (w 0x13341e28665116a 0x2aac2c78d450676 0xc1c2d88467091e 0x276413f808d0612) (w 0x21e04584d4808f 0xc4c4db88570fe5 0x16cc0234145920a 0x26c1d08388808f)) (q (w 0x3ac24b8495016e 0x18842f188f501d2 0x12c36841fb8c32 0x230c174805903fa) (w 0x289467b865a8577 0x273c26a8487146e 0x7ec15d87c5003e 0x1d443ed834301c2))) (q (q (w 0x1fcc019826f0b1e 0x7ec0278bf683f7 0x19642d98aab0676 0x11c1ab833910c2) (w 0x119c6be827f011a 0x16c46a284b9120a 0x1fcc21e8144808f 0x196c4ad8b770706)) (q (w 0x13c4ec839b078a 0x130c6a28d7d0066 0xba465e8a54811b 0x1e441e286650c46) (w 0x29cc3ca41fb824e 0xd2455c41fb83f6 0x13d4352865b12ee 0x2344ec8061078a))))) (q (q (q (q (w 0x120458f81fb009e 0x12e448284671afa 0x11c3cf85b11a8a 0x2360e9826f1556) (w 0x7ee3328623087d 0x9fe3d589d9078a 0x125a15dcd45009e 0x119c5ff839103f6)) (q (w 0x11c3d584b9120a 0x9fc0e9826f1556 0x119c04687010576 0x2aac02385b11a8a) (w 0x2aac15f81d304de 0x9fe08484d4811b 0x241425c89871af9 0x22d42ee81788577))) (q (q (w 0xf2451286650c46 0x135415d87f31922 0x9bc3c987410686 0x1e445558bf704fe) (w 0x119c0e9808d0b6a 0xe445ff4179808e 0xaee1e284970f2a 0x9bc3d58619087d)) (q (w 0x74c0468bf704fe 0x11c0bc87011556 0x2145678c90857b 0x35f407480eb015e) (w 0x2fdc13f879f120a 0x178c0238aab011a 0x7ec15d42bd857a 0x5e438082bd0066)))) (q (q (q (w 0x9bc0468bf704fe 0x24142338aab03a6 0x1eac2d88d450972 0x35e2023c5b3008e) (w 0x2360a8814b029e 0x5e64468ad31279 0x248c0bc8ddd00c1 0x2764245865b12b6)) (q (w 0x12e448280471afa 0x35142c083fb082e 0x16d4555857d0b62 0xc6422141798b66) (w 0x24142d981790672 0x36ba0bcc3fb0972 0x163c36841d38212 0xd4c59641fb8d72))) (q (q (w 0x35f40bc87f31156 0x23425c8905008e 0x9fe1ae88aa82f3 0x1c1a15dc5b11a89) (w 0xe6c15ec4d50afa 0x16d42d98d451556 0x11c13f87f30b62 0xd5c4ec83491afa)) (q (w 0x12ac0a289050972 0x12e41ab81791afa 0xd2415e42bf920a 0x241425c835713b2) (w 0x13d44bb42bd9556 0x12e413f87f3136e 0xc666be8047120a 0x3514555839b0579))))))))) (q (q (q (q (q (q (q (q (w 0xc642d882bd8b66 0x1d9c59c8311003e 0x9fc3f9808d057e 0xd5c4ec83531afa) (w 0xafe48280470972 0x1fcc2d885b50579 0xc644ec804704fe 0x35f415f83d70622)) (q (w 0x12e41ab808d06a6 0x163c38b42bd920a 0xe6c15d42bf8e02 0xffc08a8a408577) (w 0x116c06183cb057e 0x241445f8bf708c2 0x2cac4ec43198842 0x2aac18c83910576))) (q (q (w 0x241425c827f0fe6 0x135415e8d7d008e 0x12ac4da42bb8b66 0xc6460c81448633) (w 0x9fc15d82bd08c2 0x11c48284b902f2 0xbf459040479afa 0x26f20a2c37f06c6)) (q (w 0x10041ff8b7d1792 0x11ca0bcc3ff08a6 0xaee24a8499072e 0xaf636a82890e71) (w 0xc6610082071741 0xb4c5f2433b97b2 0xcea1b1c72b1ae6 0xd8c2dd80fd05aa)))) (q (q (q (w 0xabc1148d068677 0x30f448483190192 0xa640e88d711196 0x2f9461443198676) (w 0x2fc218cc31901fa 0x1f0a19dc03903f2 0xd8e3df87bb0c4e 0x36ba1c4c21f0029)) (q (w 0xe7c6e943c9884a 0x110e0fb8536887f 0x1eba224cc490e71 0x336417443eb87d6) (w 0x13364ef80d688e7 0x13fe68582290029 0x1b4c374811b0dbd 0x1536089870a8237))) (q (q (w 0xe7401b8a630bcd 0x16243e2457d8df6 0x160604f80df0f82 0x23ca2e3c0cd0999) (w 0xdf42e38b6d0046 0x1ec456884048b8f 0x30c23289df0796 0x196c24b80fb196e)) (q (w 0xe0c31f895b123a 0xe7423380330b8e 0x8c22e3c7b50d76 0x1aec2e38349119e) (w 0x1043da84670066 0x2bdc0e585168463 0x1e4454a8b9d0aa2 0x8c423e87c50b1e))))) (q (q (q (q (w 0x8c012846508c2 0x2eb2118c98b12a2 0x105c19c8a49015e 0x11a19cca1f0722) (w 0xd8c0cb8775141a 0x22d44bd833f1192 0xde4332865f0ba6 0x119c57684970f7e)) (q (w 0x1aec1ab8461175a 0x215c3d88a1f0722 0x1ee41d387b50672 0xd8e01284648673) (w 0x35cc60d45178042 0x299c02345c78066 0x2db42e387751b6e 0x1ed426183fb0e42))) (q (q (w 0x2e40238db68b8f 0xce41898c1b0eea 0x114028877b00b2 0x11f43da85c706fa) (w 0x8428b83cb15d6 0x130c11887210066 0x1dd405c89888a2f 0x16419c83131836)) (q (w 0xdf40228051022e 0x130c11887210066 0x9423283cb0a2e 0x1c840598db4822f) (w 0x3f460d43398e06 0xce43c88a0d0eea 0x11941e5811716da 0x1c840198023004a)))) (q (q (q (w 0x145c26183fb0462 0x12ac4dc41178042 0x2f3208bc1170f76 0x45e08b87b10042) (w 0x2c8a118c0a113b5 0x28241bb852d0a16 0x142e1678acc8673 0x145e28888bd0a31)) (q (w 0x171e4d28be70621 0x2e2127c02f049d 0xd42d6462786fa 0x160c133462d83ea) (w 0x19e0338d068b07 0x196637b81070e71 0x16b22ebc3a50bad 0xa7c09e879d0f26))) (q (q (w 0x3a42e98a1503ae 0x1b6624a8665116a 0xeee152829d0775 0x9b43d4863d0e71) (w 0x18f60eb860311ea 0x1b3c3d483bb0e71 0x1b6414e871e8e0f 0x18f4383841f142a)) (q (w 0x342c05c84b88c7b 0x8ac25c46d986fa 0x162383cd0b002a 0x1a8c4614767939a) (w 0x19c2351c289084a 0x30ac19c46718fea 0x34420683d30a2a 0x321455e8b01035a)))))) (q (q (q (q (q (w 0x342c68383571982 0x25a457b479f8c4e 0xddc4868051180e 0xacc5c082b70396) (w 0x31341e98515095e 0x2c040d68b0301a2 0x330400f8c85157a 0x342c683879f06ae)) (q (w 0x1e7e6be86278c4e 0x30e23dcc6271209 0x9c01084b911e6 0xd6431388ab08c2) (w 0x13142b985ae8feb 0x248c43286a907fe 0x1ea43d586190c36 0xafc494810105ce))) (q (q (w 0x2aac1d3847d0626 0x7ec0fa810b0c7a 0xf2c3f9851b17ee 0x1642328acf0a2a) (w 0x1440108023022e 0x11c0198045009e 0x406519846706b2 0xe2c61c845911c5)) (q (w 0x28cc25581011702 0x189c00f87f50db2 0x3572080c79f06b2 0x52c0a784bf0a22) (w 0xd6408081510976 0x5d2080c7b90c4e 0x42c0e0813d0776 0x13c08b81f517ee)))) (q (q (q (w 0x30e402c81fb0066 0x12ac2828b5705da 0xd0c1ab8cc11466 0x7065878aaa82eb) (w 0x2bc4f383911216 0x277c4c38bf701fa 0x1fd42338175013e 0x4040428627003e)) (q (w 0x35f43dc83571982 0x3292080c6d90c4e 0xddc2a2417580a2 0x162c38b42ed86e6) (w 0x6b44798c2e874f 0x163415f87130e12 0x11ba15fc7170b12 0x1c3a1ddc46708c2))) (q (q (w 0xafe38b858b057e 0x1c3c2c6835d0e11 0x12121d3c717074e 0xafa22cc1eb03ee) (w 0xacc49442bf874e 0xcc60d43a78572 0x150426b44c58626 0x15ce0f5894c8a83)) (q (w 0x309a2d7c1fd15a9 0x140a26bc4d70322 0x23220c9c3470326 0x22d430a82e9058a) (w 0x195c5be42c58c46 0x186e6d488c2868f 0x3c2289cabb0a25 0x2ce2078c0bf0082))))) (q (q (q (q (w 0x10ca313cb4f081a 0x10ce54182ab034e 0x18f636481fd0f79 0x10de1848437172d) (w 0xc625d804f0061 0x336a078c12501e1 0x89c67746a9825a 0x1e7e4588b788db3)) (q (w 0x207a081c4310205 0x1ee63bf86e90b82 0xe6232cc6590f85 0x212a3fac281043e) (w 0x122415948618b6e 0x2fcc54888b18352 0xb4245ecccd095e 0x7c6858d07019e))) (q (q (w 0x232e09580f285a3 0x212a467c2811a69 0x2e043f649358b62 0x18cc0198d0b1a0e) (w 0x21440cb84310d1e 0x361c582881d1096 0x7ac2dd85b90b6a 0x1e2c045882f05f2)) (q (w 0x2e04685494d803e 0x1c4c05a880f12d3 0x17443f686cd0262 0x184c019803f006a) (w 0x22c41782590732 0x233c07d801f0f16 0x87c3c5876d129a 0x90c53582d10e6e)))) (q (q (q (w 0x2e1205ac01f045e 0x2d437a4131883e 0x2d0c1408a60816b 0x16d442886f50116) (w 0xb4439b821f0f16 0x32438980af003e 0x6f205ac0b51a0e 0xeaa168c1f9128e)) (q (w 0x2ac1f483a30742 0x10c44cd84950932 0xa041cc8da30502 0x176432d85b510a2) (w 0x3ac2f285e31102 0x1e2c41687d70116 0x12ca1d0c6f5003e 0x2ac12c81ef00de))) (q (q (w 0x174c2ee861503ae 0x2e1423b8665174e 0x2a44429819702e6 0x33c51d8713056e) (w 0x20742188d070cda 0x1e2c42882810b76 0x1bd405a8299003e 0x16d43b683a10e6e)) (q (w 0x28ac079406f9096 0x22442cf8852816b 0x1b340fc83a5080e 0xa0421880b50256) (w 0x16ec40e85b510a2 0xe8439b806f010a 0x212c37a801f0f16 0xb6a037cd870eda))))))) (q (q (q (q (q (q (w 0x33c07a8b810256 0xcc4178d0b1a0e 0x25a205ac06f0eda 0xcc4178d0701a2) (w 0x2d439b803f0fda 0x35f42dc876d00de 0xe4459587ec80df 0x125424c848b08ce)) (q (w 0x1db4461862111ea 0x1bc3e082890242 0x34e442940b58862 0x4c2d1885282e7) (w 0xa242188173174e 0x1bc3e086f50242 0x7be0458c1482e7 0x6ec1d0c5cb0be5))) (q (q (w 0x4043f68d290b4e 0x32c414382830f16 0x20b43a688c3155a 0x1bc3e081210eda) (w 0x188c49a8d0b0a0a 0x1fb20ddc0470532 0x16c442583c5067a 0x6ec33284970722)) (q (w 0x1f0437a81211a16 0x5cc428844b00de 0xcf60b98da08377 0xe821d1c5a910a5) (w 0xbd44a085a5036a 0xa0c13381550746 0x20b43a6826f050e 0x342c282844b0242)))) (q (q (q (w 0x1f040fb80470532 0x4043f6876d00de 0xa1e2398852836b 0x1db403787c103ee) (w 0x1f0409081b50736 0x24d408087ed00de 0x1c4c0578b42836b 0x218c62d84610e6e)) (q (w 0x10a4217859c8743 0x2a74245847306d6 0x48441687d70736 0x1f040fb8d0b0a0a) (w 0xe821d1c76d00de 0x23d41d187ed06ae 0x187c31085e312f6 0xcf44258aad0c32))) (q (q (w 0xa640da878b04f2 0x6ec2338d0b008e 0x1db4225817310a2 0x1bc3e086f50242) (w 0xb1c44741739a0e 0x1e2c2fb805e836b 0x1d3413782790506 0x4843b6882d0fae)) (q (w 0x75a02fc06f0f82 0x222c4ad85d517b6 0x261469786190c3e 0x2144023829900be) (w 0x341c282844b016a 0x1bd409080391a16 0x1db403787c103ea 0x17e0b986cd074a))))) (q (q (q (q (w 0x4043c58279050d 0x1fb403787c10242 0x7d437a83a500be 0x1bc3e081730d9a) (w 0x10c4038405f8eda 0x3684038c1210512 0x119c1d08046816b 0x341c038849710a2)) (q (w 0x188447a86190bc6 0x1f040908279130a 0x20f2038c76d00de 0x7643fe815b0646) (w 0x2ffc1898033044a 0x248c0388391143e 0x9e44c286191116 0x341c08083570f16))) (q (q (w 0x1bd409087ed1a16 0x1f040b986cd03ea 0x2d2038c76d00de 0x1bc3e086cd073a) (w 0x17c42580710eda 0x207202fc6f502e6 0x2d602f80718b6e 0x1f040b9c289147d)) (q (w 0xa1e0678d7c8377 0x75c39b80331702 0x146c28a8197067e 0x222c4bd83570886) (w 0x261430c861f1a0e 0x20bc05a884b0376 0x1db40fa805f103a 0x1f0437a86cd023a)))) (q (q (q (w 0x35ec0cd41bb80de 0x6cc1a6863b0bf6 0x75c1c0805d06ca 0x222c4ad85d50896) (w 0x261430c861f1a0e 0x1bc3e081f50a0a 0x1fb416d81730eda 0x1db402f881d0376)) (q (w 0x1f0437a86cd023a 0x1a8439b405d80de 0x2ffc3c58033052e 0xe440fa8d070202) (w 0x1bc3e086f500ba 0x21820b9c6cd0eda 0x207402e817318a6 0x2f14513405d80be))) (q (q (w 0x3a43fe8313015e 0xfc6e48c15001a 0x141441787d70e9a 0x18642f18d070896) (w 0x1db405a884b1186 0x1bd402f881d1b0e 0x3d2006c06f0f82 0x1cdc0968041050e)) (q (w 0x2074683805d001a 0xa5c39b400d80be 0x2ffc3c580490066 0x1fb41da810106ae) (w 0x212c0fb8d07001a 0x17c40e876d016a 0x17403787c10dea 0x17c2d9881c801b)))))) (q (q (q (q (q (w 0x1bd4006828910a2 0x36685806f0f82 0x12618b841f0805 0x117c1a484671569) (w 0x372c22d405d88ca 0x1a1c2f183490cb6 0x17602e80af01d2 0x17e34084ed0a6d)) (q (w 0x32c006882f0865 0xcc0f588f080df 0x7c6d28b110f82 0x2a1c58282b91a02) (w 0x69c042882f1212 0x1cdc6c38489001a 0x1f02037cd0b00de 0x83c42540b585ce))) (q (q (w 0x6ce140825a82e7 0x1bc0ddcd7b0f4d 0x7ac10680b4850f 0x72621281c8816b) (w 0xe0a05ac0b50019 0x17c24b420d87fa 0x17e30c865b05ce 0x3410082071729)) (q (w 0xfcc59b87a685b7 0xcf613d8d87001a 0xcfe006803315c9 0x30ba1b2c101045d) (w 0x2a1c122822f02ce 0x30f40d48b9b03c6 0x346858d071afa 0x237c13d860e845f)))) (q (q (q (w 0x1a7c1cd81728707 0x2d720b9c37d001a 0x18bc42986210b4a 0x83c5c9884b05ce) (w 0x7ac6c3800d00ae 0x872107c2b9045e 0xb3e0e28149059e 0x146c4ad8ce712a5)) (q (w 0x1f04019862f00be 0xb3c5ca82051b4a 0x342c6c3800d0a5e 0x83c0e282b903d6) (w 0x125a02fc22f02e6 0x23d416a88531a7e 0x2d41048621172a 0x340b9805f1096))) (q (q (w 0x8bc0e282b91b0e 0x2a1c122836480bf 0x341c02f87ed01a2 0x242202fc00d1a16) (w 0x342c006805f01a2 0x126202fcd7d1a0e 0x247432d84030a02 0x1c205ac5e50bc6)) (q (w 0x162c422407180be 0x5ce429800d117a 0x6a416d80d10935 0x2a2c10e4209801a) (w 0x18644ad820918a6 0xae40e282e71a0e 0x1fb468581a91162 0x212c0f58d87001a))))) (q (q (q (q (w 0x1c40dd81730f82 0x10ec32484d882e7 0xc8c456824d03ba 0x20bc0dd806f02e6) (w 0x1ff4006805f103a 0x28c40f1417380e2 0x35f42098ccd0352 0x207424e81bb850e)) (q (w 0x5cc3fe800d00be 0x32104cd0b00e2 0x1c40b987fd0376 0xd546be40719a16) (w 0x20bc4fb82091a0e 0x1ff402f881d00e2 0x10fc2cf89fe80e3 0x1fb446d86cd0dea))) (q (q (w 0x34019833f0522 0x9ec037805f103a 0x236c39b41738f16 0x272c0aa821d1946) (w 0x5cc4df88b71b4a 0x178c488888112f6 0x9ec30c861d0c3e 0x1e2c2d98851067a)) (q (w 0x212c038805f103a 0x22f43e0885300de 0x2d32038cd7d001a 0x1bc038816718d2) (w 0x346be8ccd0352 0x16dc0068d7d1162 0x1be685805f103a 0x342c6be85b71999)))) (q (q (q (w 0x12bc02f881d001a 0x32c2c0400d80de 0x1e7c035405f803e 0xefc113888280df) (w 0x22a437c407198de 0xfdc1f6855682e7 0x8262c486f88377 0x17fc15b89011aad)) (q (w 0x23cc681420f83b2 0x340a10ecb0513be 0x1912117c35906b6 0x3cc59480fb1692) (w 0x31743784245813e 0xf1c26a83d90b16 0x1bea143c6950df2 0x32148c03710b6))) (q (q (w 0x11ac3fb42cf9756 0x297424942d588d2 0x3c605280f085b7 0x2f7c16f88e10235) (w 0x3208dc53b0dd2 0x24bc14a433d9682 0x135214ac01f01f6 0x2f5a124c2490c86)) (q (w 0x15ac2b783d907ea 0x238400f85b50492 0x1352124c11b0dbe 0x1a541ec85570452) (w 0x2f84476433f8492 0x120405089ee86ab 0x1bb41ec855706aa 0xa5410a82f90d2a)))))))) (q (q (q (q (q (q (w 0x1b5400f833f0b6a 0x46c36f80fb11c2 0x1352124c2490dd2 0x46c36f824905a6) (w 0x944ef86948493 0x92459f81270186 0x462124c11b0dbe 0x9245f28119837e)) (q (w 0x1ee2124c6e901f6 0x2dcc40b881b09be 0x2443c44295903e 0x22843bf433f8de6) (w 0x27401a836c86ab 0xd963bf8b730d86 0x55c651817703b1 0x179c30085e51202))) (q (q (w 0x121c045828682ef 0x21040fc8c9686db 0x35021d0c035109e 0x156400643a38982) (w 0xf2c253854b0757 0xfd601b8a9e877f 0xcea1fec0cd1275 0x33c44b0433b873e)) (q (w 0x2fcc54482af043e 0x211a203c01f0f1a 0x2154203842f8b16 0x27ea203c5e51202) (w 0x10ba221c3230052 0x101e20388550352 0x1712217cc330e29 0x9c41e7807b0592)))) (q (q (q (w 0x97420282e704ee 0x240448e86190f86 0x35d42f285e3080e 0x554189809d0ca2) (w 0x1c540f4838f0f1a 0x9843ff842f1022 0x34406280510052 0x20c406584430e72)) (q (w 0x7ac14c80af0e9e 0x2f44423407b9736 0x2e400684af0b22 0x1ec1be802902ea) (w 0x30dc0e28ce080f7 0x1ec226849b0566 0x254c4ef8d6880f7 0x18bc04e851b0ffe))) (q (q (w 0x2134085839f10de 0x24dc44186cf0f86 0x78c021802503d6 0xae403d87ef03d2) (w 0x126c15587390566 0x986506878d1066 0x276c2a8871b1ad1 0x1bea1e7c07b010a)) (q (w 0x277c1e744079256 0x42c203809d0ffe 0x1ce415b821f0fde 0x1e34419849b0556) (w 0x1b3c0f2802502aa 0x28340b7818117b2 0x2e3a1e7c07b04c2 0x276c2dc8d690aa2))))) (q (q (q (q (w 0x21404e87ff13be 0xb4c38a80ff080e 0x9436783cf0f86 0x5bc0c081e517b2) (w 0xaac39c826102aa 0x126c03d87ef1066 0x87c506878d0566 0x296207fca59056e)) (q (w 0xda40d480ff0956 0x5be0d4849b186e 0x58c0c68baf14b1 0x6a40b780ff152e) (w 0x5be37e802102c7 0xc5c610858b1071 0x46c36f41e5866e 0xda651e86b284c3))) (q (q (w 0xda408e810b0da9 0x1e9432787a08217 0x29d42b4896686d3 0x2cac640845a879f) (w 0x242c1a8442f86b2 0x321a8c42f13fa 0xf64006442f92aa 0x89e113800c87b3)) (q (w 0x32114c2290019 0x154c00644438aaa 0x11ce255800c889b 0x32240c5470961) (w 0x154400644898a9e 0xf7e2a383de8927 0x321eac3d50019 0x8ac00643d787ae)))) (q (q (q (w 0x12762b2800c8457 0x12ba255c9df0019 0x287400644af8a8e 0x12ce433800c8963) (w 0x32276ca750019 0x2224006450195be 0x152e331800c8a77 0x322a7c67f0019)) (q (w 0x2b8c00645518ed6 0x155642b800c8aa7 0x32270c4e10019 0x139c00645578eb6) (w 0x15665a2800c89cf 0x2d2a2b2c6a50019 0x286c00645698a8e 0x15be5d2800c8ad7))) (q (q (w 0x322c0cc430019 0x2cec0064591954e 0x169662b800c8b3b 0x322e2ca170019) (w 0x248400645d19182 0x177659c800c8bab 0x322f9cc7f0019 0x32bc00645f79176)) (q (w 0x183e50c800c8bf7 0x3220ac4150019 0x2b3c006462f9936 0x198e656800c8c93) (w 0x322b3c5670019 0x23cc006466d99de 0x1a565fa800c8cff 0x35f234fc9670019)))))) (q (q (q (q (q (w 0x303400646a18a8e 0x1b366b0800c8d4b 0x3231bc5470c6d 0x151c62046cf915e) (w 0xbc6178800c8ddb 0x3237ac54716dd 0x22ac00640d781ae 0x199e333800c8e27)) (q (w 0x3238acb5b0019 0x283400646ab8d56 0x1cde5d7800c8e37 0x320ccc1990019) (w 0x2e4006474d968e 0x37e06f800c8173 0x341a3a7c5471609 0x151c685475b8a8e))) (q (q (w 0x1db649f800c8ed7 0x321eec54707b9 0x1334006427f84fe 0x151e2a389c0899b) (w 0x323c5c9870019 0x1b64006450b8a16 0x171e2e3800c8db3 0x3208bc1170019)) (q (w 0x1ad400646278c4e 0x10de21b800c8d6b 0x32038c0710019 0x6ec006479f99ca) (w 0x361e7800c8377 0x208209cc01f0271 0x85c21943cf9b3a 0x32c2fe856907b2)))) (q (q (q (w 0x2edc627889e8bfb 0x126c2fe8d031b4a 0x17f6065804d034e 0x3b23d3c04d151d) (w 0x4dc29a47b99256 0xe6c52f41378a6e 0x1f5e2dd87748f83 0x2a62097c12f1345)) (q (w 0x108452347ed8212 0x41c3eb47fd9a46 0x1f5e36d80110e3a 0x1b6c3eb87ed0efd) (w 0x2f0456c8d888faf 0x1e242ab839f03fa 0x1fb63bc87d70f06 0xa462f1895b0521))) (q (q (w 0x2c923ffc47d01ad 0x11f4537480f999a 0x1d9462d877c903b 0x121c3cc482d8b1a) (w 0x2f841a483d90702 0xc4c3f6479998b6 0x1e1403584390efa 0x137c4ad82910f32)) (q (w 0x5fc56a86190ffe 0x25f43eb89a31b12 0x7f42d9878d139e 0xdc1be85bb0eea) (w 0x1e241cf80110e3a 0xd4c62d40378b6e 0xa462398ccc80d7 0xdc3bc882d0f1d))))) (q (q (q (q (w 0xeba01bc9cf103a 0x15ac4d189d7124a 0x1fcc1dc84a5082e 0xf2c1ec83d70ef2) (w 0x316c5f083530eca 0x20742c6840b0efa 0x1e2401b86b70266 0x16ec2db85b30f1e)) (q (w 0xde3c1897d139e 0x1caa099c12104c1 0x35ca1a9c71117ca 0x4842a643af8b72) (w 0x10e461187b48873 0x1bd43ad443984c2 0x17e065805f0e36 0x943a7867f12d9))) (q (q (w 0x8c02f80cb0046 0x145c4b6454d804a 0xadc3a789db0926 0x56c3d8820f010a) (w 0x1dd42a687bb0676 0x1aec1bc839f00be 0x32c02080250046 0x1344a8875706fa)) (q (w 0x170202fc0330a5e 0xf9449e454d89be 0x1d6491839b00ea 0x139c1ec843b0965) (w 0xf6462e89ce89cf 0x1bd61ae84aa8ad7 0x14842b5c56b0815 0x19ee33d831a8eaf)))) (q (q (q (w 0x1f823b2c60d04d9 0x33ec36147999816 0x1fb613d82e48f63 0xb0e49482c30f89) (w 0x1b12295c52b0fd9 0x7ac0fa85450782 0x12f40a7814b02a2 0xf060fb882b097e)) (q (w 0x52c0a885b30945 0x163441b44a3829e 0x11f45f046c5900e 0x137c63c84c88fff) (w 0x28843f2859d104a 0x1641e085b71056 0x128c2d9801b1066 0x171441386070f06))) (q (w 0x2c74046858b0b4a 0xc2c25d86c51272 0x12fc25e830f0982 0x53c0a8814b1746) (w 0x783 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231652358),(4,589388002770738417019819339684221330645021),(5,827042477460455760500823244872),(6,74962071826278524663537778),(7,846849518089030855946956030024),(8,12215115830),(9,4464548965583463874585),(10,1917106),(11,1121499123834839191),(13,1062978719843836079),(15,1581239),(22,123157852938333),(24,69823841881953629843873951),(27,123707273224246),(35,2039994),(36,103367622153040725921095702),(42,15435874363),(44,1425454),(46,542281209391555010140188172302),(47,7084391984855558004800),(48,15436562534),(49,37782879903088132489469969),(50,123159933567072),(51,15705260215),(53,8670960626971792859293),(54,708186330525489717430808944659),(55,34155991682703462462791694),(56,72846304054465343981478002),(58,4605263154588083785193258374979610622590205986),(59,34456821090472030252523526),(61,9150517408498885935224),(62,136355885326525),(65,5030631862445306370962464950312992),(67,102258272624663),(70,1876154),(81,128655746875456),(84,123615100291544634567647238),(90,710640149700285549333606301718),(92,102816619053134),(93,981886981669904411),(94,34457706651298201522634779),(105,3772827794972758805009603550765081),(107,995415378846400626),(111,842273745968218226),(119,195611453197918226425913270294),(120,963870386487009425),(123,136904231338017),(126,105563720744993),(127,74961887160650264221007992),(128,1695927),(129,8633945479504779223065),(133,86871082803233),(139,8670956108524597166144),(140,8080394567646807072801),(141,123149664657432),(147,986394431937814670),(151,9150598470542459920441),(152,106390084357094681826557981),(153,1008911876157349921),(154,4564002723181297032928555589623839),(155,61146921975065661993044060364001869858),(156,1008906932650737808),(159,26296202859679909463449626),(161,1058470170803470504),(162,55497419007054343473973257905663180870),(175,128655343878160),(177,9150643509288452178040),(182,106394622693045905440645152),(183,1116995523670302840),(184,123158188392481),(185,1916952),(186,1035941726299537583),(187,86743637538542289527496718),(188,846820507706706249576388157522),(189,277330306866150144393750085666),(190,851283145722814619),(191,41210408780411560557331122427602919438),(197,7674741838959682371724),(199,128655343976476),(201,136355549880457),(202,1040418382992457758),(204,4685783854137226491796772124737650),(205,1342130966965354539),(207,1008911882129981473),(208,71032878224385271357874344),(209,279794095989347741577211330592),(217,11437526291493953937430),(218,170157800778030651033329265779150577483801),(219,1080966727188471920),(221,121510330515570),(222,12987016787981905428497),(223,120407261962385),(224,554653356045023658538445258774),(225,34155069282441684479819793),(227,126456119107681),(228,12618117929805699014681),(230,1080993116742566029),(231,7121285486749087408273),(233,255044967790932804961032200217),(240,792729753094307879),(242,1053968770467029063),(247,86441110935733452277014553),(249,13577348635934796931113),(253,12483428368),(260,942104),(262,100948589850123809736286222),(263,3793231542041892811781556156940302),(265,1085492866602901649),(267,15369650290),(269,55500299371676765250809424672625123375),(270,69823399092526471227719834),(272,11806479223652350337056),(273,436899197472727065),(274,12618009843414642122777),(275,100617462112370),(276,102816485367922),(277,102816619585650),(279,1695947),(280,8486470663288825233566),(282,2312442301262406305528384630046738),(285,931043344219167655751412547668),(286,4422040710329475402731867395538966),(288,117269494144196338226946082),(290,294039691734152220993784279180682342031374),(292,1008926727482908696),(293,1053965470992179231),(294,1040450275608486038),(295,66498742218954119836770449),(303,14631256189),(304,123158187483160),(305,11812429870),(307,1121499123901980838),(310,12987052816778924843040),(314,123617129618052973334986786),(319,1058466873409724530),(323,1761304),(325,9150449853955188408377),(327,1085496717980688557),(328,8855495628299160641650),(330,614090803521236674385374011439),(331,2398324453952106733582),(339,113813212414094),(341,1026923531458699423),(349,8276094665860160089353458796740640),(350,1116979573369020446),(351,1277980),(353,864793393506000955),(354,130869429999517199419834399),(355,123617277192009961460531234),(359,1058472919313989746),(360,279803768724034196522601160718),(362,117269494288334069109948482),(365,29319845722925073020043334),(368,284361177655804617240852458975203837999482091549876258),(373,1026944424931295389),(374,1085495068377850032),(375,57128054056024804384047118),(376,986406527706718322),(377,463043377573595008880301309966),(378,19647258394225192691089440),(379,542278793642921171429886263318),(385,1271282688770091462077457424766480533688680471),(386,14794739153262386675778),(394,1008893187613794337),(396,6899870500373311791134),(397,931039717331005828323848421448),(404,126458401571015),(406,59822521789457141373682874577469112358),(411,15705161806),(412,72544293992036110834294938),(413,34155954825249060334985233),(414,1017933926738837618),(415,1080963973643952151),(416,103371238160766872184209430),(417,1523813),(418,869295894763380881),(419,15938383244286520385567),(421,39881586512057762335782982190780121114),(422,1486246157188956235),(424,1026944424797200591),(425,123155906789409),(426,1008906378532282391),(431,2515308503280075497729613917339700),(433,120410617364623),(434,2676402520823317751747073096962196836840636447),(436,886437612163849164542370693178),(438,819741997291266071),(439,4746653336246737639068193475985440),(440,129207784546474),(444,1080969473349263407),(449,36572404390318332344320032),(452,1916979),(458,14508844000472858901004305),(460,16926990841650492131713038),(464,4868347794773201938262183125368849),(465,134702188298408),(467,765697708895248445),(468,71946493708433412669367604883407241247),(469,124258908258418),(470,24181431311140196295327761),(471,132506184826913),(472,594269252609454745176567570470),(473,8892344068353730928655),(476,1026944424327389329),(477,909812896971366493),(478,1080987069898670224),(479,97863179329587),(480,15369773248),(481,131957033328807),(482,12987016787981905813536),(483,1785880),(484,299612622557006382263531986969),(486,15705268379),(487,136354475245657),(488,12470512453668838203410),(490,118211795902578),(491,120410819158130),(492,120410953375858),(494,986405979695562867),(495,119860996235379),(496,846853145309220564801958363154),(501,927847086958428193),(503,1917083),(505,96722736381154319414001696),(506,100949475365900790123454481),(508,511841506800300719987525046715560516452374),(510,120408268603551),(515,195611150781955346336275677201),(516,8265006121920630620221),(517,15704965174),(522,1049459124130234482),(525,122408203798455938494070850),(529,222109000089699),(533,122105197422654854925770786),(534,12987052816778052313120),(535,1062978720179241074),(537,1026923531123024026),(539,9187514494833447780466),(540,123158188490785),(543,13577312604387052888081),(544,12987052816778589241376),(545,134155586650226),(546,136354476007638),(547,129204428857489),(548,1116979574979878942),(550,134155586912370),(553,8486430102296889712670),(556,765690009562390577),(558,463043376060961994285355622414),(561,36574286124867380379582496),(567,119857237205085),(568,123159933321309),(569,129208120270962),(576,15705333875),(578,96768432914478),(579,117659959279639),(580,134705409581170),(581,12987016787981637378080),(582,31131869222130632009891854),(585,124808731189362),(589,102816485294234),(590,136905641074802),(596,194621209395299),(597,986406529451376754),(598,15705358563),(599,15436898419),(600,1017933926604423282),(601,1117016966630621298),(604,1917114),(610,60149335686491133622616095),(614,8154429267762761384050),(615,279803768244540444497489870862),(616,9150449851754554531870),(618,1523736),(619,9150666051479267647654),(621,1040455772025577647),(624,69520134538887693346340978),(626,13208413748962376736809),(627,8338941751643963318386),(628,8080642294215360282803),(629,13282160193960348811304),(630,74962071826278524797993074),(631,117570471193471488694116358),(636,1085481321395208337),(637,95662813470735),(638,1117024664621465777),(639,15705006261),(640,8892389116448459006066),(641,1117024664621220008),(645,869297544567799922),(649,1080993118353334442),(651,581900130225930512271197724686),(655,7600878300365559554063),(656,117659958239255),(659,1058466322915647559),(660,131957302050988),(661,299610809352780439751368302624),(662,131957301805228),(664,710614156725252678529719926816),(665,1080987069696835665),(669,1058473471284658290),(670,129207784317098),(671,37222278495847171376844260680000602142),(672,1085494518957351078),(673,128655746375744),(675,102266796138550),(676,103366957998188231465033759),(677,124259646742642),(678,36574175471421784959795225),(679,124259109585010),(680,1121520566459342962),(681,1062978720179503218),(682,986407080079966322),(683,614090803705735665615608791154),(684,8338914727845095194738),(688,1292558934397468686),(689,14757953769650516557876),(690,8855495628300301713522),(691,1121520564311597170),(692,842273197621723251),(693,986406528108871734),(694,299616551934913580619228512281),(695,1117016964818419826),(697,1058448728514674737),(698,1085496717980950733),(702,255044967754003262176997064721),(703,8744783628215493673102),(704,9150602976892477169778),(705,1121524412870746278),(706,1504317188130594886),(712,1117016964482875506),(713,123159932985440),(718,71032952232058840738758770),(722,1099002568590942322),(725,7627097172625338603273428251639856),(726,71946493676246668789299004826024402958),(727,34155991687204313848086545),(735,1751936541212688390),(736,4464580488031405129753),(737,14315123789751604543522),(738,1099002566443196530),(739,8671010171516301705330),(740,1842008533760098310),(741,15089887040847405711394),(742,31435871731116696058249230),(743,3023169),(744,846779546565165170),(745,3547439),(746,842274297670320242),(747,37783101264002722077868049),(748,3449113),(749,3514649),(750,1017928976990388338),(751,222849156487367541195838472198),(752,188030850195478),(753,3383583),(756,113812004143263),(757,26599578134303431016497166),(758,14499591230488700059682),(759,14499591248083033849922),(760,129207784661167),(761,120410953048178),(762,120960977592474),(763,842274297670189170),(764,3186987),(765,8670816494190054449266),(766,118210050777247),(768,3481903),(770,11437787561850562945079),(771,963869287847886934),(772,8892398125847945208020),(773,3187015),(774,2892087),(775,986407080079573106),(778,3547447),(779,102266997989527),(781,279803768576604373966018437152),(785,3547457),(786,8412728729038447386839),(787,571996610391591634844800704626),(788,2908499),(789,14942313105852063088706),(790,8782530966338704681682979587874833),(791,986406529921523826),(792,15052993570294320398402),(793,279803768576604364068803043350),(795,1753203),(798,8633940996796946661425),(800,8670983144970466771151),(801,986394433817034909),(803,3187027),(804,8412701704137785655410),(805,711647914283884559),(807,13208413754460270772294),(808,10551929453568162258970),(810,16644784248),(812,1116998271308333089),(816,3023201),(817,1017916332539568242),(819,103366643867762),(820,118211594469399),(822,1017933376915914866),(823,3449191),(824,554661819595834264948295598105),(829,1000369195234265582234898202696),(831,1058472919582457970),(834,279805883864684250897179738129),(835,24181431311140196295327758),(836,255041945144283810672975011862),(837,8855365002463449587776),(839,14508844018487257410486286),(840,1008893188419747873),(841,14206428078128464511811598),(842,9150602974692983881842),(844,36573843403009611417452576),(845,36574286196933771651383344),(847,1099007517198532722),(848,1523827),(849,299615645498780756036223762457),(850,4766935778193287563827619626025074),(852,1013406134097363089),(853,1042382087290659613793833115686),(854,1026942225639629000),(856,1292580927314640918),(858,1058466321506164850),(863,7600923336367873310753),(864,14630912016),(866,1876186),(867,8486322008206566809616),(869,11142342363015744405542),(870,72544220132991775053922418),(871,986406526565662834),(876,8338910223695510675570),(882,8485749997727039873047),(886,102265185525790),(890,1058466323384975474),(893,10551893412126692392977),(894,16644915320),(899,1917111),(904,1008893188418838559),(905,990912328974811250),(906,571997215002210520882378014834),(909,842273747041992818),(923,1058473471284396146),(926,1121523315976560841),(934,846779546565034098),(935,842273197286178931),(937,12986944724889504055321),(938,132502896590993),(939,8080493622092751953943),(941,1785971),(942,981884780364947479),(943,8523382168583667310797),(944,9150688574425945243852),(945,16643981371),(946,11474419802734741610528),(947,93469830922286),(948,262473513614047507931055063074),(949,1917043),(950,15369388146),(951,132503365746742),(952,19647258430245742634549270),(957,1008911880251637793),(965,1058466323385000050),(971,8265105217604838694970),(972,1008923978100318286),(975,8671010163818981802098),(977,15704998013),(979,1058472368484507807),(984,1008885487341592592),(988,16624574865262352122691598),(992,34155733468823776722993184),(1003,12214255649),(1014,11806461178467179749408),(1017,1753174),(1018,54103894787536067051593742),(1019,14315123807345938333762),(1022,240186664709775253519741476889),(1023,1013430326775996573),(1031,594282251809214597388112937128),(1042,1035926881885814886),(1068,1116994966531817529),(1070,12322934001327489499206),(1071,125359158403281),(1073,990912328102273183),(1074,3383655),(1076,2629919),(1077,1040455770481967273),(1078,299601136580997818180438376462),(1080,9150621011627119288416),(1081,1117019166458298457),(1082,8265127745504016564378),(1083,1085494515534741673),(1084,16644522104),(1085,1058459725644046478),(1086,29319698112935438443741216),(1087,19647110820264355939172366),(1088,3449209),(1089,1085492866602901679),(1090,15237519564973598654478),(1091,968374535937319057),(1093,3383599),(1094,100949475365906288218857546),(1095,123314123386405014953541657),(1097,12986944725439260139551),(1098,842268247806033966),(1099,2892063),(1100,103366643802269),(1101,1040450275608510671),(1102,127243907148985244444270679),(1103,15772434607),(1105,3481959),(1106,136354475982937),(1107,1058466873409683663),(1113,1035945575932575886),(1114,3547423),(1115,1058448728514674830),(1116,11142297321521979711530),(1119,3579060207452397232153),(1121,11806425149669892284448),(1122,1053962167894270027),(1123,34456821090474779031592966),(1124,10551929453568162258958),(1125,869282149592907921),(1126,9150666030035837517881),(1128,132505849684113),(1129,8855301933380122583070),(1130,120960977592518),(1131,8265069173412978876431),(1132,4612122915974116933661),(1133,1013406134097330321),(1134,968374535870169230),(1135,11437526296992653131814),(1136,10671595665),(1137,8412710711340798976150),(1138,36574175493949131160223792),(1139,129758144102575),(1140,981897974974750798),(1141,10551974489564368805902),(1143,1044962122311065775),(1144,19647258394216945615552526),(1146,3514721),(1147,8855364983772758269967),(1148,100949106403997718168330257),(1149,3481935),(1150,3514703),(1151,24181431311148993462222862),(1152,3449143),(1153,1292586425543950368),(1154,1786042),(1155,299615645461932311582196629529),(1156,1058449279075868826),(1157,8412728729038447321295),(1158,1040449725382910154),(1159,34154552733070276633559054),(1160,3383607),(1161,36574286084320138514333728),(1162,2629943),(1163,19647073926779507122053142),(1164,2810167),(1165,127005875372078),(1166,3449175),(1167,2810143),(1169,3383639),(1171,2547999),(1172,102265050898493),(1174,26599578134329822517215302),(1176,1035947773276839975),(1177,9150593984536427307062),(1179,1026926829993599151),(1180,98967590600828),(1185,12617998514),(1186,102816283885727),(1188,1589806406616612896),(1189,986391133402873998),(1191,102816082550934),(1193,1062978718233223343),(1195,19647258394225192422604814),(1196,2398328957001978265617),(1197,3383631),(1198,29319698112943136232964110),(1199,13960339654),(1200,113811198918822),(1201,24181431293125797785845777),(1202,26599578080260235488075790),(1205,85766269542459),(1206,15705047104),(1207,1053928081825734717),(1208,19647110820264355939139598),(1209,4543799551110257259723393423638559),(1210,4612122915974116999197),(1212,14508844000472858901004302),(1213,3481969),(1215,129206173802669),(1216,131957301846188),(1217,136351858475181),(1218,11806208971939372072977),(1220,12886425664),(1222,103366643761203),(1223,1544801199621603384),(1224,113812742193233),(1225,26297162157928486757777430),(1226,1035883995227152407),(1227,87971601793169),(1228,23878683279857277890461727),(1229,13872496542762679066649),(1230,1400686012351053880),(1231,1612380482732572742),(1232,8855473096552094556231),(1233,136352328237113),(1235,990912328639144095),(1236,1085492868750647503),(1237,13872496542762075086873),(1238,1062978719844098255),(1239,13208332681418425950255),(1240,1400676665629884454),(1241,15436873824),(1242,15772434587),(1243,1035941176475836487),(1244,15772434575),(1245,36572404367797585294180384),(1247,1058448728581857422),(1250,1008906378532102201),(1251,279794095952431733781381193750),(1252,19647258430258388293386262),(1255,12483739702),(1256,1058466323049865370),(1258,1035914782559445025),(1259,103371643899028217363316815),(1260,13825949774),(1261,1035946125889749142),(1262,1013428127551529110),(1264,13577366650333239574576),(1265,1040449725315760270),(1266,1058469622188712090),(1267,13960339611),(1269,1058469622188753101),(1270,1085468127255675049),(1271,8412710711340798935190),(1272,968388282987135177),(1273,118211594494102),(1274,120410617782426),(1275,1026944424662982860),(1276,34155069282443334821085215),(1277,113813011087535),(1278,1026944424931451080),(1281,31435871654542306642878486),(1282,1693488158186733624),(1283,132506923425937),(1284,1080993118353596618),(1287,869297544030929050),(1288,123705729695889),(1289,119311374598343),(1295,1058466322915647686),(1296,8855495625552529318092),(1297,1013430326775750810),(1298,12986944727638752886809),(1302,10551929440923711389721),(1305,1058471271926030543),(1306,14765744338),(1307,26296202859679909463449614),(1308,11806479192865420607517),(1309,986391685037965471),(1313,29319698144468883111936022),(1314,1117019166056308833),(1316,29319698112917294823981070),(1317,12618009843415447429145),(1318,86871888756769),(1320,1013413832088191132),(1321,12214558774),(1322,986376289995956366),(1325,118211593429015),(1330,13577312604388730871887),(1332,122408351372412926619615298),(1335,14631223350),(1336,132506923163803),(1340,127008962691278),(1341,113810125045910),(1342,113813011087519),(1343,74961665921321318558793817),(1344,11437373169657520209951),(1345,103366643802266),(1346,3514711),(1347,1058448728716075162),(1350,1035927981598785678),(1353,990912325283471514),(1354,129205167079583),(1355,1040428282691272873),(1358,111225344855148633803726895),(1361,1067482319471370445),(1364,29319845722928921377816598),(1365,15033909344),(1366,96718234826095207838384153),(1367,837701420219359255),(1368,8670983144970063831185),(1374,120410617757883),(1375,1026924631440031901),(1376,12885647424),(1380,136351656190009),(1381,36573843362462369485094944),(1386,34155991687204313848217632),(1387,1589819052812550214),(1389,11806353092076122865689),(1392,1121523315976626377),(1395,846853145309220565352855535686),(1396,129207382007967),(1397,129207382007965),(1399,827043686533867342118183862342),(1400,1121530463204868153),(1402,571996609764109550677863374870),(1403,864795044317855900),(1404,2292152473388800892537029227970585),(1405,29319845722916825407619104),(1406,864795044317896860),(1408,129207382007995),(1409,129207784521915),(1411,6899906535768877908119),(1412,129207784669403),(1413,127008761258150),(1414,129205234262173),(1415,29319845686869884500394006),(1417,299615645461932312131952443417),(1418,864776896872423488),(1420,1589832798117167152),(1421,13577366650333038239821),(1422,98967590600819),(1423,1026942225773822109),(1426,8560329705972183711912),(1430,1121521666105204940),(1432,120406858768467),(1433,8412701699742960402574),(1435,11806479192865622130720),(1438,127004197232670),(1439,123155906691105),(1447,1040455772025569454),(1448,11806208973588706598929),(1450,131957301944492),(1455,8523413693780991590574),(1456,2398324455051618361358),(1457,1008923972597653593),(1458,1067464173972308110),(1459,8855495625552529277082),(1460,131957301805245),(1461,1040450275608436886),(1462,8486466157489234174016),(1464,16107069552),(1465,8486511180284925698087),(1467,12322888959833724805134),(1469,119859653353536),(1470,12617969311018801094687),(1472,8670996655768945770638),(1473,16643981427),(1474,12987070831177165439005),(1475,279800745413397015364444094489),(1476,1085496717980573866),(1477,12322934001327489499150),(1478,8855365002462174257199),(1479,8855495625550381531290),(1480,7600923336362504347663),(1484,986391134678106271),(1485,96768768688283),(1486,129205234262175),(1487,846779546095444138),(1489,864790096045736000),(1491,36574286124867380446691360),(1492,1040455773099507878),(1497,101716571013289),(1498,121510666354899),(1499,842269349196808334),(1500,1080977166776803345),(1501,1008893738108059706),(1502,1117012560865607769),(1505,986391685037899935),(1507,103366643679391),(1509,8486321976872633163830),(1511,963870386554134682),(1512,1058470170803527855),(1514,837736055037173815),(1515,972895731106365598),(1518,819741997962567710),(1520,990912328639144093),(1521,1008926173902381086),(1522,86871888371745),(1524,8523233530552564129959),(1525,1121523315976298665),(1526,14631026718),(1527,614090803558139179633424580776),(1528,255041945181199821217651351566),(1531,12483543070),(1532,6863017556719449718934),(1534,927820696397815889),(1535,1058466322915647630),(1537,1116994968142667834),(1538,123159933067360),(1543,596756014607177867081553363110),(1544,8375664084311025746090),(1545,1058472916629209118),(1546,10551893420373096783894),(1547,255044967790932804960025493521),(1549,26297162157928485549760526),(1550,299615645461810701747874029590),(1551,31133086873891927057096778),(1552,1035941172315086919),(1555,9150666051479267508390),(1557,8892357580805170086086),(1558,1117019159747502185),(1559,129208053096635),(1562,9150639029324163661929),(1564,1058472370632253582),(1565,8634098664021563957402),(1567,1026926830597660840),(1570,9150593984536695742522),(1571,128657894359136),(1573,8412728729038313152669),(1575,124806650757288),(1576,11437274089914821189654),(1580,123615100178952994481725446),(1581,990912328102273181),(1582,129207314825403),(1583,68915671624569631903293594),(1586,13825065019),(1589,927843788423290895),(1591,1040432681274720431),(1595,13208413754460270772262),(1597,1040437628540108969),(1598,13577312604388730609711),(1603,85771571175457),(1605,8486430115490425069607),(1606,837755296960430113),(1607,15704998003),(1608,963872585442344983),(1609,8265123235304366096417),(1610,1008905284121591904),(1612,9150620988537844391975),(1614,279803768724178321057532600345),(1616,12322780866295170981919),(1617,11437373169657520111647),(1619,15705309280),(1621,15034171488),(1624,11806425149670160719904),(1626,26296534901072137126412313),(1629,23878056036510077672480790),(1631,1058470167984726170),(1634,38219483530618670629929661365341126678),(1635,68173412163607),(1638,1080993118353318063),(1639,981871586695659553),(1640,1080993118353195051),(1641,12986944727088460570656),(1642,9150666051479267631279),(1643,8855473083357954695207),(1647,106390084321065885076029457),(1649,981870486714064929),(1652,1035951066442899487),(1653,106115422740637),(1654,13577312602188029632529),(1657,1035951070201561121),(1658,14351864157160289329175),(1662,1062978718233125037),(1665,1917146),(1666,14631305280),(1668,7084391996402779259034),(1671,108202661326189092844003375),(1673,1121523314097250473),(1674,581892876302411263828397621402),(1676,26296534923593984359268377),(1677,279803768724178326555627741209),(1679,1058442131310518414),(1681,86441406191725022686732313),(1682,23878683284360327426474001),(1683,129758144454826),(1684,279807093454708262015361998880),(1685,981863890114289680),(1687,279803768724178326555694850080),(1692,37783396393906147640672288),(1693,96722920708922994317451296),(1694,20771215915288153484462613428554760226),(1697,1053947873035296801),(1698,16107651184),(1700,16108044400),(1701,15705260156),(1702,113643491624268673533354039),(1703,16107913328),(1704,9150512907648506642489),(1706,1053962166686457949),(1708,1080963973643771961),(1709,1026919682966642856),(1711,1117005962520567865),(1713,128656686399566),(1714,128655343992862),(1715,7600896314764337471503),(1720,15704768542),(1721,123158188507169),(1722,16926990787607296603275286),(1723,11806425149670160793647),(1727,15436824678),(1728,68916852234211894783967389),(1729,119858982264886),(1732,11807033199941621514272),(1733,1080969472007086127),(1736,4868332964280764831693917704011823),(1739,1116994968679555130),(1740,837722860897443871),(1741,15772369067),(1746,1058448728514699406),(1747,117656066465881),(1749,131957100331120),(1750,96718677764131256539545629),(1751,255042247670909137507758366745),(1753,10588822942266880737311),(1756,8671005645374336917646),(1760,1400667868462891030),(1762,68174083268639),(1763,864791189852258327),(1766,2398324453952576544793),(1767,11843201539279130247199),(1768,12618117929806504124441),(1770,10551929459065653248025),(1771,96722736381093845670412320),(1772,12987070831177367224352),(1773,869297543829495962),(1775,8486322025807343861928),(1776,34154552728566677006180377),(1777,119860592877646),(1778,14631419982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264c39780851295 0x56c18b8033007e 0xe6c41281f717e2 0x87c1e5878300b2) (w 0x6c3f2859d0c0e 0x16943b682170b8a 0x12ec58e808d1442 0x12f418784c10616)) (q (w 0x5440a58ba3097e 0x20ac1e08815029e 0x12fc25d89ac8617 0xc2e18586c4861f) (w 0xc2c413858b106d 0x209c2f88b248617 0x16342c585c5100e 0x52c0a88939011a))) (q (q (w 0x12ec25e814f0982 0x53c0a58151163a 0x52c0a88b1c8947 0x24641ff44bd829e) (w 0xc5c4198a7f11be 0x1643f285b102b6 0x169400d830f0c0e 0x171440388270f06)) (q (w 0x24e4046858d0b16 0x1db410b821f0796 0xc2c2518825097a 0x2e8c25f84c10976) (w 0xf040a781510296 0x11b428e8d288037 0xe6c60f8824811b 0x29fc3f28a790692)))) (q (q (q (w 0x13a418785110c0e 0x85c40388270796 0x2c742c6858b0eda 0x7c25f84bb0b6a) (w 0x52c49c84910036 0x16e44158151029e 0x16ec40a414b8036 0x236a00dc01b0296)) (q (w 0x263c200414b810a 0x162c1d086d0829f 0x2d8c42a41518816 0xb0c4948790842f) (w 0x56c0fc83948587 0x210c3c386c91072 0x1b0c69584968617 0xe566cc871e861f))) (q (q (w 0x2921d0c1010141 0x115c5da43c1881a 0x27843308cde88af 0x12ee0ad89168947) (w 0x8bc53e81010781 0xe94251422f8742 0x7600e81cc8743 0x12e206bc3df01ad)) (q (w 0x6c18841cd89fe 0xf0600d88e28623 0x13b21efc01b13ed 0x6c0a944a38036) (w 0x12f600d8b2c82a7 0x2c7a25fc01b10bd 0x6c2ab44c18036 0x13b600d8b328993))))) (q (q (q (q (w 0xee227fc01b126d 0x6c48543b98036 0x147600d89a88a23 0x317a2abc01b0d59) (w 0x6c61f46078036 0x1ab600d89ee8cc3 0x1a92324c01b0c91 0x6c61546a58036)) (q (w 0x84e00d82128d8b 0x27f2364c01b0e29 0x6c62547158036 0xbae00d82ea8e3f) (w 0x3602155c01b0555 0x6c55f472f8036 0x1e0e00d8d5a8edb 0x303a3c8c01b1465))) (q (q (w 0x6c2bf47e58036 0x201e00d88828aff 0x171a40ac01b1701 0x6c21945c78036) (w 0x3600d800c8867 0xd42038c01b00e1 0x6c31243518036 0x6ce04881b28037)) (q (w 0x196c17281b50931 0x9fc24341b58c32 0x654398815b04b6 0x94c488858b0e66) (w 0x9e42488be308ce 0xe5c69e46258daa 0x189430c81b505ca 0x1cb438c86d504f2)))) (q (q (q (w 0x1c840f884750e46 0x6d44688724836b 0x7dc39a849117c6 0x6d639081f50d66) (w 0x1aca312c5b10e71 0x7dc39a81f511a2 0x1b5240ec72517da 0xb1c17244298852)) (q (w 0x18641708631104b 0xe4c21481f10d4e 0x125c24a832f103a 0x1c8c3968719036a) (w 0xc520dac7210cb6 0x162c3ed42e18632 0x1f2404e85e0862b 0x226c117824c8633))) (q (q (w 0x1f2a197c4bd049b 0x9fa214c7db0b1a 0x15d42d2831107ee 0x10a41fbc4730a02) (w 0x1a9e2c487da8a03 0x156c39b86050885 0x1a5c6a6857909ba 0xffc32b89230c2a)) (q (w 0x1f643e6827b083e 0x16e42d885b70f5a 0x1f4c23982ff05f6 0x1f4c28087c9062a) (w 0x1b82280c6a7062a 0x1f342d887d90862 0xe7435e46058b6e 0x126c2a282db0426)))))) (q (q (q (q (q (w 0x12cc28785090f8e 0x105425589d10c5e 0x32423384c108fe 0xf6417e82fb17c2) (w 0xb6e2c787928427 0x1c142c687cb0426 0x16c430287db12ea 0x16dc3e685b90f5a)) (q (w 0x12cc2a58a348427 0x16343e5847f87b2 0x1f6c2d88213095a 0xb8c2b987588427) (w 0x168c0aa815b0f26 0xc0417d84cb0b1e 0x1a5c2bc858b0fa6 0x194c49186231146))) (q (q (w 0x1f2420f83ff0cae 0x1f6c13d85890426 0x16dc3d687d90f9a 0xbfc17d85b90b62) (w 0x1f6a109c5010fa2 0x2c3a260c7930b1e 0xf061e08501810a 0x26ba284c4dd1409)) (q (w 0x237a2a2c30105f6 0x16cc3e6454b931a 0x15ce3d68723021e 0x328418c824d0f8d) (w 0x248c4ad82fd05f6 0x181643285450fa2 0x16343e580cf1029 0x1f3442e87db0f8e)))) (q (q (q (w 0x23f40ec80330b66 0x151433a86730ba6 0x1d6417e82fb02b6 0x2e3a317c2130faa) (w 0x16343e580cf035a 0x18bc3e884730fb6 0xe6c47f462f8426 0x20540cb87c7007e)) (q (w 0x1e4e3ea82fd171e 0x36b420b86050c31 0x1e4c064870511b2 0x1f540fb85b30f9a) (w 0x26e423987db0426 0x11cc39187ad0ae6 0x1a9c3ac83150fa6 0x18bc3ed858d0f96))) (q (q (w 0x7dc18a87d30d4e 0x84c3ea87590f5a 0x9dc0d887688c0b 0x15cc17482e704e2) (w 0x19d431185d31172 0x18bc30287d10a8a 0x7dc14c87450f9e 0x1f4c10987d50f5a)) (q (w 0x9c63538759062a 0x22e415c81970a95 0x188c2e986151aee 0xbec0ad864f0cea) (w 0x84c3ea81f70602 0x8fc34d427784f6 0x55c39b85c309ba 0x1f543a287cf02aa))))) (q (q (q (q (w 0x61403441578426 0x1af439b8b250302 0x14d41c8805b09ba 0x1844019897b0a6e) (w 0x7dc129854b03b2 0x3ec23982130faa 0x9dc3e8842f0a36 0x7cc11a41818eb2)) (q (w 0x222c480868104ae 0x17e40ab81810bfe 0x6c4217819b0a36 0x43a287cf032e) (w 0x84c3ea81f70532 0x1f4c13b87d104f6 0x1b82000c2b90eb2 0x156c2bc80a7814e))) (q (q (w 0x96c12b821f0886 0x55e480888108e6 0x1cdc26e85ab0fb5 0x2204340815702aa) (w 0x84c3ea85ff1116 0x87c05382588303 0x15dc2bd855b0886 0x29e23988811202)) (q (w 0xe4402d80690d79 0x63405386830a72 0x1cdc61384dd0326 0x7540eb81550066) (w 0x1f540fb80010302 0x1f44239827b0426 0x1f4c3ac87d904ee 0x1374053400181f6)))) (q (q (q (w 0x18740ab81550e6e 0x1f540fb800105c6 0x9dc3e8827b0426 0x63e987590fb2) (w 0x15dc29a859f0fb5 0x16e3ec82130faa 0x5540a38cd10d95 0x16c26e8737164a)) (q (w 0x187c445888112f6 0x417486190c3a 0x9ec13b87d108e6 0x7dc12982710fb2) (w 0x1f4c10987d50f5a 0x63538759062a 0x1f2c1ab83d91579 0x162c2c4858d0fa6))) (q (q (w 0x11cc3c8405b8fb6 0x15143e987d100d3 0x1f2c32988a30b16 0xbec20f858d07fe) (w 0x1f32053c7db05fe 0x1f6405381578b76 0x16e02d87c90b6a 0x16a053c5b50fb1)) (q (w 0x43ac87db0b12 0x24b420f80a680b7 0xbfc17e82fb0736 0x16c3e387c902ae) (w 0x600082130faa 0xf642c58c5d0fa5 0x421487db0b12 0x10ec12640018982))))))) (q (q (q (q (q (q (w 0x29e2398b5e80b7 0x412981750981 0x60618a87d282af 0xc642f0814b0e45) (w 0x3f41f9414b8002 0x19d41ec87ff0c46 0x163413d864f0f96 0x16cc3ed87ad0fb2)) (q (w 0x1f5418082fb0b76 0x61600085fd0426 0x340c27383d917ad 0x1f441298185095a) (w 0x1daa0c2c0010bfa 0x84c0c284af199a 0x9541f941858002 0xcc3d68573099e))) (q (q (w 0x1c8c00088b70b6a 0xbf442e86450c46 0x55417d82130faa 0x193c26587d90302) (w 0x1f3442e863f0cde 0xbf417d85fd030a 0x1f543e880010602 0x13040ab87c70426)) (q (w 0xe7c0a586bc830b 0x2a1442e837f0f9a 0x1f5417e82fb11fa 0x6140ab87c70426) (w 0xc643d387228297 0xcc1c2863f123a 0x412982fd116e 0x61426081570f8e)))) (q (q (q (w 0x52c33984cb02aa 0x1f4c3e882fb0602 0x13020a5c7db0b16 0x600082130522) (w 0x6020abc35909d9 0x60a586a70002 0x52e23982910ab1 0x1ddc3ed86b505b5)) (q (w 0x52000c1810002 0x4b40df41818456 0x119c1c883c0830b 0x64e04f86ce831b) (w 0x33f20eac4671469 0x27b462741f38a4a 0x16020f9c1f30a32 0x421442139822))) (q (q (w 0x9560198a548003 0x2432000c6a70001 0x128a138c24d097e 0x2d3a13bc30907b6) (w 0x128a16dc473113e 0x2e242d984c90612 0x11cc22683ab0746 0xb8e167853b030e)) (q (w 0x54c2d98b890991 0x11cc18483d50db2 0xb8c167853b030e 0x1d8422142fb85b6) (w 0x182420984f504ca 0xb8c17d83db0622 0x11cc21783710b8e 0xb8e16d853b059e))))) (q (q (q (q (w 0x182428183070ac9 0x50c11385670a9e 0x11cc171802b0aa6 0xb6c167853b030e) (w 0xf6c2d984a2830f 0x11cc1b883110642 0xd6c2ce42db830e 0xb8e29681470a06)) (q (w 0x19fc21783d50b6e 0x11cc16d830906e2 0x203c2ee42fb8b66 0x1044613850304ca) (w 0x16dc29682e3028e 0xdc42e3867f085e 0x11cc16d854f0612 0x154a16dc2fb0b66))) (q (q (w 0x1592171c2db0056 0x143418682fb8b6e 0x2c9217ec2db05c6 0xbfe2398149044e) (w 0x1cdc17f8be90285 0x5245fc414388e6 0x50c1e1850309ae 0x5245f7414388e6)) (q (w 0x6b40a185910d2a 0x128c192840d113e 0x11cc18885230b66 0xb6c171850d030e) (w 0xc1c17d414385fa 0x61e16d82e30a1a 0x50c2398aa30621 0x50e17e82e3030e)))) (q (q (q (w 0x37620c3c48f1469 0x23a46c842db912e 0x1b8c6ea87dc85c7 0xbf614486f885f7) (w 0x1a8217fc47d0949 0xc063b585150672 0x1a8406881ad0e9d 0x1364583876b0eb6)) (q (w 0xc84209830109e2 0x14541e983770622 0x3441ae8c5d1602 0x1dac350875b035a) (w 0x4244104301882e 0x3443a743158b76 0xc04617876a8633 0x172a180c75b0d42))) (q (q (w 0x3443ad433983e2 0x5c5c143778d42 0x8240d68289056e 0x162400f87c50ed6) (w 0x2e0a104c6a106ee 0x255c6c585b105fa 0x55400f87c5074e 0x9bc104826b035a)) (q (w 0x1a841bb876b0b12 0x1cbc0b28c2e8747 0x82413581ad0746 0x1a843b5875b04de) (w 0xae457d88208413 0x2c04586846708fa 0x1dac3ad801f0f8a 0x82435083010b12)))))) (q (q (q (q (q (w 0x1a8468a876a8413 0x8240d6835d056e 0x1a8400f876b0eb6 0x4043f8803f06ee) (w 0xee425243018b12 0x1f146e283008747 0x912180c589003e 0x362c1ef86d1073e)) (q (w 0x16dc4f2812d16e2 0x7c3e2876b0eb6 0x27c07981010fe2 0xc0439d88dd0066) (w 0x4e2122c3770b12 0x3ec10482450082 0x27c46e80f30066 0xddc2c483010e76))) (q (q (w 0x7cc4bf8b548273 0x126c484895308c2 0x4e402c835d0352 0x1a843b5875b06ee) (w 0x4e63ad86a10632 0x1f140f9c5bb1041 0x1a840d681388413 0x241c36e41398ed6)) (q (w 0x2edc24d8152848b 0x12aa180c1a91b4a 0x494443431986ae 0x6860a381a0874f) (w 0x194412e88c71945 0xeae00088b50c2a 0x1b7c35d81050e41 0x226420441058216)))) (q (q (q (w 0xd7a085c2b91042 0xd7e000846b08d2 0x8221e0c4730b21 0xf0e38b81150226) (w 0x3d408e80410d81 0x3ec67580c10f8a 0x41c10443d3920a 0xf4c104c73b0212)) (q (w 0x3c439d43c38786 0x47408387170da2 0x30c5e743d38226 0xc5439d43db84a6) (w 0xf4c3e280fb07b6 0x4540f9431584a6 0xf4c3e283150e2e 0x30c51141f384a6))) (q (q (w 0x16ec3e281130e2e 0x49a089c20907b2 0x1c5c36887c50082 0x208408a811f0242) (w 0x7cc09c82090226 0x142422140418786 0x55400a84730e6e 0x220412c825b043e)) (q (w 0xf3432441139202 0x171c5b541f39a06 0xf5420843158622 0x366a18ac5c7062a) (w 0x11cc18a83710be6 0x87c2ad8442862b 0xcc057830086e3 0x39a1e6c8c90ca2))))) (q (q (q (q (w 0x5ea1e9c259124e 0xa45c7417b847e 0x8fe0d6867f08e6 0x125a1edc4730029) (w 0x131450f43df8a66 0x56c0d94409902a 0x1fb443488c88823 0x106e000841a8827)) (q (w 0x1722001c0010005 0x418244298002 0x10ee000862a860b 0x18c2221c0010fed) (w 0x42f7444d8002 0x11ae00085be88d3 0x3162054c0010151 0x4534448f8002))) (q (q (w 0x13060008cf4897f 0x177a262c00109dd 0x403b44c98002 0x133e00085ac80ef) (w 0xc0a26bc001111d 0x400443038002 0xea600083a88013 0x18b215dc0010575)) (q (w 0x416a44d98002 0x6000807485ab 0x1c6a03ac0cb0865 0x31746a44433818a) (w 0x1c42273cd4f07b2 0x35c5da44ef81c2 0xdb6070836c81af 0x74a27ac1090ff9)))) (q (q (q (w 0x13bc4b941d38842 0xc7e18f895e89df 0xd644f180271519 0xd64276810100a2) (w 0x11c2de450380a2 0x134c3c884b88a13 0x14445989fb03d2 0x140c068802706b2)) (q (w 0x27435886508a07 0x134429f87388a1b 0x14428184ec89a3 0x6f435b44ed86b2) (w 0x1caa0dec7890efe 0x2cfa1b2c05906ca 0xe1c1948a4d05fe 0x55c02780fb008a))) (q (q (w 0x13c0228b3e8653 0x11f446a438782ae 0x11452683870652 0xc7a194c157009e) (w 0xd6423087150a22 0x13c0228329167e 0xd441c3431f82ae 0x544185431f863e)) (q (w 0x1b345b482b482a3 0xad66b88bf70a2a 0xc4c60d817f0ee9 0x257c15a83790796) (w 0x16cc2dd846507ba 0x4041ac87f30b6e 0x11401984ed00b2 0x11ec288831f0046)))))))) (q (q (q (q (q (q (q (w 0x27c40ab804f0bea 0xd642fa87150a22 0x12bc3c8876a82ff 0xd64255846104e2) (w 0x1cc40ad82d084e3 0xad638e87350d66 0x5460a8809d0815 0xb461898c1b0815)) (q (w 0x11401981510d8a 0x9c43f9831f02ae 0x119423083ed0796 0x13b402c810106b2) (w 0x544168819882a3 0xc7c0ab803309da 0x9c41ee81010fe6 0xd6423284610796))) (q (q (w 0x5460ab804f1ae2 0x174c0ec85b90369 0xc4c265867510ca 0xad40ad86c50e76) (w 0x16438e872b0e62 0x24cc56b826c8333 0x102418985b10f1a 0x6643f9851d0d8a)) (q (w 0x8c33f8791094e 0x118423383ed02a2 0x9c41ee84650796 0x114027831f02fe) (w 0x40427681570066 0xe4448141b586b2 0x2c6215ac4091192 0x1e240de83a503f2)))) (q (q (q (w 0x1640da82b50d6e 0x129c0cc851b0fe6 0x8c28a867f0f22 0x118423383ed02a2) (w 0x9c41ee84650796 0x114027831f02fe 0x40427681570066 0x147420441b586b2)) (q (w 0x6640da877f06ca 0x5443c8867f094e 0xf741e5846707da 0x9c43f9846508c2) (w 0x8c027831f02fe 0xd640ab8033008a 0x1ee2022c4ed0202 0x6343618b73006a))) (q (q (w 0x2604468869117ee 0x87c1168085029a 0xf6432081bb0d5a 0x15fc1ba856b0e26) (w 0x14545ff8c39095e 0x16408083590f22 0x31c01380af09da 0x11406680d10042)) (q (w 0x22cc6478558829b 0x344010810106b2 0x5360a684ad008a 0x11406680c706a5) (w 0x5441da8a4c82a3 0x841c580cd018e 0x1bb2063c359008a 0x54602280d1019a))))) (q (q (q (q (w 0x9c0a8867f1ac9 0x1140a680cd01a2 0x19fc25c415186b2 0xd640a680d1004e) (w 0x3446474157808a 0x7020bfc04502ae 0xf2c453864108ce 0x344057809d0a1a)) (q (w 0xe2c1c8838f0626 0x278c3f98151018e 0x5fc01385150afe 0x534022802106b2) (w 0x11406881570a8e 0xf6422f40278202 0x31e01c895c808b 0x5360fa803903ad))) (q (q (w 0x54617980af10fd 0x21020abc4c3038d 0x16c442a815707b6 0x9bc33181511b16) (w 0xfc00f87c50456 0x352a0abc7ab0172 0x71c06880290cfe 0x65c2d8871b10aa)) (q (w 0x5544bc86931b16 0x55c2fb85d5010a 0x1eac05c803f003e 0x215417e81508053) (w 0x20842db85b31b16 0x7c3e2822b0052 0xa63d580b9007e 0x54600f8dc50f89)))) (q (q (q (w 0x1eaa0abc02900b1 0x7140be417f8302 0x6a41578a870426 0x1eac115802900b2) (w 0x2a5439d402982fe 0x1eac115817f0052 0x5f61158a948053 0xcc4df84fb0171)) (q (w 0x178c0be873b01d2 0x71405782e50c32 0x6942fd871b0572 0x55a0bec01f0f8a) (w 0x26fc00a41578532 0x178c30c82e703d6 0x1c6c05780e70042 0x199c04281a70572))) (q (q (w 0x7c3e2822b04d2 0x5f400a415782ae 0xa414682931272 0x8ac14c815704de) (w 0xb5c0658d0882af 0x24e4115801f0cce 0xa64014828d0526 0x4a014c1570e76)) (q (w 0x20842d888550776 0x362c36888e11422 0xac02c82f51a4a 0x1be415b8197034e) (w 0x199c0aa82b90196 0x1cec05c80290baa 0x7c3e2822b02ae 0x3ec11589448053)))))) (q (q (q (q (q (w 0xa601481510e76 0x5464008da7182d 0x55e40086f90122 0x196c24c8047042d) (w 0x85a0bec49112b6 0x1644498ccd0b62 0x136432d84af0ed6 0x19144ad817d01be)) (q (w 0x258c5bb8085015e 0x20d439d864b0afa 0xe7402b84910ea2 0x1f1440083170986) (w 0x5fe0ab878f003e 0x256c32d87530df1 0x2f4446241819002 0x16401983491296))) (q (q (w 0x60447c8b7706fe 0x130c1ce8029095e 0x55c3c78801062e 0x33407c415782fe) (w 0x2ddc01989050303 0xe74042815702fa 0x5460a8817f1002 0x15c5fe812310f9)) (q (w 0x1c841fa86ba80af 0x7a2091c7bb0f7e 0x6ac44f84a7133e 0x1004598849482af) (w 0x1864310892311ea 0x1b400284c882fb 0x11cc2ee4005815a 0x1cec08787c482ff)))) (q (q (q (w 0x1761cd805c821f 0x25920ccc08504b9 0x7220d2c3170842 0x349a0d4c6f31342) (w 0x2d945aa41b58356 0x6d41ae80cd009a 0x22c1e941bb95d2 0x130416a41bd8502)) (q (w 0x1d4441a88f5085a 0x15b436e41c188da 0x110a0fcc7a91b2e 0x10ac48d42138c16) (w 0x133c332427183d6 0xb56213844285a3 0x2f945fb8b0d1ae1 0xb4c5fb42f38212))) (q (q (w 0xbce0848be505e6 0x49a17ec15b04ad 0x4641ec80c306c6 0x33ac384411981f6) (w 0x4641e189050b1a 0x46609c82f3022a 0xd12093c2990d41 0xf1a179c01f1306)) (q (w 0x46624881190492 0x46406080c300c9 0x376c08c8aaa8493 0x3ec12480f50046) (w 0xa645dd89968493 0xc7e08c80648617 0x82e1058447194d 0x3ec18581bf063d))))) (q (q (q (q (w 0x92438581110d86 0x9262dd8119050e 0x4642dd820b167d 0x190c602420b8492) (w 0x325412188211556 0xb6417c811905e6 0x3ec2da82f3192a 0x46465342438232)) (q (w 0x4640e78aaa85e7 0xbe639b89b2839f 0x162417c430b824e 0x73c0c881831042) (w 0x16ec08c824305e6 0x36c12389428307 0x325406282d9005e 0x36e2dd8211042a))) (q (q (w 0x13f40b5830b188d 0xb3a0b5c79b003e 0x311c0068315081a 0x5a409385b502d6) (w 0x16ec64a80db0f36 0x60c10c82150422 0x82c08c801f01f6 0x342dd8352801b)) (q (w 0x16ec59f400d8492 0x7ca006c249001a 0x12b425940db862a 0x346b94119886a) (w 0x5a60068104824f 0x79c0f481890f05 0x43e087882082d7 0x60e07d81bf190d)))) (q (q (q (w 0xa1c08881bf0d75 0x3ec00681830e06 0x44423e8a928223 0x10e2088c0fb019a) (w 0xf542074183801a 0xc74117840e8313 0x13e402c419193ba 0x79e0258058839f)) (q (w 0x1620f9c24f01b9 0x11f413f420b8eaa 0x3f435089050972 0x2412108c00d1ae6) (w 0x1f5a088c2110222 0x67c1d3858f0082 0x44413081710872 0x7ca088c00d0422))) (q (q (w 0x67e01784350e3e 0x129406e83f10771 0x120c0c880d681bb 0x35e06e82eb08fa) (w 0x67c06b87ff16f5 0x414062802f0412 0x49c08880fb01fa 0x2fb206ec287001a)) (q (w 0xa1c06b81070ffe 0x3140b4819f005e 0x49c06e811101f6 0x1b1a017c00d01fa) (w 0x17f402c820f043a 0x1f5c04280f50066 0x3ec08880f3013e 0x1efa06bc11d005e))))))) (q (q (q (q (q (q (w 0x8c14380d700be 0x284407a8379004a 0x16407d800d0196 0x16dc088802f0bfa) (w 0x5c206bc1830047 0xbc01180d711c2 0x33ac387400d801a 0x1bc408481150e66)) (q (w 0xd32011cd430972 0x1bc2001c0030c72 0x1834245402f8206 0x16e410f884304b2) (w 0x211c1408023002a 0x35e00f87870de2 0x1bc43c387f90122 0x7c01387e9005e))) (q (q (w 0x35c042860e81bb 0x9c3f4802f0ed6 0x36a06ec5b501ba 0x1dac06b8103810a) (w 0x16e4421839b06de 0x124442384450502 0x1bc400f87870046 0x37401387e9005e)) (q (w 0x1634424402f8b6a 0x962017c02f1016 0xc142b140d78c2a 0x20403f833506ce) (w 0x12545c289ab0af6 0x1a5c05580ad0932 0x184c48885db11ea 0x543b5821f04b2)))) (q (q (q (w 0x16203fc4310502 0x67402c40818406 0x2b65db80588157 0xefa06ecd1300b1) (w 0x56c687825d043e 0x47660a80588223 0x2f2093c3031485 0x22d4516829f01aa)) (q (w 0x19c45d3869d07c6 0xf2c34f855b0af2 0x118a05ec28901a6 0xa2469c80130b46) (w 0x5a6089865c81ab 0x16206bc0d70cad 0x21a41e64183879a 0x1620c8c05907e6))) (q (q (w 0xf3408e419d8602 0x67e1488058823b 0x110a0f9c3cb0bd5 0x2b02101cae70c8e) (w 0x7fc0d042098242 0x4ec0ed41ff803e 0x1974136413d827a 0x84610081a0841f)) (q (w 0x232210ac09d0ead 0x10a433542199b66 0x185c2b7421d8952 0x2c2c1928473062a) (w 0x11cc0b3807109b6 0x27418a87f280e3 0x11cc66a422f810a 0x187414f87ec8487))))) (q (q (q (q (w 0x91e298811301ce 0x125a124c1c90dbd 0xaea127c39308ea 0xa0c2e5826189ae) (w 0x12fc33d4283849e 0x1a74216826d0b42 0x25423542918cca 0x88460a82410136)) (q (w 0xa4431188b50752 0x1e74261807100b2 0x1eac29787a90e82 0x34e4089820e812b) (w 0x2543b9828b042a 0xfdc3f98c450f56 0x1e6c3d486a1120a 0xd243228b8a812b))) (q (q (w 0x359c0fb8517099e 0xe6c3a0879d01c2 0x8bc0b48440841f 0x52c3b9828b0fe6) (w 0xe6c10780590486 0x1ea43cd80950f4a 0x2563508473120a 0x12c404d81f30945)) (q (w 0x26e23980af098a 0x10ec18d83e904d9 0xe5c1c988810cb6 0x3a452485e50bc6) (w 0x9042f686790136 0xfc261828504e2 0x52e0f681f1083e 0xcac44084eb0475)))) (q (q (q (w 0x170c188861d0abe 0xb9448986770d1a 0x2bc14f809b0962 0x163c3a884730986) (w 0x15ec0bd82e48137 0xe5c44086190af2 0x3a452485e50bc6 0x7c40f6814b0136)) (q (w 0xd0c2c789990ea2 0x1c402c803f083e 0x14bc04a84c30ec6 0xfdc3f984730aea) (w 0x194204dc6a1120a 0x18742f287ed053e 0x273c0a5c27b0226 0x1fcc04d82150ec6))) (q (q (w 0x254350890507ee 0x3a04acaab0b7a 0xf2c19883670426 0x1a7c2bd844104da) (w 0x1574491888111ea 0x186430e86210ab6 0xb042618b371226 0x1c402c400f883e)) (q (w 0x1fcc6af800e80e3 0x1f8c48283f70fe2 0x1052007c7ef0f2a 0xcf41328737136a) (w 0x1b8a04dc473062a 0x26c3f9841f017a 0x1f843f789050896 0x91a05ec6a1012a)))))) (q (q (q (q (q (w 0x156411787f3083e 0x1fac05e87791aa2 0x1e543f787e1001e 0x24143508473012a) (w 0x3e4c48905004e 0x115c25140958b6e 0x2f623984791412 0x3c04d80951612)) (q (w 0x2563508473120a 0x187204dc3d702fd 0x5fe3f6817b8226 0x12941628417068d) (w 0xee40bf82c3026a 0x1dcc14581c30d72 0x4d63ca87a90f4a 0xb0c4e7827b02fd))) (q (q (w 0x52c01b417f8ec6 0x2f409a876302fe 0x26c2db84a30796 0x11cc2ac87f3042a) (w 0x3c48286a1012a 0x3e4c48905004e 0x2baa04ac0e11ae6 0x25407e813588fa)) (q (w 0x3e48280e1001e 0x25625a84b714c9 0x10b422684270575 0x264075414b849e) (w 0x5fe32487f28133 0x1620e1c00f0971 0x2bc40a41e183c2 0x71c2db882083e7)))) (q (q (q (w 0x16f2109c855041f 0x84c38b84b9026a 0x1eac05989050386 0x21404e817e8167) (w 0x21544e7827b1392 0x1eac151829f0166 0x2ce35080af120a 0x4d63b8829b07a5)) (q (w 0x10c00e818b0aa9 0x6c250849f06ba 0x129c2f8401d84fe 0x743f983170c9e) (w 0x19bc4bd8ced03f6 0x276407485e50bce 0x1be20bfc4b90202 0x55c33a88b5145a))) (q (q (w 0x192c00e87f3062e 0x1642de817f0066 0x83c4278c2d13f2 0x210442a84b913b2) (w 0x70c07081010f56 0x7648280b30d42 0x55e1e2846704fd 0x1e3c13d8cc70269)) (q (w 0x2cc00e87ab10aa 0x1352059c25f003b 0x1ea45558c4501aa 0x1e8c05786f50fe6) (w 0x2c6c20d8422826b 0x19bc4bd840306d2 0x1e742f285e7123a 0x6d20bfc7a109be))))) (q (q (q (q (w 0xcc0fd8d1f0a5a 0x35140bf80eb0df6 0x1e542c587a90b6e 0x40437a87f3136e) (w 0x62e3d180af13ca 0x17941a4891d0681 0x62c02c8c150d12 0x1fcc4db87950f42)) (q (w 0x4043d180af0dea 0xe141b080028317 0x32440c5400396ee 0x38405786f5026a) (w 0x71c3d441358f46 0xb0c42c87708317 0x27ac356847d010a 0xf640c58aab04fe))) (q (q (w 0x7405981350f46 0x2aaa0c5c1c30d42 0x83e3d481b5838e 0x39c2db817f1a89) (w 0x4044db87950b16 0x62c3f9820f1922 0x740e187a9026a 0x163c07080b30d42)) (q (w 0x168c0094101803a 0x1ea43cd84d503f2 0xda209ac4670ee6 0xc4c30c88650b6e) (w 0x6c16185550fda 0x114253813508fa 0x2cc00e81c30ab2 0x4043b987a90d42)))) (q (q (q (w 0x168c295401b815e 0x311409acd39174e 0x5fe3f987a90f36 0x117c1e580d309a9) (w 0x1932069c44b08fa 0x26dc0ae83e1091e 0x195c48888151946 0x2c400486190066)) (q (w 0xb0c38087ed0826 0x2740bf87a301a6 0x74057801b0fe6 0x1d0435080b30896) (w 0x1dcc0e187a10f52 0xb0a004c1010516 0x2414587710f16 0x4043508559095a))) (q (q (w 0x1dcc55781c30166 0x300c1fc401b8202 0xb2c0ac8881123a 0x4fc3b88d750bca) (w 0x6c3f9809d0ca2 0x1e843b9828b0012 0x70c080801d0f52 0x54a004c01d0b1e)) (q (w 0x9a4135822702c2 0x2600489888037 0x1a9200ec90709a9 0x116a058c3d913e6) (w 0x105c1e582ff0b0a 0x2ce23e8403080a 0x193431f891d07c1 0x39405b80a90006))))))))) (q (q (q (q (q (q (q (q (w 0x343f9831701c6 0x2408384d48007 0x1a0c000889c8013 0x2622000c41f0d02) (w 0xf404c40098012 0x2660238008807b 0xc1c184843d0d91 0xf640ea8b0e8153)) (q (w 0x34e1788058816f 0x36a071cbd50225 0x21404e87f30d42 0x12e423985f08203) (w 0x5660178c46827f 0x5fe0ed82a104b9 0x15640bf81551751 0x7c2cc815908e6))) (q (q (w 0x38c3d4415980b2 0x179c480860102b2 0x16460a803f0bca 0x241435085bb027e) (w 0x273c2da89d90202 0x166401740e3803e 0x9c0714101988e 0xe543cd40e3920a)) (q (w 0x8e0118818827f 0x241435080690971 0x174c30a815880d3 0x12cc1e58b7d0cae) (w 0x2740708c6b042e 0x343f9801f0fae 0x11c02c86a101c6 0xa842b041598b1e)))) (q (q (q (w 0x562076c7b901da 0x40423980690136 0x192034c01f0d42 0x384034859b199e) (w 0x11cc44f406981c6 0x1a635080690202 0x11cc04d85750621 0x384034813e8137)) (q (w 0x2062034c5bb01c6 0x7443c402f805e 0x1fc400ec0611a8a 0x38e02380690632) (w 0xd2461087c10fe1 0x11c10b82f7004e 0x213c05780690fe6 0x2bc07187f3013a))) (q (q (w 0x163c2ca8101120a 0x4fe03489b281c7 0x7c09f80e3139d 0x287c0c688a681c7) (w 0x193c0ab831313b2 0x17942f1866f0cb6 0x351443c808701ce 0x15641ec84a700c2)) (q (w 0x21e0238069003e 0x21e4024802713b1 0x1a43f9804700c2 0x27432885e5123a) (w 0x26cc48280870fe6 0x165407189cf00d2 0x872043c101003e 0xd5c45940e38282))))) (q (q (q (q (w 0x33a20acc04b0283 0x11c43c417f80d2 0xe6c0ae85cc8317 0x1fcc4ec87510006) (w 0x163c2cd8595001a 0x205405d400381ca 0x351461680030096 0x404282817f0d5e)) (q (w 0x11c034801f0fae 0x42408680af0b1e 0x12346794003810e 0x1a4070800300b2) (w 0x1f5c00687f3013a 0xa8c04380e5003e 0x18ea001c13f054a 0x6e4577857b04ea))) (q (q (w 0x2aa41b588fb0d2e 0x299432989230a72 0x276420180010736 0xd0c030841f136e) (w 0x204c3a88c2d02b2 0x424357818b1a8a 0x1fcc04e8505021a 0x11c00f87d7001a)) (q (w 0x2412000caab00d2 0xcc01f86e30282 0x4240bf815b01da 0x343f9809d00d2) (w 0x164001801f0fae 0x16542cd858f0002 0x235a025c101010e 0x2dcc07680330282)))) (q (q (q (w 0x402c804b00ca 0x16542cd858f0006 0x343f987d7013a 0x38400f8101010e) (w 0x119c15a400180d2 0x16e400040038796 0x96c11980768003 0x12e0ad803b04ba)) (q (w 0x1e52032c0271209 0x1ea43d28065048a 0x1e6c03487a1008e 0x1a600f80010ee6) (w 0x1854073804b01d5 0xe54034404b916a 0x16e400080e10f36 0x31dc40640018b76))) (q (q (w 0x1d4a034c8091022 0xdcc38940779322 0x512043c75f069e 0xe6c1e28317012a) (w 0x32fa04ac41d0832 0x241c36a40bb936a 0x14140ca87310e4a 0x1ce2070c0010e6a)) (q (w 0x19439580e1008e 0x3862dc80010d42 0x39632b86150821 0x2aac032801d13b1) (w 0x11cc05d401d8b6a 0x16e407086a1003a 0x7600f89cf0972 0x21ca05dc01f139d)))))) (q (q (q (q (q (w 0x49a070c417049a 0x45fb40ed862e 0x21e458984d48203 0xe940fd410d80c2) (w 0x4040958d45021a 0x2440b4410d803a 0xa045dc87f30932 0x7ec3c885590862)) (q (w 0x4ac482887909aa 0x7c0868c1308e6 0x16d400086a1003a 0x1fa000c4b91556) (w 0x275c371401d8122 0x384452410d9496 0x62dc800081c3 0x49e20884df0de5))) (q (q (w 0x162095c16100b1 0x78c02c413f8356 0x5160f480588283 0x1620acc1a700b1) (w 0x81402c415d82ce 0x136026805882c3 0x1620b3c1df00b1 0x14402c416983ba)) (q (w 0x14e029805880a3 0x162021c04300b1 0x80402c417f840e 0x6360e88b248317) (w 0x1620cac1d109c1 0x15a402c41a792a6 0x6e60e88b4e8357 0x1620e1c4ff00b1)))) (q (q (q (w 0x2e7c02c41d5952e 0x77e5cd805883bb 0x1620f1cbb300b1 0x239c02c41e9916e) (w 0x806477805883f3 0x162102cc1100b1 0x2ac402c420799aa 0x84e5388058841f)) (q (w 0x16210ac89f00b1 0x253c02c421d888e 0x8be44c8058844f 0x162119cbeb00b1) (w 0x2a1c02c423b9212 0x90e15580588483 0x1620dbc1b700b1 0x21dc02c42459bbe))) (q (q (w 0x97e6378058848f 0x2d7a134c7e500b1 0x258402c426b83a2 0x9d6403805884e3) (w 0x189a142c86b00b1 0x5d402c428b83a2 0x1d603a805882eb 0x162148cccd00b1)) (q (w 0x58c02c429f8d52 0x3fe07f805882c7 0x1620b7c16f00b1 0x2a0c02c407b80f6) (w 0xa963d380588547 0x162155c5fd00b1 0x74405342b585c2 0x7462f88058814f))))) (q (q (q (q (w 0x16215dcdb900b1 0x42c02c41a18342 0x6ee0dd80588217 0x1620b5c16b00b1) (w 0x7fc02c42c198f6 0xb161fe805883ff 0x16200dc01b00b1 0x343f940598422)) (q (w 0x13e0278c388423 0x7ea167c54d09a9 0x47e55584d5023e 0x40400080fb037d) (w 0x64828001023e 0x40600680fb179d 0x62dd80010175 0x2ee000800917ed))) (q (q (w 0x6a208dc1210235 0x47e41d81271232 0x2622093c0010b79 0x30c40a41a98002) (w 0x1e5c09a41bf80a6 0x26ba16cc27b0fe6 0x2444432825b14b6 0xb2c19c42e182b6)) (q (w 0x1fb417482210296 0xa9417086190cb6 0xb642ac83d9094e 0x2ec12987410f56) (w 0xd0c35081a904f6 0x2414030806513b2 0xb0c47081fa8443 0xb8430c87ed130a)))) (q (q (q (w 0x42ac83d9094e 0x2414350827b04a6 0xfa449182028597 0x1fb429589130c32) (w 0x954436420384f6 0xb0c14d829d024a 0x7ec1c983970406 0x85c0a88c2101da)) (q (w 0xa940ad82cb0fe6 0x112c110858f0ea2 0xd0c4ec8061120a 0x94c00080650d42) (w 0x3b655581a90176 0x25c1f2862907a1 0x100c1ff85790952 0x228c54286971a1e))) (q (q (w 0x25e30886131222 0x2aac076811b0351 0x16dc39a40ed90f2 0x5465b682488237) (w 0x80e0e48425131d 0x1ae426f81fd0d09 0x7f63d087a50f2a 0x1cc3d280e318ed)) (q (w 0x76412d82a1000e 0x222c0ad88b91376 0xba430c88651222 0xe442d7400784f6) (w 0x14c1078bff03f6 0x80a029c1a9120a 0x128413f4073862e 0x276403987f3058a))))))) (q (q (q (q (q (q (w 0x351426f84d500a6 0x6a413d89050d42 0x7dc00340538b6e 0x16dc0d486a11a8a) (w 0x3b4282806100a6 0x83c64340078176 0x1cc4ec4053837e 0x9ec26f84d500a6)) (q (w 0x18448281a91a8a 0x2ec003821101da 0xb3a029c0ed0b6e 0x8440308d4502b6) (w 0x3b42db8053000e 0xa003c04710f2 0x20544e884610066 0xe32880af06ae))) (q (q (w 0xc52029c87b0621 0x852030c4730516 0x186c4ec40ed88e6 0x2aac3f9841f1a8a) (w 0x1e4448241bf84f6 0x18423981a9037e 0x1c350825301da 0x8b41e041bf90f2)) (q (w 0x26c278818d0292 0x241404dc0ed08e6 0x94c00386a1037e 0x26c05e8ae8831b) (w 0x1840c6809b8286 0x40078c1301da 0x1863508253000e 0x220412b83710af1)))) (q (q (q (w 0x2f6332865d0c2a 0x3b60aa84dd0e6d 0x6a403081331555 0x184006809b0002) (w 0x400786a11826 0x1e023800704a6 0x2d9a007c51b026d 0x1aba023c35d019a)) (q (w 0x1c25c406199da 0xc8c153832e800f 0xc34018826a8137 0xe02018c32f049a) (w 0x10fc01c839f0a0e 0xcc14b4137829a 0xc8c37c873b054e 0xc61298031065e))) (q (q (w 0x1fc436888c50759 0x2fc646418d8e76 0x1e00389ce817f 0x55a0dfc0010a11) (w 0x2645fb41d991ea 0x1ea442c81fc8133 0x80e2ca81fd80ca 0x6fa04cc0010131)) (q (w 0x6ec051420f8b66 0x33414f40a38002 0x3340fe80a2819b 0x2d4210ac1bf0132) (w 0x30d431e8ced0b9e 0x16640af8d63031e 0xb120afc0650002 0x57c10a418f8252))))) (q (q (q (q (w 0x6ec0c780cd0146 0x36aa051c1bf0132 0x16cc04c80a30376 0x262051c905037e) (w 0x6a410181bf030a 0x7f40328c64819b 0x6fc04c81a9030a 0x183c058811882bf)) (q (w 0x118204fc3d9013e 0x11f40618a55004a 0x1a8c03040c38252 0x256c4bd821b09be) (w 0x18603286190c3e 0x28c030896b1961 0x6a40fe815f00aa 0x614061809f0fe6))) (q (q (w 0x6fc04c8007019a 0x7f42c7884f00ca 0x2640df81a9030a 0x15648281bf0b66) (w 0x243768c131ac9 0x11c0a140098002 0x12e402a81bf08e6 0x83c02a80090d42)) (q (w 0x11e0008d730013 0x338a02ac8e10871 0x284447080bf0b36 0x49c0d48009030a) (w 0x30c48240618176 0x6a40308009190e 0x11a030c0bb024e 0x5c2023c0610b66)))) (q (q (q (w 0x11c2d9800100aa 0x16dc004c00900c2 0x1561278260808f 0x2384000804702e1) (w 0x6d443c40478132 0x18600485b7000e 0x2403280710971 0x1c63508061000e)) (q (w 0x23840fd81f500ad 0x135443c828901aa 0x229403881a91556 0x1c0c987f300ca) (w 0x21d2003c0990d42 0x11cc2ba89b506ba 0x18435080070972 0x242db89050012))) (q (q (w 0x421c8047000f 0x16c400485b7000e 0x1e14c80018012 0x1fea004c1750001) (w 0x139c39a88cd0322 0x11e00082df0f12 0x202bcc2f0001 0x8a400040618356)) (q (w 0x1c60d6800080cb 0x204cc0d10001 0x33c000409f8192 0x2ee06580008147) (w 0x205fc2ad0001 0x31400040c98552 0x3060608000818b 0x2065c2d30001)))))) (q (q (q (q (q (w 0xacc00040cd855e 0x3461588000819f 0x66a08cc2b70001 0x8ac0004127800e) (w 0x2ae05580008253 0x20acc1590001 0x2c34000415f85ae 0x6160ca800082eb)) (q (w 0x20c7c1a70001 0x2f0c0004191957a 0x6565e380008327 0x20cdc0071775) (w 0x283c00041a783ba 0x6ae0f480008353 0x2056c0ad0001 0x317400041ad8c0e))) (q (q (w 0x6ee2e28000836b 0x20dfc5d10001 0x198400041dd8baa 0x7ee331800083d3) (w 0x13220fec2050001 0x22540004203800e 0x83e1138000840b 0x210ac22f0001)) (q (w 0x316c000421b99d6 0x89e58180008443 0x2114c71b0001 0x2a54000422b8476) (w 0x8be1208000845b 0x211dc9a70001 0x218c00042418486 0x9263b680008487)))) (q (q (q (w 0x2127cddb0001 0x1d3400041b7836e 0x9566eb800084a7 0x2130c00707f1) (w 0x2e4000426b973a 0x99e13380008173 0x200bc0170001 0x37c000426984d2)) (q (w 0x9fe333800081bf 0x2016c02d0001 0x28ec000428b851e 0xa6622e8000851f) (w 0x214dc50b0001 0x1d4000429d8d6a 0xa46148800080eb 0x214fc5830001))) (q (q (w 0x3fc000416382c6 0xa8624d800081ff 0x20b7c16f0001 0x2e64000407b80f6) (w 0xa8e1518000854f 0x2154c2ab0001 0x1ac00042ab8bd2 0x17e02f800080d7)) (q (w 0x2156c2b50001 0x10cc000419f833e 0xac615d8000855f 0xeaa0cec19d0001) (w 0x42c00042b3800e 0x60e0c180008217 0x211fc23f0001 0x139c00040298052))))) (q (q (q (q (w 0x160038004856b 0x8d2000c11d0001 0x1c025411d800e 0x12e3b38152800f) (w 0x1daa056c2a1015a 0x22fc0b9423580ae 0xcdc6b881e50736 0xade3f98d49194e)) (q (w 0x19220f0c03303c1 0xe6c05b42bb8142 0x329c19b8d710116 0x15ac15d80af02e6) (w 0x9c11a8057056a 0x23240f0825c816f 0x78630a88b5013a 0x15c01380b7056d))) (q (q (w 0x162c02086f8816f 0x2dc02b80230fae 0x99a011c0570e0e 0x1fba05bc2930256) (w 0x107c39c883f0a92 0x4ae3f981791266 0x22d420588c91ae1 0x4ac37441798cae)) (q (w 0x16e426881791ba2 0x64423083cb08ce 0x2406980250fe6 0x121407f82b90066) (w 0x19413a81df034e 0x56402b8235002a 0x4ae01183af0046 0x8e09585b10045)))) (q (q (q (w 0x4fc11484af03a1 0x8c095c7070132 0x1efa0d3c75b0047 0x4fc6814047808e) (w 0x23d41ef41d18046 0x5542638673043a 0xa4426f8141094e 0x11bc6818d4f1afe)) (q (w 0x24011824f0386 0x16f40e882a101fe 0x87612783528387 0x874087858d1925) (w 0x32ac01181d10386 0x2fc00a410f8046 0x3260648014817f 0x7fc627816103bd))) (q (q (w 0x16f44da813f0536 0x8c68181a7021e 0xcc442865a821f 0x1154228819d092e) (w 0x14020b0c39b015e 0x124c34389db089e 0x70e0ce822f0066 0xac20e8c08b078d)) (q (w 0x5840e181ff8042 0xa4440987f10736 0x10c3604161856a 0x67411582b90bae) (w 0x34140b081ff056a 0x8c004875b0b6a 0x2542454161821e 0x113c44640958fbe)))))))) (q (q (q (q (q (q (w 0x2542c687f1078a 0x23ec32d8d4f1afe 0x60c2f385e312f6 0x8c53781610fe6) (w 0x67204ac5050012 0x39c07580af0066 0x2fb404a8d0281cf 0x16d439040958046)) (q (w 0x3dc04a4161855a 0x2560118cab021e 0x18642f18cc701cd 0x3de3e2827b04aa) (w 0x18642f1875d01cd 0x16e43d9827b04aa 0x16e407b410f8efa 0x254087858d0f1e))) (q (q (w 0x2fb409f807b0046 0x1ee04a85b10046 0x1ec2dc81cf0ef5 0x125203dc13f012a) (w 0x334c0e084c105aa 0x178c47a80e7085a 0x9ec12a86190c42 0x20d43f888550f8a)) (q (w 0x3de3c787511026 0xf40a580930851 0x18842f188f501ce 0x1ecc13d82550c32) (w 0x1f7c4088749100a 0x2fb407b858d0efa 0x8c04a807b0b72 0x25401185b11956)))) (q (q (q (w 0x1ec105877a80f7 0x340c04a813f0b72 0x8c2c9407b8046 0x24e03d8023148a) (w 0x24c11482130b79 0x19c03d801f027e 0x812049c07b0046 0xa34133409583ce)) (q (w 0x2dc055816702a6 0xb9c01984588157 0x1ca43d980f781d2 0x199431188b50b1a) (w 0x2bc15c8471078a 0x8bc0df82af0052 0x4a405c801f027e 0x8c68185b1036e))) (q (q (w 0x24e03d8093034e 0x24c401858d0051 0x35cc03d81a70046 0x902011c07b003e) (w 0x1ee01182a5039a 0x1340ce40938256 0x2914033819b021f 0x24e03d80230126)) (q (w 0x5641538017041d 0x5c0878066802f 0x2ec03d80230126 0x51c12240178046) (w 0x118423e8a5115fa 0xa842dd80ad004a 0x23ec09140238232 0x56401182a280cf))))) (q (q (q (q (w 0x16ec00b4023802e 0x24e011875a80f7 0x328c159803d1aa1 0x340a01ec09d0c2a) (w 0x48e09f810f8046 0x78407386690fe5 0x137c2638675116a 0x2fb40a081551afe)) (q (w 0x7e42968307064e 0x68457b80370012 0x129c067821f01fe 0xa442dd80470926) (w 0x5c09181190046 0x19c6a840478126 0x60c51b84130bce 0x5fc11887f317da))) (q (q (w 0x2bf40a98271006e 0x16ec02381c502d2 0x67401982910926 0xa8407f8023002e) (w 0x33c15c8119043e 0x8c68180930246 0x77a011c0170b6e 0x5fc0a940478a7a)) (q (w 0x7fc011405980b2 0x24e01180bf00cf 0x1bf420581bd02e5 0x2bc06480cd043e) (w 0x35c401180670126 0x26c412e402380ce 0x1b0418b806e80cf 0x5040f580590d7e)))) (q (q (q (w 0x353c26f806702aa 0x4fc3eb82111afe 0x2745f64059843e 0x129c2dd85b700b2) (w 0xa8400480331372 0x5c0b1819d045e 0x4fc01187d70422 0x31407e400980ae)) (q (w 0x2401180170b76 0x1660bf81048013 0x340a033c009021d 0x19c03d80fd013e) (w 0x5c2d980230012 0x8e042820e8013 0x5cc10f80d70391 0x8c00a86fd03ca))) (q (q (w 0x15c00882c5025e 0xaa43f98017004e 0xa9400440238012 0x240118d028013) (w 0x8e0a887c28013 0x2202bc22f0029 0x26e2004c0170b66 0x240ce8229095e)) (q (w 0x1be04c8067827e 0x19d431188b501ed 0xc5c3d988110c9e 0x1fcc5f68d7f0b1a) (w 0x6fc15c80b9003e 0xa2411e407b8052 0x2142c687b31022 0x71414381fd0036)))))) (q (q (q (q (q (w 0xae4014807b04c6 0x3140df85b301fa 0x1bc4da84a7095e 0x2400b801f036e) (w 0x16dc03380af027e 0x1c1c0044017802e 0x9940a24017802e 0x56402b820f009a)) (q (w 0x5c05d80170012 0x5e02c81d48013 0x35c4205839902e5 0x15c0cf821f1346) (w 0x2405681a90066 0x340a00dc06102b2 0x54c14280251876 0x15c032819f0036))) (q (q (w 0x240ac8061015a 0x13616081e88037 0x3f40af801702a5 0x194067801b009a) (w 0x2402b815900c2 0x6e6e782e4802f 0x1ecc3d780630f69 0x1363de87c50d76)) (q (w 0x268c24388a5029d 0x1fcc1e582ed09ba 0x34c232846110ea 0x57c21780251a06) (w 0x54c13a816f0396 0x91c06782a1015a 0x1842dc85b702b2 0x2fc00bc009002e)))) (q (q (q (w 0xddc00b4057827e 0x67c1f7801680b3 0x11a031c0590012 0x77a023c00908e6) (w 0x54a033c01700ae 0x91c0338081039a 0x1640048063008e 0x1d6a00bc01700ae)) (q (w 0x63c2de852d13ca 0x50406781c5004a 0x12040d5813f003e 0x2400b815d040e) (w 0x57424081ab0042 0x11e0048017040e 0x81c02384730e0d 0x1502023c009002e))) (q (q (w 0x9a4040825f03fa 0x11c0ae81590282 0x1aca00bc009002e 0x1cac39987290742) (w 0x11e39a873b11a6 0x12a02bc37700c1 0xdea02cc09503ce 0x161c50984bd099a)) (q (w 0x37427b81e30912 0x57c12485290466 0xef400c8025019e 0x46402885b30086) (w 0x2b82030c009015a 0x62420783110926 0xc42031c4bd0012 0x18c26983210aa2))))) (q (q (q (q (w 0x18e00484cd06f6 0x121c3cc84070f61 0x102c0bc8d7116fa 0x1fcc10f81910796) (w 0x5040aa80631a06 0x18416e8afd0396 0x10c0128019077a 0x5c2da85b300a2)) (q (w 0xcc0678119033e 0x15c0048159015a 0x15c0cf80be8033 0x12a021c0190012) (w 0x57c10a404b8042 0x186010809a80a3 0x121c587810b09dd 0x279c01680470722))) (q (q (w 0x12c02880610132 0x5c2da85b300b2 0x2bc0048057033e 0x2522028c0430032) (w 0x6340268497059a 0x26401680470696 0x2bc0f5818b0a66 0x31415f804b03be)) (q (w 0x67c00b85b50b66 0x14402180190012 0x92c0b0401980ae 0x5c2da85b30032) (w 0x7340048057033e 0x16c40048057033e 0x6b457e4019802e 0xb600f822f0456)))) (q (w 0xb4240829f0401 0x2ac11480b70282 0x574133828d02d6 0x8400c8009002e) (w 0x5c133828d02d6 0x1d4004801902ba 0x13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,708172730073229160141054795798),(1,5801351044659167882822575827714079),(2,26127463994133958685521289706493861065037524942863),(3,1072090532207275337998464704534),(4,46),(5,827042477460455760500823244872),(6,1761313),(7,61149295034321960945753504327458455586),(8,12215115830),(9,4464548965583463874585),(10,1917106),(13,215421214094086426219935694879),(14,4746383458970722491789617708376089),(15,1581239),(17,6937198172229487595758117332713527),(19,1794255),(20,12281938034),(23,128657894416490),(24,5050891984594816096064794473660463),(27,123707273224246),(30,4828500659719883984879414827332607612526264351),(32,68173412179993),(34,990912328974418034),(36,103367622153040725921095702),(39,1058472370632253599),(41,8670924591577368240270),(42,1010265462141132823406800273433),(45,1121523315909517519),(46,542281209981927381692559122446),(47,864778549227036736),(50,12148170866),(52,886440030384621486984829550630),(53,1058466873409642653),(54,708186330525489717430808944659),(56,1925291),(57,299612925378793142670347132953),(59,871572356873622988256996229145),(62,136355885326525),(63,4746383458970722347661785047441430),(65,5030631862445306370962464950312992),(67,8523382168583600185458),(70,2535581007247682051848164851703840),(75,28409287425890310251487321304264585782441577734191),(77,1121523315238363278),(79,14698127515),(81,14698143899),(83,71032915266509249379713071),(84,9187519000632232583282),(88,581901340000777810079151997042),(89,56831271701751985495269591423446990870),(90,710640149700285549333606301718),(92,12281856078),(93,1302683),(94,874053976508912225204654497830),(96,10671595675),(97,123709756268701),(98,1286299),(99,240186966941230172021448769553),(101,12953559197),(104,12617924762),(106,309521583406453126157295681561),(109,127008022642802),(111,100615649935474),(112,1117015866782564441),(113,513468638280433670),(114,103669853607938883508887577),(118,1058472913676345383),(119,195611453197918226425913270294),(120,963870386487009425),(126,105563720744993),(128,100066229698593),(129,127008022347799),(130,105563720646689),(134,6937153599133337321810194516820023),(136,7261870192064704909931283600498710),(137,127247965455200005283831830),(139,8670956108524597166144),(140,11946770586),(141,123705662242846),(142,282280554353289553171869614098),(143,4868347819558616503353922579521583),(147,163834346438699),(148,12282388594),(152,106390084357094681826557981),(153,1008911876157349921),(154,2535600811265664009480567834206240),(155,7464753769368126177029977337618449),(156,1761395),(158,166029410197518),(161,1058472921126355058),(166,11142189240628413808657),(169,12081004712),(171,7139990078500473355283763900833824),(182,106394622693045905440645152),(184,123158188392481),(185,1916952),(186,15772123293),(187,86743637538542289527496718),(189,97024819964834275916177430),(190,794823699591872109683300106262),(192,120407194779790),(194,8486331036854419079215),(195,8265127749902600339612),(201,120409141100703),(202,12617777311),(204,1396198901304148006),(209,279794095989347741577211330592),(210,255044967754003262176997089294),(217,11437526309087280939033),(218,15772377298),(220,1040455772025569327),(221,134155586691186),(227,126456119107681),(228,12618117929805699014681),(230,1917109),(232,119850458669079),(233,31133418915283602346598425),(236,8701735617981651977927702249857056),(238,101167352037490),(247,86441110935733452277014553),(249,1058466322848006171),(253,124257230577778),(257,3320567071050024763398),(260,864744460876259353),(262,100948589850123809736286222),(264,704545),(267,1117015867252506713),(268,26296202859673312393682958),(269,12953313437),(272,120960977551517),(273,436899197472727065),(274,12618009843414642122777),(275,15772434634),(278,15772041375),(285,120960977617055),(287,131957167808626),(289,120960977551519),(294,127008090284239),(297,103366375194738),(304,62480652685583583982843168605641965590),(309,15772123295),(310,12987052816778924843040),(315,74962071826273027373998194),(319,12617965682),(321,3925101312742167678799194081404364583195639833),(323,1761304),(325,132506923581613),(327,120409141166239),(330,614090803521236674385374011439),(331,2398324453952106733582),(332,53801368229771473083162638),(334,129207314604146),(339,120408470012063),(341,13892845727),(343,100616723734642),(346,131955824672880),(350,1116979573369020446),(351,1277980),(355,123617277192009961460531234),(360,7159938197743712403565036066562062),(365,10588994101595125514272),(368,1022603459960624828984276213807),(369,39881383673102818053794562020083351599),(375,57128054056024804384047118),(378,19647258394225192691089440),(379,542278793642921171429886263318),(381,86446092236693942233718810),(382,11437445227251558137903),(391,106393737249296278226206736),(392,14228750536),(394,1058472920454709362),(406,59822521789457141373682874577469112358),(407,1121523315238363340),(411,15705161806),(413,34155954825249060334985233),(414,1017933926738837618),(415,1080963973643952151),(425,123155906789409),(426,1008906378532282391),(431,2515308503280075556285756197109812),(438,100059249369111),(444,1080969473349263407),(449,36572404390318332344320032),(452,1916979),(460,16926990841650492131713038),(465,8302025743848803926161),(472,594269252609454745176567570470),(473,8892344068353730928655),(482,12987016787981905813536),(483,1785880),(484,299612622557006382263531986969),(487,136354475245657),(489,16926990841650492131721238),(492,120410953375858),(501,927847086958428193),(517,15704965174),(520,93696215596118192817561625),(522,1049459124130234482),(532,224852409729030),(535,1062978720179241074),(539,9187514494833447780466),(540,123158188490785),(548,1116979574979878942),(553,8486430102296889712670),(564,1769969634775760968),(567,119857237205085),(568,123159933321309),(569,129208120270962),(575,1117016967100424306),(579,117659959279639),(581,12987016787981637378080),(585,124808731189362),(590,136905641074802),(597,986406529451376754),(598,15705358563),(600,1017933926604423282),(601,1117016966630621298),(605,255035295166715121084143968278),(626,13208413748962376736809),(628,8080642294215360282803),(634,29319661219454987001913369),(649,1080993118353334442),(655,7600878300365559554063),(656,117659958239255),(659,1058466322915647559),(673,128655746375744),(678,36574175471421784959795225),(679,124259109585010),(683,121510599155912),(693,986406528108871734),(718,71032952232058840738758770),(722,1099002568590942322),(736,4464580488031405129753),(737,14315123789751604543522),(739,1058472920589369458),(741,15089887040847405711394),(745,3547439),(748,3449113),(749,3514649),(753,3383583),(761,120410953048178),(764,3186987),(768,3481903),(775,986407080079573106),(778,3547447),(781,279803768576604373966018437152),(785,3547457),(786,132501755330590),(793,279803768576604364068803043350),(795,1753203),(804,986406526230118514),(808,10551929453568162258970),(810,16644784248),(812,1116998271308333089),(822,1017933376915914866),(823,3449191),(837,8855365002463449587776),(839,14508844018487257410486286),(841,14206428078128464511811598),(844,36573843403009611417452576),(853,1042382087290659613793833115686),(864,14630912016),(867,8486322008206566809616),(882,8485749997727039873047),(894,16644915320),(899,1917111),(926,1121523315976560841),(937,12986944724889504055321),(942,981884780364947479),(946,11474419802734741610528),(951,132503365746742),(972,1008923978100318286),(975,8671010163818981802098),(1003,12214255649),(1017,1753174),(1018,54103894787536067051593742),(1034,1058466322848104590),(1042,8296297847301297351307029624668192),(1074,3383655),(1080,9150621011627119288416),(1088,3449209),(1093,3383599),(1106,136354475982937),(1114,3547423),(1121,11806425149669892284448),(1124,10551929453568162258958),(1125,869282149592907921),(1131,8265069173412978876431),(1136,10671595665),(1138,36574175493949131160223792),(1141,10551974489564368805902),(1144,19647258394216945615552526),(1146,3514721),(1147,8855364983772758269967),(1148,100949106403997718168330257),(1150,3514703),(1152,3449143),(1155,299615645461932311582196629529),(1159,34154552733070276633559054),(1160,3383607),(1161,36574286084320138514333728),(1162,2629943),(1163,19647073926779507122053142),(1166,3449175),(1167,2810143),(1169,3383639),(1176,1035947773276839975),(1196,2398328957001978265617),(1197,3383631),(1202,26599578080260235488075790),(1206,15705047104),(1207,1053928081825734717),(1208,19647110820264355939139598),(1210,4612122915974116999197),(1213,3481969),(1226,1035883995227152407),(1229,13872496542762679066649),(1230,1400686012351053880),(1233,136352328237113),(1239,13208332681418425950255),(1241,15436873824),(1244,15772434575),(1250,1008906378532102201),(1251,279794095952431733781381193750),(1252,19647258430258388293386262),(1258,1035914782559445025),(1261,1035946125889749142),(1264,13577366650333239574576),(1274,120410617782426),(1281,31435871654542306642878486),(1283,132506923425937),(1288,123705729695889),(1298,12986944727638752886809),(1307,26296202859679909463449614),(1308,11806479192865420607517),(1313,29319698144468883111936022),(1321,12214558774),(1335,14631223350),(1341,113810125045910),(1344,11437373169657520209951),(1346,3514711),(1358,111225344855148633803726895),(1366,96718234826095207838384153),(1380,136351656190009),(1381,36573843362462369485094944),(1386,34155991687204313848217632),(1389,11806353092076122865689),(1400,1121530463204868153),(1402,571996609764109550677863374870),(1404,2292152473388800892537029227970585),(1418,864776896872423488),(1438,127004197232670),(1456,2398324455051618361358),(1462,8486466157489234174016),(1465,8486511180284925698087),(1469,119859653353536),(1475,279800745413397015364444094489),(1476,1085496717980573866),(1477,12322934001327489499150),(1478,8855365002462174257199),(1480,7600923336362504347663),(1491,36574286124867380446691360),(1502,1117012560865607769),(1509,8486321976872633163830),(1511,963870386554134682),(1518,819741997962567710),(1521,1008926173902381086),(1526,14631026718),(1528,255041945181199821217651351566),(1534,927820696397815889),(1545,1058472916629209118),(1546,10551893420373096783894),(1550,299615645461810701747874029590),(1552,1035941172315086919),(1558,1117019159747502185),(1576,11437274089914821189654),(1598,13577312604388730609711),(1605,8486430115490425069607),(1612,9150620988537844391975),(1614,279803768724178321057532600345),(1619,15705309280),(1621,15034171488),(1624,11806425149670160719904),(1626,26296534901072137126412313),(1629,23878056036510077672480790),(1634,38219483530618670629929661365341126678),(1643,8855473083357954695207),(1665,1917146),(1666,14631305280),(1676,26296534923593984359268377),(1677,279803768724178326555627741209),(1681,86441406191725022686732313),(1687,279803768724178326555694850080),(1692,37783396393906147640672288),(1693,96722920708922994317451296),(1700,16108044400),(1703,16107913328),(1706,1053962166686457949),(1708,1080963973643771961),(1720,15704768542),(1721,123158188507169),(1722,16926990787607296603275286),(1723,11806425149670160793647),(1727,15436824678),(1729,119858982264886),(1732,11807033199941621514272),(1750,96718677764131256539545629),(1751,255042247670909137507758366745),(1760,1400667868462891030),(1763,864791189852258327),(1766,2398324453952576544793),(1772,12987070831177367224352),(1776,34154552728566677006180377),(1777,119860592877646),(1778,14631419982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546919 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5e3c782fd1081 0xe441d983b7061d 0x4442024019871a 0x1a2c27a86de8043) (w 0x170c2fc8126805b 0x1094140899c8087 0x4e431b40478366 0x6618980188097)) (q (w 0xd2423382210dfd 0x19145c583c508ee 0xa0c412404d8cca 0x14602a81ed03e2) (w 0x12202bc6190cb6 0x20a2024cc15123e 0x16625a84b718fa 0x290a030c35b044d))) (q (q (w 0x1b7c6e3868b0842 0x18e1fd87b516da 0x19e15382ef01a1 0x29ea02fc05f0f7d) (w 0x36b4369406f814a 0x34ec13c86f90de6 0xae40cb819280eb 0x188c2e98cb103ae)) (q (w 0x322c62886e280f7 0x1b445fe80c68103 0x82049c2170fe2 0x24c4104021862e) (w 0x1be00f806e8127 0x3aa04ac0a10629 0x195c45a803d0a3e 0x6e40aa83130806)))) (q (q (q (w 0x242398c130f3e 0x3ba01ec7f30096 0x1ebc3dd808b02b6 0x378204cc7210eea) (w 0x1b7a04ec1ef1916 0xfc04040998132 0x18644b889110a3e 0x37a050c8c303ee)) (q (w 0x30540748085015e 0xfc02580b90012 0x2ae02580b90012 0x1bcc3fd83c91075) (w 0x4a401f8299109a 0x2b6004804b0172 0xb63da802d0f5d 0xbec03689750405))) (q (q (w 0x1b8c3cc87f10446 0x235c2f185d90e8e 0x186430e803b007e 0x1fcc0fb88c312e2) (w 0x178c02b406d890e 0x213c3c488c912e2 0x1fac37988290e96 0x1fcc03688f71036)) (q (w 0x3c217406d890e 0x65c0d8823912f6 0x1a3c47885e70276 0x12c01f8c151976) (w 0x3e00481f70986 0x2de37182790ef1 0x1b405b800f1ab1 0x1fcc6098009005a))))) (q (q (q (q (w 0x35cc0258095090e 0x1792007c5710b62 0x1ebc3e180010226 0x60258c130eea) (w 0x35cc00788a50079 0x3e0258095090e 0x7dc42681130f11 0xfc60a89710bca)) (q (w 0x230a016c04b0012 0x1fac3bc87ef02f6 0x304c0048001005a 0x171c1d140018096) (w 0x27c23e806b0962 0x11cc07d80fd020a 0x2016c04b0286 0x16cc4d1802d0b6e))) (q (q (w 0x2543f98487001e 0x1343c740018096 0x243c372893116e6 0x3e4618623007e) (w 0x3c371809d0ef1 0x28446186190bc6 0x1cac0ab8bec801f 0x188447a800f0e4a)) (q (w 0x2400080991186 0x3e02582b51ae6 0x2c54682809f0089 0x1ebc36f8c9d08ce) (w 0x2439087b50eea 0x55a01ec04b056a 0x178c4988b730cb6 0x12c0048c151976)))) (q (q (q (w 0xf6402e89c4809b 0x1d7413c8a5280bb 0x12c026805d078e 0xad4004803f03ee) (w 0xf45ee80b70096 0x3e6b98001001e 0x196c0d785cb00a9 0x56c2f18cc50d26)) (q (w 0x23ac13e82730116 0x1f145c887bb0132 0x1ed43ba87af0dbe 0x35cc39087430f6e) (w 0x208c0288840807b 0x3bc5b9815b0dde 0x196c30c803f12e2 0x1e3a026cc150bc6))) (q (q (w 0x1e043bf86db00a2 0x186432d813d009a 0x30542f385e30c02 0x1b4a026c03f12e2) (w 0x192420b809f12ea 0x1ba437c83c70c1e 0x146042804b0116 0x1e3c2b5858d0eb9)) (q (w 0x24026804b00a2 0x19f44cd832c80a3 0xb9416385a30cd6 0x7c433a869d0c32) (w 0x96c6e680071222 0x322c3f387f10116 0x1d1c3f086e30ef2 0x141402580510fc6)))))) (q (q (q (q (q (w 0x15a028c52f0012 0x17648b825b1222 0x87c17084a70679 0x24445f6825707b2) (w 0x1cb438c804b00ae 0x1ae004815b0e76 0x188447a842900a9 0x224047806b05d2)) (q (w 0x1cc439d815b00ba 0x1b54392872b0e3a 0x2402887190e5a 0x1442d88ac880a3) (w 0x401e8d73001e 0x16a4512400f8012 0x1fc4003801b0cca 0x1b8c3bc8c8b0fce))) (q (q (w 0x24025804d0fc2 0x1cec0ad805c8037 0x1c94395871d0e62 0x6c38c872d0daa) (w 0x84377401b8012 0x2474480800904f2 0x74c3c240218cde 0x1794010877f0db6)) (q (w 0x2dc5ee8009182a 0x3c3f984870036 0x40048d73007a 0x1a4c0d78042801f) (w 0xdb4139815b198a 0x2e443dd809904fa 0x1d0c3db87750dbe 0x1bfa00dc0090e42)))) (q (q (q (w 0xde3c780371472 0xdc07785b719ad 0x305405085e30c32 0x1e3c2b58d82806f) (w 0xdc1b68521007b 0x2e3201bc04b0012 0x1de46458dcd0b6e 0x6c00480370dc6)) (q (w 0xde2828001001e 0x2448b81f70235 0x121c0588bec8087 0x1cc40ad8043010a) (w 0x12c01b86d50e3a 0x4007801b0012 0x16cc56440378a0a 0x1414000801b006e))) (q (q (w 0x394011401b801e 0x47a011c6df0f76 0xc5c5018c1d0b6e 0x268c32c802313aa) (w 0x1f5c1f584870b66 0x3c00d800d0422 0x54a000c0090002 0x59412885131712)) (q (w 0x7ec0ee827f00e2 0x3e02584730376 0x12c2c6829d0f65 0x6e000804b0052) (w 0x1c2c369870d00ad 0xba415c8253018a 0x178c30c8a3905ca 0x2ac2f38601027a))))) (q (q (q (q (w 0x2402580b9007e 0x76c0cb82ae806f 0x5240a3815505ba 0x12c0c281dd04fe) (w 0x9bc01b40438012 0x2ac2f386010086 0x12c05c8029007e 0x188201bc00f0012)) (q (w 0x244618bed03b2 0x71c39c404d8096 0x2e402687350b62 0x136395800f0096) (w 0x186c06a86250e69 0x2402580b90842 0x144026872680a3 0x1cac36a804b0052))) (q (q (w 0xabc0cb82f4809b 0xae439a82dd03ee 0x16c40a4814702aa 0xaf40c281dd04fe) (w 0x6c01b804d04de 0x3c004804b1ae6 0x16cc05640378002 0x10c13788c3056a)) (q (w 0x179c2f186010c32 0x2e4004803f0156 0xa745f640438096 0x3c00d80430096) (w 0x10e00080370b6e 0x23f406f80850165 0x180c06283c7123a 0x1bcc0fb81d70bfe)))) (q (q (q (w 0x2405c803f020e 0xabc0cb821101f6 0x188c6bb404d8096 0x15ec472869d0b4e) (w 0xaf422481f709be 0x275418b804d0e6a 0x3f42d986590036 0xdc2db80430422)) (q (w 0x405c8029001e 0x25b4000c04b0012 0x6e1c489c6801f 0x540b9821f16c1) (w 0x2419b803f0816 0x35c2007c00f0002 0x4383800f0002 0x12c2d8823e8003))) (q (q (w 0xde1ec81b4801f 0x87c0cc40439a0a 0x136051833d0c92 0x10e4b6804b0085) (w 0x290c23983130371 0x10846e3800900c6 0x1a2c36f80430fe6 0x1463da804b0b62)) (q (w 0x3d410481170f65 0x14407d84390182 0x1b7c3da80010096 0x10e4078817080a3) (w 0x146028896c80ab 0x1a5c12d80ed0af5 0x89432b89230c2a 0x10842398af50626))))))) (q (q (q (q (q (q (w 0x1f0c011896d00af 0x1fcc6e380511346 0x2402587b50086 0x16cc021c7750dbe) (w 0x17c05d80f480a3 0x56c26f83b1025a 0x2401b81430f76 0x8a02fc7bf0096)) (q (w 0x2402f87f3047e 0x1dd43d780010096 0x16dc02887c30086 0x2011c96d0086) (w 0x12c0118129045a 0x1ef42c580288087 0x8e011804b0086 0x24c41e3891714dd))) (q (q (w 0x7dc00680850053 0x46401982ee8087 0x14600480f901a2 0xf1c6558d1b14dd) (w 0x26e202fc0c108e2 0x3e44ed80510926 0x8c15a81f7001a 0x12c000800f0012)) (q (w 0x8c004804300be 0x401b800f056a 0x12c01b8de50096 0x10e025823e801f) (w 0x10844e38bcb1485 0x187403a40638736 0x1abc0d181250042 0x1b6c377833b02b6)))) (q (q (q (w 0x863f9800900c6 0x122a02ec27900b9 0x1fcc1cd8021041a 0x7dc03d86650c8a) (w 0x1dfa010c00901f6 0x87c01086e9170e 0x1fcc00481f700a2 0x3cc07d81810066)) (q (w 0x17442740218146 0x20a43a5833f19ae 0x843c4881b0de6 0x2405280f301f6) (w 0x405187f30046 0x4840be8aac8043 0x1de43cc87eb0122 0x10c01087e10dc6))) (q (q (w 0x1fcc01180090146 0xa2010c001001e 0x8c099800903ee 0x2fc44ca40299956) (w 0xcc1aa839b14de 0x7dc014808501f2 0x353c01180010012 0x1f843cc82e28053)) (q (w 0xa402f8d4e8087 0x1fcc010823f0086 0x8c000804b001e 0x21c4355400f8012) (w 0x1dfc5b98817103e 0x16f2010c04b0012 0x2bc4697400f801e 0xc442338557093a))))) (q (q (q (q (w 0x2a4022841513ea 0x2405183d90956 0xc3a014c00d0096 0x25ec47a88e1026e) (w 0x3554237888b12b6 0x34bc30c861f0c42 0x10e1cd800d1186 0x1b9a028c27914dd)) (q (w 0x14437c86f1011a 0x3400480290086 0x3c653804b056a 0x3c19b80010046) (w 0x64c06c80f48053 0x27d40158025030e 0x28c1ec84ab008a 0x401484371a06))) (q (q (w 0x6a012c04b001e 0x1ba43bf80298122 0x1e1c4f0878e8057 0x186c32f827912f6) (w 0xe6c0fb84210ea6 0x3524653833702e6 0x8c007800100aa 0x9601287f30012)) (q (w 0x2c1a482431a05 0xf9c19984690c6a 0x122c56a846706d6 0xfec1cd8d2f153a) (w 0x23d430c895b03ee 0x187c4bd80590c42 0x6a005c00d1186 0x1ba43bf80438206)))) (q (q (q (w 0x116004800d0096 0x2c37180430ef1 0x8c00084c3008a 0x944d1800f0012) (w 0x10e02582b5001a 0x44026815b0015 0x12b40108d030106 0x186430e89110086)) (q (w 0x12c00682b51186 0x3c00480230002 0x1de2005c0251346 0xac30d86e30052) (w 0x1fcc02a88a51a92 0x3c01289a30016 0x2e01180010012 0xae44e4400f8b62))) (q (q (w 0x214116826b043e 0x86025800d062a 0x1254012c8e108e1 0x184c0fa88f50d82) (w 0xa6006825b122e 0x2b2c11b84e306bd 0xae48983830026 0x10e4ed849301a1)) (q (w 0x219400b84e50239 0xb24332865b0c2a 0x30423782bf092a 0x12c00484a70086) (w 0x1d4441a8011001a 0x940b640178572 0xac00b80bd092a 0xf3c01480850112)))))) (q (q (q (q (q (w 0x3442a88351026 0x24c46bf80110096 0x2e9a00bc3c70012 0x2ef469c80130b46) (w 0xf1c00b858d1022 0x4401b8021001a 0x12c01b8cab0096 0x17cc15c81928027)) (q (w 0x36c10f80851392 0x3402580151a06 0x5e2f98192801b 0x268c009800d0021) (w 0x360008023001e 0x169400b807d0475 0x540e68d0309d2 0x4c00684ad002f))) (q (q (w 0x268c01180010096 0xd74113400d801e 0x962009c04b08e6 0x9dc2ce40219b82) (w 0x19b4032815309e6 0x12c239828b0026 0x1be409a86f6804b 0xf2c542810c8057)) (q (w 0x12c412c84b30c26 0x64c147850f043e 0x5f417b8adb0572 0xae051802b0122) (w 0x205c2088317012d 0x2437487e1103e 0x4cc01540438096 0x268c011804b0086)))) (q (q (q (w 0x9428288a50fe6 0x4005800f001a 0x3543c7402b8896 0x1f5c36d877f0f1a) (w 0x22943f980230056 0x378a015c00f001a 0x2a142018c21062e 0xf1c048825b0c26)) (q (w 0x268c00489311afe 0x3401288a50fe6 0x44015800b001e 0x494049400b8002) (w 0x1fc1a481950e2e 0x346441a82f70572 0x5cc10f80d50122 0x229400a8ca70dfa))) (q (q (w 0x8c3f980a30012 0x340058055001e 0x340c00080110002 0xe4033400b8016) (w 0x20412d821f0d8e 0x36051800904b2 0x1b8c377833b0d5d 0x32d2007c33f0122)) (q (w 0x353c49883c703ee 0xae2d9800a804b 0x3c6c489150019 0x44d1802306f2) (w 0x1fcc0518a110012 0xac009804b006e 0x2f3a006c0010016 0x16dc006400f825a))))) (q (q (q (q (w 0x1634616400d8016 0x23c0718069098e 0x24c46bf89170112 0x7dc461861910ca) (w 0x240a18505056a 0x8c14385b70096 0x3401589a30016 0x16dc01280088027)) (q (w 0x340a180130fe6 0x3600580230096 0x1ca009c0a30201 0x16343ef881109be) (w 0x8440208d4f1afe 0x2a012c9a3078e 0x4c0a180250b6e 0x2c000804b001a))) (q (q (w 0x3600080110056 0x65c36886010299 0x9640c9858b0c22 0x346404882b912de) (w 0x8c1c4833702e6 0x1fcc01589a30202 0x34051800f0186 0x102c00580090002)) (q (w 0x21400d400f801a 0xa1c2b582b50c92 0x404011804b001e 0x40518009001a) (w 0x340a005c00b0b6e 0x8b2005c00b001a 0x4383804b0252 0x2d400140018016)))) (q (q (q (w 0x88c21087b3022e 0x1c8436f87750f6a 0xdf405c84870fe6 0x1532001c04b0002) (w 0x1efc3dd87c302b6 0x340a005c6df0eea 0x3aa006c001004e 0x1ecc3e2808b05b6)) (q (w 0x1c8436f87750f6a 0x8e1688dd8801f 0x1ba437586d70dce 0x16c0048031052e) (w 0xcc025832f010e 0x9612684170136 0x1df43bf80230f1d 0x24012873f0f02))) (q (q (w 0x21c02d837d0172 0x26c019804b065e 0x1caa011c24d082e 0x1b5438e8be315f2) (w 0x105c00781f70046 0x93415a80870066 0x2402d832f0136 0x12c000837d0172)) (q (w 0x2400d8d48801f 0x9c000401b82e6 0xcc2a780528047 0x7dc4e38297043e) (w 0x9e44ac8d4f0d82 0x961e3804b0012 0x1b6c3be82230efd 0x50c39e8003004a)))))))) (q (q (q (q (q (q (w 0x121c3f98c1308e6 0xdf405c800f0046 0x8c681804b0002 0x8c68240038b62) (w 0x7dc4988dcc801f 0x965378009078e 0xae025837d0172 0xc63ae81d114a5)) (q (w 0xad400080230055 0x2fb4001800f0096 0x12ec398402b8046 0x7dc01286d50e3a) (w 0xe600484871a9e 0xdf405c800f0056 0x8c001804b0002 0x29c00640038b62))) (q (q (w 0x12c1be80b90012 0x45c0f9402b8002 0x17943d987bd0ca2 0x1dd4089858d0b16) (w 0x1fcc025837d0172 0xc3e189a30056 0x2e43ba808b0f8a 0x1b7c025800106fa)) (q (w 0x45c40a402b8e42 0x163405787b30083 0x1eec0ad896d1aea 0x1dd43e2808b0056) (w 0x268c00487210dbe 0x41be80b90006 0x11cc030402b8096 0x8c681804b0002)))) (q (q (q (w 0x256450386c0808b 0x8c01282b50012 0xc022802b1346 0x12c000837d0172) (w 0x2e41b6856a804b 0x2e4012803106fa 0x96025800106fa 0x94256847f1a05)) (q (w 0x960258003008a 0x220448e842504c1 0x17940bb8c9903da 0x232451b821912e2) (w 0x26bc03c80e28063 0x19d41c68313080a 0xedc019803b0cae 0x1b0401880071aea))) (q (q (w 0x2e41e38d7f1262 0x244ac804b06fa 0x1df4111876e8077 0x8c01c803b0db6) (w 0x121c3f980450a0a 0x2e400189a3004a 0xac025800106fa 0x329c47a80768047)) (q (w 0x842db86130626 0x109410f80331502 0x1bf40b980150062 0xdf405c80090036) (w 0x121c011840b0096 0xac4d180250fe6 0xdf405c8003008a 0x2fb2001c04b0002))))) (q (q (q (q (w 0x4001801b804e 0x1f1401685428007 0x2a010c0031ae6 0x84400480210b6e) (w 0x12c000837d0172 0x2e0018d730b66 0xc0838027078d 0x2fb2010c00b0002)) (q (w 0x2a140e48d710a4e 0x2cf44ea84110c26 0x2c01086d50e76 0x4142d98659076a) (w 0xc1088d730fae 0x41be80b90012 0x28c02040038096 0x2e3e28b7b0096))) (q (q (w 0x9e40d1821f0459 0x246a783c71262 0xdf405c8011008a 0x400180270096) (w 0x42d8800b0043 0x3a005c00d0006 0x2ec53d40218042 0x19542188029010a)) (q (w 0xf1c49885b71366 0x268c0018009006e 0xdf405c80450016 0x84000800f0096) (w 0x40228003009e 0xdf405c80030022 0x2e006804b0002 0xc00580fb0555)))) (q (q (q (w 0x18cc40f40018002 0x1bca001c7ef109a 0x2e37186e90c66 0xc4c02b88d712c9) (w 0x304c0048af50502 0x1dfa006c04b08e6 0x343bc87890c66 0x121c45280030016)) (q (w 0x16e404a85bb0fe6 0x12c00485b51826 0x2001c001003e 0x12c01b400b8b6a) (w 0x195414080ee801b 0x2404589311bca 0xc005800d078e 0x1caa006c001003e))) (q (q (w 0x1c943988739120e 0xad4001800d0daa 0x2c02580010b72 0x400f804b007a) (w 0x1e140d2877e801b 0x3e28f87790db6 0x196c13685a11335 0x210440b883f1102)) (q (w 0x348c6d785e50bc6 0x1684332826c8043 0x1f843f88047000e 0x8464587e70fde) (w 0x1ba2010c0090096 0x1b8c37b86ef0092 0x400f80090042 0x1cac07282248043)))))) (q (q (q (q (q (w 0x1b5422987310e72 0x1c72010c0090042 0x2c4528021001e 0x2400687f3090e) (w 0x16ec0018001003e 0x16ec00040038002 0x543fa8172801b 0x102c004803f0dfa)) (q (w 0x400f800b0006 0xc6b88003066e 0x12c2dc823e8007 0x184c2ed8004801f) (w 0x9641e9807f0bca 0x20d43a881130732 0x162c140821f0116 0x540b98ca70b2e))) (q (q (w 0x384007802f0dfa 0x42da85bb0986 0x3c6b8804b0006 0x7c007840b0002) (w 0x1c34e40058002 0xa04218808b0af6 0x35fc32a83c709be 0x2c00489b3004e)) (q (w 0xc2dc82b5000a 0xa00ac04b0002 0x646a74021804e 0x137c2018033006a) (w 0x170432b86650432 0xf1c49880070502 0x240108d7f0caa 0x1fcc00280030096)))) (q (q (q (w 0x2294000801f090e 0x42dd800b002a 0x1df2002c0030036 0x1e3c001858d004e) (w 0xe000801f000a 0x1a62002c00f0001 0x32ac26f82810862 0x35fc32a83c708e2)) (q (w 0x86c01b85b91a9e 0x2c00280010096 0xd7417b40078006 0x1fcc00180a30122) (w 0x3e0058007114a 0x100c35780851195 0x196c4ad892311f2 0x1bbc36983170262))) (q (q (w 0x3c37186f90dee 0x1fcc002821b0012 0x2c00388a50002 0x10a007c0030146) (w 0x3c374881f0502 0x22943f980050a0a 0x1bc225800b000e 0x1c00180010146)) (q (w 0x32ac3b28410801f 0x35fc32a83c708e2 0x1400387f3001e 0x4001821b0012) (w 0x1fc38b40078016 0x5cc65386fd106a 0xc10d80db010a 0xbc2c5800b0096))))) (q (q (q (w 0x1c5a007c001000e 0x208437e8835003a 0xbc2c587f302e6 0x5c00784ac802b) (w 0x7c0058007002a 0x402580030436 0xc00880010b76 0x5d2001c001003e)) (q (w 0xc1a980010196 0x329c0848172800f 0x16ec00180071ae2 0x4541e340078002) (w 0x16d42dc82bf052a 0x4c10d82110012 0x400f8003000e 0x4a002c00d000a))) (q (w 0x1c0018001003e 0x51a06 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  intro h55 h59 h61 h69 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546919 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4123 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1211,(R (R Z2193 u47 47) u59 59),Z3540⟩,⟨Z472,Z1404,Z2364,Z3826⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),Z2697,Z3945⟩,⟨(R u82 Z997 82),(R (R Z1982 u47 47) u55 55),(R u128 Z3114 128),Z4042⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4140 u126 126),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1241,Z2230,Z3618⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R u61 Z1465 61),(R u128 Z2477 128),Z3866⟩,⟨Z796,Z1780,Z2768,Z3966⟩,⟨Z1053,Z2025,(R u61 Z3183 61),Z4059⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4157 u126 126),(R u69 Z328 69),(R u69 Z328 69)⟩,Z1311,Z2270,Z3684⟩,⟨Z647,Z1504,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u128 Z2903 128),Z3985⟩,⟨(R u82 Z1107 82),Z2057,Z3318,Z4076⟩⟩,⟨⟨Z400,Z1370,(R (R Z2326 u111 111) u125 125),Z3762⟩,⟨Z724,Z1617,Z2653,(R Z3926 u76 76)⟩,⟨Z948,(R u34 Z1906 34),Z2989,Z4025⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),Z3449,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4127,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1215,Z2200,Z3560⟩,⟨Z515,Z1413,(R Z2378 u126 126),Z3831⟩,⟨Z784,(R u98 Z1736 98),Z2732,Z3951⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),(R u63 (R u61 Z3125 61) 63),Z4046⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4145,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1268,Z2236,Z3633⟩,⟨Z586,Z1479,Z2513,Z3874⟩,⟨Z807,(R (R Z1796 u67 67) u97 97),(R Z2801 u126 126),Z3971⟩,⟨Z1064,Z2040,(R u61 Z3187 61),Z4063⟩⟩,⟨⟨⟨Z335,(R Z4161 u126 126),Z335,Z335⟩,(R u82 Z1323 82),(R Z2275 u76 76),Z3703⟩,⟨Z654,Z1514,(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨(R u82 Z907 82),Z1852,(R u61 Z2919 61),Z3997⟩,⟨(R u82 Z1119 82),Z2063,Z3327,Z4081⟩⟩,⟨⟨Z404,(R (R Z1390 u95 95) u123 123),Z2330,Z3773⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2665,(R Z3931 u76 76)⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1917 34),Z3001,Z4029⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3465,Z4109⟩⟩⟩,⟨⟨⟨⟨Z146,Z4131,Z146,Z146⟩,Z1222,(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z522,Z1427,Z2435,Z3848⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z3957⟩,⟨(R u82 Z1011 82),Z2011,(R u63 (R u61 Z3135 61) 63),Z4050⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4149,(R u69 Z276 69),(R u69 Z276 69)⟩,(R (R Z1286 u73 73) u81 81),Z2242,Z3641⟩,⟨Z619,(R (R Z1496 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3896⟩,⟨Z817,(R u34 Z1811 34),Z2878,Z3975⟩,⟨(R u18 Z1081 18),Z2044,(R u128 (R u127 Z3295 127) 128),Z4068⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4165,(R u69 Z342 69),(R u69 Z342 69)⟩,(R u82 Z1332 82),(R u61 Z2286 61),Z3719⟩,⟨(R u69 Z664 69),Z1528,Z2630,(R Z3917 u126 126)⟩,⟨(R u82 Z914 82),Z1881,Z2958,(R Z4015 u126 126)⟩,⟨Z1129,Z2089,Z3337,Z4091⟩⟩,⟨⟨(R u1 Z417 1),Z1395,Z2339,Z3789⟩,⟨(R Z772 u111 111),(R u128 Z1648 128),Z2679,(R Z3935 u76 76)⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1937 98),Z3071,(R Z4033 u126 126)⟩,⟨Z1187,(R u98 Z2152 98),Z3493,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4136,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1228,Z2224,Z3614⟩,⟨Z529,Z1447,(R (R Z2460 u47 47) u64 64),Z3860⟩,⟨Z792,Z1769,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨Z1038,Z2017,(R u63 (R u61 Z3139 61) 63),Z4055⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,(R u18 Z1299 18),Z2254,Z3665⟩,⟨Z631,Z1500,(R u34 (R u18 Z2561 18) 34),Z3902⟩,⟨(R Z829 u76 76),(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64),Z3979⟩,⟨(R u18 Z1089 18),Z2052,(R u128 (R u127 Z3299 127) 128),Z4072⟩⟩,⟨⟨Z361,(R (R Z1364 u31 31) u59 59),Z2309,Z3756⟩,⟨Z713,Z1538,(R (R Z2645 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨Z926,(R u69 Z1893 69),(R (R Z2964 u123 123) u125 125),Z4020⟩,⟨(R (R Z1154 u31 31) u55 55),Z2102,Z3434,Z4099⟩⟩,⟨⟨(R u1 Z424 1),Z1400,Z2356,Z3794⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1653 u95 95),Z2690,(R (R Z3939 u76 76) u126 126)⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64),Z4038⟩,⟨Z1192,(R u98 Z2161 98),Z3517,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4124,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1212,(R (R Z2195 u47 47) u59 59),Z3542⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1406,Z2368,Z3828⟩,⟨Z781,(R u34 Z1723 34),Z2699,Z3946⟩,⟨(R u82 Z998 82),(R (R Z1983 u47 47) u55 55),(R u128 Z3115 128),Z4043⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4141,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1260,Z2231,Z3619⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R u61 Z1466 61),(R u128 Z2481 128),Z3868⟩,⟨Z797,Z1789,Z2782,Z3967⟩,⟨(R u69 Z1057 69),Z2028,(R u61 Z3184 61),Z4060⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4158,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u82 Z1316 82),(R Z2271 u76 76),Z3686⟩,⟨Z648,Z1510,Z2594,Z3909⟩,⟨(R u18 Z896 18),(R u98 Z1839 98),(R u128 Z2905 128),Z3987⟩,⟨(R u82 Z1109 82),Z2058,Z3321,Z4077⟩⟩,⟨⟨Z401,Z1375,(R Z2327 u125 125),Z3763⟩,⟨Z725,(R (R Z1628 u31 31) u64 64),Z2655,(R Z3928 u76 76)⟩,⟨Z950,(R u34 Z1910 34),Z2990,Z4026⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3460,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4128,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1216,Z2205,Z3564⟩,⟨Z518,Z1421,(R Z2379 u126 126),Z3832⟩,⟨Z785,(R u98 Z1737 98),Z2733,Z3952⟩,⟨(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),(R u63 (R u61 Z3126 61) 63),Z4047⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4146,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1274,Z2239,Z3635⟩,⟨Z588,Z1481,Z2525,Z3875⟩,⟨Z811,Z1799,(R Z2804 u126 126),Z3972⟩,⟨(R u69 Z1065 69),Z2041,Z3195,(R Z4064 u126 126)⟩⟩,⟨⟨⟨Z336,Z4162,Z336,Z336⟩,(R u82 Z1325 82),Z2276,Z3704⟩,⟨(R u69 Z658 69),Z1515,(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨(R u82 Z909 82),Z1866,Z2932,Z4009⟩,⟨(R u82 Z1120 82),Z2064,Z3328,Z4083⟩⟩,⟨⟨Z405,(R (R Z1392 u95 95) u123 123),Z2331,Z3774⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1632 u64 64),Z2670,(R Z3932 u76 76)⟩,⟨(R Z965 u81 81),(R u34 Z1922 34),(R Z3013 u126 126),Z4030⟩,⟨Z1182,(R u98 Z2145 98),Z3467,Z4110⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4132 u126 126),Z159,Z159⟩,Z1224,(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z524,Z1429,(R (R Z2456 u47 47) u64 64),Z3849⟩,⟨Z789,Z1746,(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨(R u82 Z1012 82),Z2013,(R u63 (R u61 Z3136 61) 63),Z4051⟩⟩,⟨⟨⟨Z300,Z4150,Z300,Z300⟩,(R u18 Z1290 18),Z2243,Z3642⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3897⟩,⟨Z818,(R u34 Z1813 34),(R (R Z2880 u55 55) u64 64),Z3976⟩,⟨(R u18 Z1082 18),Z2045,(R u128 (R u127 Z3296 127) 128),Z4069⟩⟩,⟨⟨⟨Z346,(R Z4166 u126 126),Z346,Z346⟩,Z1341,(R u61 Z2295 61),Z3721⟩,⟨Z677,Z1529,Z2636,(R Z3918 u76 76)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1886,(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨Z1135,Z2091,Z3339,Z4093⟩⟩,⟨⟨(R u1 Z420 1),Z1397,Z2341,Z3791⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1650 128),Z2680,(R Z3936 u76 76)⟩,⟨Z970,(R u98 Z1942 98),Z3085,Z4034⟩,⟨Z1189,(R u98 Z2154 98),Z3495,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4137,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1231,Z2226,Z3615⟩,⟨Z530,(R u61 Z1454 61),(R Z2461 u64 64),Z3861⟩,⟨Z793,Z1770,Z2753,Z3963⟩,⟨(R Z1048 u5 5),Z2019,(R u63 (R u61 Z3140 61) 63),Z4056⟩⟩,⟨⟨⟨Z317,Z4154,Z317,Z317⟩,(R u18 Z1303 18),Z2255,Z3670⟩,⟨Z634,Z1501,(R u98 (R u82 Z2577 82) 98),Z3903⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R u128 Z2899 128),(R Z3980 u126 126)⟩,⟨(R u18 Z1094 18),Z2053,(R u128 (R u127 Z3300 127) 128),Z4073⟩⟩,⟨⟨Z362,(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨Z718,Z1540,(R (R Z2646 u119 119) u123 123),(R Z3923 u76 76)⟩,⟨Z935,(R u69 Z1894 69),Z2965,Z4022⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3437,(R Z4101 u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z1401,Z2357,Z3799⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2693,Z3940⟩,⟨(R u18 Z983 18),Z1955,(R (R Z3096 u59 59) u64 64),Z4039⟩,⟨Z1200,Z2170,Z3525,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4125,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1213,(R (R Z2196 u47 47) u59 59),Z3543⟩,⟨Z512,Z1407,Z2370,Z3829⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2700,Z3947⟩,⟨(R u82 Z999 82),(R (R Z1984 u47 47) u55 55),(R u128 Z3116 128),Z4044⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4142,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1262,Z2233,Z3620⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u61 Z1467 61),(R Z2483 u111 111),Z3872⟩,⟨Z805,(R (R Z1794 u67 67) u97 97),Z2783,Z3969⟩,⟨Z1058,Z2031,(R u61 Z3185 61),Z4061⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4159,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u82 Z1319 82),(R Z2272 u76 76),Z3688⟩,⟨(R u69 Z652 69),Z1512,(R (R Z2615 u55 55) u59 59),Z3911⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R Z2908 u119 119),Z3989⟩,⟨(R u82 Z1113 82),Z2061,Z3324,(R Z4078 u126 126)⟩⟩,⟨⟨Z402,Z1381,(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨Z726,(R (R Z1629 u31 31) u64 64),Z2656,(R Z3929 u76 76)⟩,⟨Z952,(R u34 Z1912 34),Z2994,Z4027⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3463,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4129,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,Z2211,Z3572⟩,⟨Z519,Z1424,(R Z2380 u126 126),Z3842⟩,⟨Z786,(R u98 Z1739 98),Z2736,Z3953⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u61 Z3127 61) 63),Z4048⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4147,(R u69 Z244 69),(R u69 Z244 69)⟩,(R (R Z1282 u73 73) u81 81),Z2240,Z3637⟩,⟨Z590,Z1490,(R (R Z2537 u81 81) u97 97),Z3881⟩,⟨Z812,(R u34 Z1802 34),(R Z2805 u126 126),Z3973⟩,⟨(R u69 Z1069 69),Z2042,Z3197,Z4065⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4163,(R u69 Z340 69),(R u69 Z340 69)⟩,(R u82 Z1329 82),(R u61 Z2282 61),Z3706⟩,⟨(R u69 Z659 69),Z1516,Z2623,Z3915⟩,⟨(R u82 Z910 82),(R Z1877 u5 5),Z2946,Z4011⟩,⟨(R u82 Z1121 82),Z2068,Z3333,Z4085⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),Z2332,Z3784⟩,⟨(R (R Z750 u31 31) u47 47),(R u128 Z1645 128),Z2671,(R Z3933 u76 76)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1932 98),(R Z3016 u126 126),Z4031⟩,⟨Z1184,(R u98 Z2148 98),Z3488,Z4111⟩⟩⟩,⟨⟨⟨⟨Z186,Z4134,Z186,Z186⟩,Z1225,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z525,(R Z1444 u76 76),(R (R Z2458 u47 47) u64 64),Z3854⟩,⟨Z790,Z1751,(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z1021,Z2014,(R u63 (R u61 Z3137 61) 63),Z4053⟩⟩,⟨⟨⟨Z308,(R Z4151 u126 126),Z308,Z308⟩,(R u18 Z1293 18),Z2250,Z3644⟩,⟨Z622,(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨Z819,(R u34 Z1815 34),(R (R Z2881 u55 55) u64 64),Z3977⟩,⟨(R u18 Z1083 18),Z2046,(R u128 (R u127 Z3297 127) 128),Z4070⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z4167 u126 126),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1349,(R u61 Z2296 61),Z3722⟩,⟨Z681,Z1532,(R (R Z2641 u119 119) u123 123),(R Z3919 u76 76)⟩,⟨Z917,(R u69 Z1887 69),(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R (R Z1151 u31 31) u55 55),Z2093,Z3395,Z4095⟩⟩,⟨⟨(R u1 Z421 1),Z1398,Z2343,Z3792⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 Z1651 128),Z2681,(R Z3937 u76 76)⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R (R Z3092 u59 59) u64 64),Z4035⟩,⟨Z1190,(R u98 Z2157 98),Z3496,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4138,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1234,Z2228,Z3616⟩,⟨Z531,(R u61 Z1456 61),(R u128 Z2473 128),Z3864⟩,⟨Z794,Z1777,Z2755,Z3964⟩,⟨Z1051,Z2020,(R u61 Z3149 61),Z4057⟩⟩,⟨⟨⟨Z318,Z4155,Z318,Z318⟩,(R u18 Z1305 18),Z2257,Z3680⟩,⟨(R Z643 u5 5),Z1502,(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R u128 Z2900 128),Z3981⟩,⟨(R u18 Z1095 18),Z2055,(R u128 (R Z3316 u126 126) 128),Z4074⟩⟩,⟨⟨Z377,(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3760⟩,⟨Z719,(R Z1552 u126 126),Z2647,(R Z3924 u76 76)⟩,⟨Z937,(R u69 Z1898 69),Z2977,Z4023⟩,⟨Z1161,(R (R Z2114 u73 73) u97 97),Z3439,Z4103⟩⟩,⟨⟨Z460,Z1402,Z2359,Z3800⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2695,Z3943⟩,⟨(R u18 Z985 18),Z1958,(R u128 Z3108 128),Z4040⟩,⟨Z1202,Z2179,Z3536,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4126,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1214,Z2198,Z3559⟩,⟨Z513,Z1411,(R Z2376 u126 126),Z3830⟩,⟨Z783,(R u98 Z1735 98),Z2710,Z3949⟩,⟨(R u82 Z1000 82),Z1991,(R Z3121 u123 123),Z4045⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4144,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1265,Z2235,Z3632⟩,⟨Z572,Z1478,Z2488,Z3873⟩,⟨Z806,(R (R Z1795 u67 67) u97 97),(R Z2800 u126 126),Z3970⟩,⟨(R u69 Z1063 69),Z2039,(R u61 Z3186 61),Z4062⟩⟩,⟨⟨⟨Z334,Z4160,Z334,Z334⟩,(R u82 Z1322 82),(R Z2274 u76 76),Z3697⟩,⟨(R u69 Z653 69),Z1513,(R (R Z2616 u55 55) u59 59),Z3912⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2912,Z3993⟩,⟨(R u82 Z1115 82),Z2062,Z3325,Z4079⟩⟩,⟨⟨Z403,(R (R Z1389 u95 95) u123 123),Z2329,Z3765⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2664,(R Z3930 u76 76)⟩,⟨Z961,(R u34 Z1916 34),Z2995,Z4028⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3464,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z520,Z1425,(R Z2381 u126 126),Z3847⟩,⟨Z787,(R u98 Z1740 98),Z2745,Z3956⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R u63 (R u61 Z3128 61) 63),(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4148,(R u69 Z275 69),(R u69 Z275 69)⟩,(R (R Z1285 u73 73) u81 81),Z2241,Z3639⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),(R Z3895 u76 76)⟩,⟨Z813,(R u34 Z1810 34),Z2859,Z3974⟩,⟨(R u18 Z1077 18),Z2043,(R Z3203 u64 64),Z4067⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4164 u126 126),(R u69 Z341 69),(R u69 Z341 69)⟩,(R u82 Z1331 82),(R u61 Z2284 61),Z3716⟩,⟨Z660,Z1527,Z2624,Z3916⟩,⟨(R u82 Z912 82),Z1880,Z2947,Z4013⟩,⟨Z1126,Z2076,Z3335,Z4087⟩⟩,⟨⟨(R u1 Z414 1),Z1394,Z2333,Z3787⟩,⟨Z751,(R u128 Z1647 128),Z2673,(R Z3934 u76 76)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1936 98),(R Z3017 u126 126),Z4032⟩,⟨Z1186,(R u98 Z2151 98),Z3489,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4135,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1227,Z2223,Z3613⟩,⟨Z528,(R Z1446 u76 76),(R (R Z2459 u47 47) u64 64),Z3858⟩,⟨Z791,Z1763,(R Z2751 u125 125),(R Z3960 u126 126)⟩,⟨Z1023,Z2016,(R u63 (R u61 Z3138 61) 63),Z4054⟩⟩,⟨⟨⟨Z309,(R Z4152 u126 126),Z309,Z309⟩,(R u18 Z1297 18),Z2252,Z3661⟩,⟨Z630,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨(R Z826 u76 76),(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64),Z3978⟩,⟨(R u18 Z1087 18),Z2047,(R u128 (R u127 Z3298 127) 128),Z4071⟩⟩,⟨⟨Z353,(R (R Z1363 u31 31) u59 59),Z2307,Z3724⟩,⟨Z707,Z1534,(R (R Z2642 u119 119) u123 123),(R Z3920 u76 76)⟩,⟨Z922,Z1892,(R (R Z2961 u123 123) u125 125),Z4019⟩,⟨(R (R Z1153 u31 31) u55 55),Z2096,Z3397,Z4097⟩⟩,⟨⟨(R u1 Z423 1),Z1399,Z2345,Z3793⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1652 128),Z2682,(R Z3938 u76 76)⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨Z1191,(R u98 Z2160 98),Z3505,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4139,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1235,Z2229,Z3617⟩,⟨Z557,(R u61 Z1457 61),(R u128 Z2475 128),Z3865⟩,⟨Z795,Z1778,Z2767,Z3965⟩,⟨(R u69 Z1052 69),Z2021,(R u61 Z3182 61),Z4058⟩⟩,⟨⟨⟨Z320,Z4156,Z320,Z320⟩,(R u18 Z1306 18),Z2266,Z3683⟩,⟨(R u69 Z646 69),Z1503,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u128 Z2902 128),Z3983⟩,⟨(R u82 Z1103 82),Z2056,Z3317,Z4075⟩⟩,⟨⟨Z378,Z1369,(R (R Z2325 u111 111) u125 125),Z3761⟩,⟨Z721,Z1606,Z2652,(R Z3925 u76 76)⟩,⟨Z941,Z1905,Z2981,Z4024⟩,⟨Z1167,(R (R Z2115 u73 73) u97 97),Z3445,Z4104⟩⟩,⟨⟨Z471,Z1403,Z2362,Z3823⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),Z2696,Z3944⟩,⟨(R u18 Z986 18),(R (R Z1979 u47 47) u55 55),(R u128 Z3110 128),Z4041⟩,⟨Z1210,(R (R Z2191 u47 47) u59 59),Z3539,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
