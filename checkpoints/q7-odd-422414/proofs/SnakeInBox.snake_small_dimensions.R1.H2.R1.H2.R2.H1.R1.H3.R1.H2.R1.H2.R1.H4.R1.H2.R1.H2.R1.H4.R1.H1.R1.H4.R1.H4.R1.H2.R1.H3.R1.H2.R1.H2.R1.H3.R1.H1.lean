import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13825065018) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 6241820693) (lf 3293449)) (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 8265136760400524181660) (lf 3178821)) (node (lf 10268893319) (lf 1441187618644951072) (lf 1630362445917274154) (lf 3309941)) (node (lf 53330676293663) (lf 15906513101) (lf 68727597867061) (lf 10469810204))) (node (node (node (lf 4764852231) (lf 15704342592) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 66526963769417) (lf 3277083)) (node (lf 113259295359110) (lf 1515687) (lf 123709823778976) (lf 3457359)) (node (lf 720660063086346376) (lf 15503843527) (lf 68726792233005) (lf 3506557)) (node (lf 319523) (lf 113813011087502) (lf 991335) (lf 827422))) (node (node (node (lf 92919001391241) (lf 13825253454) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 120960977551514) (lf 3162407)) (node (lf 1543675923) (lf 12416524441) (lf 7047274567) (lf 3244381)) (node (lf 120407060603027) (lf 58829979623499) (lf 1135039063399170220) (lf 131951059927056)) (node (lf 1482921) (lf 114912858316945) (lf 136905574121656) (lf 14630469667))) (node (node (node (lf 10403045515) (lf 126458870415456) (lf 10403045515) (lf 10403045515)) (lf 131953275011240) (lf 123709890977997) (lf 3211577)) (node (lf 14161240211) (lf 68723570860085) (lf 62129454243881) (lf 3342697)) (node (lf 8117414155484147122316) (lf 1053962173398221003) (lf 64329148424243) (lf 126454038577176)) (node (lf 3825606697) (lf 14698586323) (lf 1139544861982818492) (lf 16912769148)))) (node (node (node (node (lf 9518817198302440800262) (lf 15435874362) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 14295916693) (lf 3375377)) (node (node (lf 43433863553039) (lf 138554169589866) (lf 43433863553039) (lf 43433863553039)) (lf 7852236853) (lf 9298167940976408625308) (lf 3293509)) (node (lf 1237127) (lf 811075) (lf 129758144512170) (lf 3252619)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 136905641320629) (lf 133051376877596))) (node (node (node (lf 13355786375) (lf 16912449600) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 1794139) (lf 3359007)) (node (lf 97317584773263) (lf 12013854871) (lf 1859683) (lf 3162451)) (node (lf 1269787) (lf 126457663250566) (lf 139104396091627) (lf 85771570872336)) (node (lf 1368227) (lf 53331750412361) (lf 8121131113) (lf 16241279006))) (node (node (node (lf 1006739467) (lf 133054732320846) (lf 1006739467) (lf 1006739467)) (lf 62125695688749) (lf 53332555817037) (lf 3162411)) (node (lf 3422740499) (lf 136901614182553) (lf 6912794663) (lf 3440993)) (node (lf 119857237680266) (lf 99740291179273090748661770) (lf 1657386792527921200) (lf 85772107743256)) (node (lf 56628003282983) (lf 132506252353741) (lf 1711436585663037532) (lf 1335397))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 63225878454323) (lf 121510733455517) (lf 3506491)) (node (lf 10182981059645284720658) (lf 35738221912093) (lf 136905372803303) (lf 3506539)) (node (lf 1288047087694561294) (lf 1679437) (lf 63228563054643) (lf 136349643374616)) (node (lf 11879653543) (lf 133604958691475) (lf 3219847) (lf 13825065006)))) (node (node (node (node (lf 1204363) (lf 16643981370) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 14161600663) (lf 3277077)) (node (node (lf 43432789794823) (lf 136355683172466) (lf 43432789794823) (lf 43432789794823)) (lf 16443154611) (lf 53332287299617) (lf 3342663)) (node (lf 48932092846103) (lf 11953940565911115726914) (lf 1941613) (lf 3424633)) (node (lf 53330676293649) (lf 1504246261309030414) (lf 139104933028053) (lf 1335326))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 1558296054712647706) (lf 3490079)) (node (lf 114910844690577) (lf 35737953542169) (lf 133056343859362) (lf 3178841)) (node (lf 50029859676187) (lf 4899528713) (lf 139104127639725) (lf 9664151568)) (node (lf 434211) (lf 62128917192781) (lf 8121032761) (lf 1335342))) (node (node (node (lf 5033287691) (lf 14630559834) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 68725718605853) (lf 3408175)) (node (lf 5570453523) (lf 1414163272302936090) (lf 127558852821190) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 113813212455051) (lf 132506990739664) (lf 10200924184)) (node (lf 15503532199) (lf 1080987069898670284) (lf 139104664527069) (lf 15704809578))) (node (node (node (lf 86321394720907) (lf 16107044965) (lf 86321394720907) (lf 86321394720907)) (lf 16308936883) (lf 139103322218709) (lf 3350935)) (node (lf 954862087250813074) (lf 139100905971869) (lf 131957033582760) (lf 3285391)) (node (lf 18144022470673) (lf 7315529805) (lf 134156727894226) (lf 10940022812)) (node (lf 15637815465) (lf 133605361344659) (lf 3326211) (lf 15435874350)))) (node (node (node (node (lf 1543577607) (lf 14630469696) (lf 1543577607) (lf 1543577607)) (lf 4094009387) (lf 1622166) (lf 3375385)) (node (lf 113809185431687) (lf 16443220149) (lf 1585320401054597152) (lf 3293515)) (node (lf 84628054252200188107210772) (lf 56630151028807) (lf 68726792478797) (lf 3375485)) (node (lf 123705863905425) (lf 114363102478534) (lf 1117027414004367540) (lf 548894))) (node (node (node (lf 40133852274697) (lf 16643981379) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 120410684874907) (lf 3227941)) (node (lf 7674638256168252850316) (lf 66524816023577) (lf 893029) (lf 3391835)) (node (lf 32437673615371) (lf 7047159881) (lf 132507057627309) (lf 119856431841296)) (node (lf 1384611) (lf 62128917192721) (lf 136905641238713) (lf 1335360))) (node (node (node (lf 9597722763) (lf 133055537627226) (lf 9597722763) (lf 9597722763)) (lf 62126769446929) (lf 53332555702301) (lf 3162419)) (node (lf 10403111059) (lf 35738222026797) (lf 127008761233574) (lf 3342691)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 1990771) (lf 113259898847256)) (node (lf 3288670247) (lf 1728595) (lf 139104597410012) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 128658296356966) (lf 95118293082253) (lf 95118293082253)) (lf 3825639475) (lf 139103322218653) (lf 3473729)) (node (lf 17044108140563) (lf 35738222010417) (lf 59930565173323) (lf 3482023)) (node (lf 35736342749209) (lf 14027432139) (lf 2007157) (lf 10469531676)) (node (lf 8560118009301034123400) (lf 7852433491) (lf 3547567) (lf 16643981358))))) (node (node (node (node (node (lf 286727) (lf 14630469690) (lf 286727) (lf 286727)) (lf 32438747488267) (lf 7852433429) (lf 3178765)) (node (node (lf 43431850270727) (lf 131957099724906) (lf 43431850270727) (lf 43431850270727)) (lf 3825639445) (lf 9298167940976811344028) (lf 3195205)) (node (lf 10268893319) (lf 581699) (lf 1630361895557480490) (lf 3342709)) (node (lf 35736342732825) (lf 14027432077) (lf 112434528969722038816768052) (lf 126454307012636))) (node (node (node (lf 2617434119) (lf 16107044928) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 53332287234073) (lf 3391773)) (node (lf 1187857) (lf 1515671) (lf 15101296800) (lf 3490127)) (node (lf 828750302635278484) (lf 13893165191) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 352291) (lf 1712209) (lf 942183) (lf 15435874334))) (node (node (node (lf 92368641532038) (lf 126457662455886) (lf 92368641532038) (lf 92368641532038)) (lf 1360112928808026126) (lf 120410617757850) (lf 3211559)) (node (lf 1812111379) (lf 16711622825) (lf 7047274535) (lf 3318163)) (node (lf 120407060603019) (lf 58829979639883) (lf 1974385) (lf 133050571571216)) (node (lf 1482925) (lf 132506252353743) (lf 16712007864) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 131953275011216) (lf 139103322218715) (lf 3359035)) (node (lf 14161436819) (lf 68723570860077) (lf 66528037642313) (lf 3359083)) (node (lf 8117414157133615890572) (lf 981897982156300426) (lf 7718330451) (lf 128653061865496)) (node (lf 7046832169) (lf 16309199059) (lf 3162371) (lf 475182)))) (node (node (node (node (lf 1138823) (lf 15704342586) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 16443482325) (lf 3457297)) (node (node (lf 25840603750411) (lf 133057014022256) (lf 25840603750411) (lf 25840603750411)) (lf 12416622771) (lf 1843297) (lf 3342661)) (node (lf 1253401) (lf 630857) (lf 129758144315562) (lf 3277175)) (node (lf 35736342700049) (lf 1695823) (lf 139104664576213) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 13825065027) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 51133398278171) (lf 3408159)) (node (lf 97316510998665) (lf 1368215) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 17044376608787) (lf 5436416071) (lf 132507057873101) (lf 9663922192)) (node (lf 1400995) (lf 62128917192783) (lf 8121131097) (lf 16643981342))) (node (node (node (lf 1812045835) (lf 136353267253326) (lf 1812045835) (lf 1812045835)) (lf 35737416622121) (lf 68725987057755) (lf 3195179)) (node (lf 5570224147) (lf 33539064422427) (lf 128108608643271) (lf 3473761)) (node (lf 119857170497674) (lf 99740291233316286277107722) (lf 1657386792527724592) (lf 10200793112)) (node (lf 56628003266567) (lf 123709085556881) (lf 1711436585663037500) (lf 15435874339))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 63225878437907) (lf 139103053766861) (lf 3522875)) (node (lf 86321931657363) (lf 68723839311917) (lf 132506789404841) (lf 3539307)) (node (lf 1288046537603203086) (lf 5436448843) (lf 13651113095330339110962) (lf 138548666662936)) (node (lf 15637749927) (lf 16309248211) (lf 3227907) (lf 14630469678)))) (node (node (node (node (lf 1335435) (lf 16912449594) (lf 1335435) (lf 1335435)) (lf 94569476931722) (lf 1720518) (lf 3162391)) (node (node (lf 43433863667727) (lf 138554706460786) (lf 43433863667727) (lf 43433863667727)) (lf 12685090997) (lf 1585320401323098192) (lf 3162443)) (node (lf 48932092846101) (lf 1745101) (lf 68727060930667) (lf 3449251)) (node (lf 88521223381137) (lf 1504245711217672206) (lf 139104933028021) (lf 376862))) (node (node (node (lf 13356032135) (lf 15704342595) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 1558296054712582170) (lf 3522847)) (node (lf 6493974569610265067656) (lf 66524816023605) (lf 133056612294818) (lf 3211609)) (node (lf 50031738724379) (lf 5973352521) (lf 130307900154029) (lf 9664200720)) (node (lf 434217) (lf 53331750395921) (lf 8120901689) (lf 475171))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 68725987057749) (lf 3457327)) (node (lf 10403094675) (lf 1414162721943142426) (lf 127558852821158) (lf 3162467)) (node (lf 103914654638235) (lf 129207314784459) (lf 132506990739632) (lf 10201022488)) (node (lf 15503515783) (lf 1008921229322190992) (lf 139104664527037) (lf 16107044899))) (node (node (node (lf 95117487743115) (lf 16241279077) (lf 95117487743115) (lf 95117487743115)) (lf 16308920467) (lf 123709890928797) (lf 3375425)) (node (lf 954862087519248530) (lf 139100905906333) (lf 136355080093864) (lf 3375473)) (node (lf 35736342749213) (lf 5436448781) (lf 134156727894194) (lf 10469359644)) (node (lf 12416524425) (lf 1089990970819895442) (lf 3350935) (lf 15704342574)))) (node (node (node (node (lf 2617319431) (lf 15033172032) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 14094483606) (lf 3424537)) (node (lf 79174434898054) (lf 16443154581) (lf 12986944727638820388896) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 43435608825863) (lf 68726792478765) (lf 3391869)) (node (lf 88521156264080) (lf 936862535504150670) (lf 1135041812513849524) (lf 13825064990))) (node (node (node (lf 9740205152083120300038) (lf 16912449603) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 26941189349391) (lf 120960977617098) (lf 3260709)) (node (lf 7674638256168252850312) (lf 11511308765289616048152) (lf 958565) (lf 3473755)) (node (lf 50029859659787) (lf 5973286921) (lf 139104127393965) (lf 123154966773776)) (node (lf 1417379) (lf 101553901283135817486237712) (lf 16712106216) (lf 1335363))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 68725987057693) (lf 3277107)) (node (lf 12013723795) (lf 35738222026781) (lf 1908841) (lf 3178857)) (node (lf 8117288054694580748428) (lf 120410416439435) (lf 7852679267) (lf 119856968712216)) (node (lf 3825541159) (lf 50033483997203) (lf 139104597409980) (lf 16643981347))) (node (node (node (lf 112710479126669) (lf 131956831289446) (lf 112710479126669) (lf 112710479126669)) (lf 4094074931) (lf 139103053717661) (lf 3506497)) (node (lf 17044108140551) (lf 1441187618913452080) (lf 59930564976683) (lf 3506545)) (node (lf 53328528793625) (lf 14832738507) (lf 68727597867123) (lf 113260167282716)) (node (lf 1400875) (lf 6241853525) (lf 3383707) (lf 16912449582))))) (node (node (node (node (node (lf 548871) (lf 15033172026) (lf 548871) (lf 548871)) (lf 58827831894059) (lf 14832804051) (lf 3326221)) (node (node (lf 25840603766799) (lf 133056611369066) (lf 25840603766799) (lf 25840603766799)) (lf 7852204085) (lf 9298167940976811278492) (lf 3227973)) (node (lf 1253527) (lf 614467) (lf 130307900334283) (lf 3162487)) (node (lf 35736342732817) (lf 15906611405) (lf 139104933028083) (lf 128653330300956))) (node (node (node (lf 4764917767) (lf 16241279040) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 66526963769369) (lf 3490077)) (node (lf 82209907429036952849072140) (lf 12416508055) (lf 123709823778976) (lf 3539279)) (node (lf 828746454143238280) (lf 127007486173319) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 417827) (lf 53331750412365) (lf 205616728391782) (lf 15704342558))) (node (node (node (lf 92369178402950) (lf 128656685744206) (lf 92369178402950) (lf 92369178402950)) (lf 1450033) (lf 1810525) (lf 3309863)) (node (lf 5570207763) (lf 16711622809) (lf 6913024071) (lf 3375457)) (node (lf 85772310036618) (lf 58829174300683) (lf 62129722499121) (lf 136349106503696)) (node (lf 98967590600866) (lf 123709085573265) (lf 2072701) (lf 15033172003))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 131953274978448) (lf 123709890977949) (lf 3391803)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 1288047087694594070) (lf 1053955576194228362) (lf 7718330419) (lf 131951596797976)) (node (lf 3825541129) (lf 14295916691) (lf 3187075) (lf 524334)))) (node (node (node (node (lf 1204359) (lf 16107044922) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 16443416725) (lf 3490065)) (node (node (lf 43432789794827) (lf 136355548954736) (lf 43432789794827) (lf 43432789794827)) (lf 12685058227) (lf 53332555800657) (lf 3162439)) (node (lf 31337759301653) (lf 696393) (lf 1062978719843958954) (lf 3309943)) (node (lf 53328528744465) (lf 1504246261309063238) (lf 139104664576181) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 14630469699) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 51133398212635) (lf 3440927)) (node (lf 114910844559501) (lf 101167016493206) (lf 133606435250403) (lf 3293523)) (node (lf 17044376608779) (lf 5973286983) (lf 132507057873069) (lf 10939924496)) (node (lf 1466531) (lf 53331750412305) (lf 8121131065) (lf 16912449566))) (node (node (node (lf 1812062219) (lf 138552290541646) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 53332555816989) (lf 3244331)) (node (lf 3422773267) (lf 1414163272303001642) (lf 128108608413863) (lf 3490145)) (node (lf 51129237069837) (lf 120410416455883) (lf 1657386792259289136) (lf 10200834072)) (node (lf 10847144904496058220550) (lf 132505178579089) (lf 1711436585662906428) (lf 15436374118))) (node (node (node (lf 7453250302387237781643) (lf 15435874405) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11289920812058490978322) (lf 121510733389981) (lf 3277117)) (node (lf 99516339658901) (lf 68723839311901) (lf 136904835915945) (lf 3244397)) (node (lf 1318945) (lf 6241755211) (lf 134706483716307) (lf 10469228572)) (node (lf 12416589993) (lf 14698569875) (lf 3260675) (lf 15033172014)))) (node (node (node (node (lf 1335443) (lf 548928) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1720470) (lf 3211543)) (node (node (lf 81605370723237347941498886) (lf 138555109113976) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12416622741) (lf 1585320401323098144) (lf 3195211)) (node (lf 48932092846089) (lf 1736908) (lf 62129722712141) (lf 3187075)) (node (lf 123705863938201) (lf 114912858300615) (lf 136905641074869) (lf 475166))) (node (node (node (lf 13745036271623) (lf 16107044931) (lf 13745036271623) (lf 13745036271623)) (lf 15906349229) (lf 1558295504352788506) (lf 3178789)) (node (lf 7674566190327676371080) (lf 35737953443865) (lf 827491) (lf 3277145)) (node (lf 32437673615379) (lf 7047094345) (lf 139104396091597) (lf 9664225296)) (node (lf 434221) (lf 62128917192777) (lf 66527500640313) (lf 1335354))) (node (node (node (lf 5033385995) (lf 128657491050586) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 53332555767837) (lf 3506479)) (node (lf 12013707411) (lf 1548349) (lf 1044962122311188646) (lf 3195235)) (node (lf 103914386186389) (lf 120410282221707) (lf 132506990543024) (lf 10201071640)) (node (lf 1035920284480454790) (lf 1080978823360118928) (lf 139104664395965) (lf 16107462768))) (node (node (node (lf 112709673787531) (lf 16643981413) (lf 112709673787531) (lf 112709673787531)) (lf 1089970077883973778) (lf 139103322218701) (lf 3408193)) (node (lf 954862087519273109) (lf 103915929829532) (lf 136355549880488) (lf 3408241)) (node (lf 53328528793629) (lf 7315628109) (lf 134156727763122) (lf 10469457948)) (node (lf 15637881001) (lf 1744981) (lf 3482023) (lf 16107044910)))) (node (node (node (node (lf 1543626759) (lf 827456) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 66526963769429) (lf 3522841)) (node (lf 113259362508938) (lf 1515699) (lf 123709890896033) (lf 3359055)) (node (lf 84628054252200188107194376) (lf 56630151012359) (lf 68727060930637) (lf 3416479)) (node (lf 123156108116120) (lf 114363102478478) (lf 1135043461982617780) (lf 14630469662))) (node (node (node (lf 9740205152083657170950) (lf 119860592590926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360113478899417126) (lf 990912328639266970) (lf 3309861)) (node (lf 7674638256168252833928) (lf 12416622745) (lf 1892455) (lf 3490139)) (node (lf 50031738740763) (lf 1663051) (lf 1080994218401956012) (lf 126453501706256)) (node (lf 1482915) (lf 123709085573325) (lf 136905574121656) (lf 13825064995))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 105181121517887267174711324) (lf 3309875)) (node (lf 14161207443) (lf 68723839311931) (lf 66528037642343) (lf 3211625)) (node (lf 8117414157133615939732) (lf 129206509461643) (lf 7852679251) (lf 123155503644696)) (node (lf 2751782921) (lf 63228026183699) (lf 139104597278908) (lf 16644333688))) (node (node (node (lf 112711552868493) (lf 133056342933606) (lf 112711552868493) (lf 112711552868493)) (lf 3557187605) (lf 139103053652125) (lf 3522881)) (node (lf 1252013892092182534) (lf 1441187618913452064) (lf 1630362445917470794) (lf 3539313)) (node (lf 35736342749201) (lf 15906480331) (lf 68727329415221) (lf 119857237147676)) (node (lf 32438747504683) (lf 7852466261) (lf 3178761) (lf 524346))))) (node (node (node (node (node (lf 155659) (lf 827450) (lf 155659) (lf 155659)) (lf 58827026554891) (lf 16443416787) (lf 3162383)) (node (node (lf 43432789811215) (lf 136355146301546) (lf 43432789811215) (lf 43432789811215)) (lf 4094074901) (lf 9298154428528259072156) (lf 3260741)) (node (lf 1237139) (lf 680003) (lf 129758144512202) (lf 3211639)) (node (lf 53328528777233) (lf 14832738445) (lf 136905641320661) (lf 131951865233436))) (node (node (node (lf 9597689991) (lf 16643981376) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 12691900403601361141784) (lf 3522845)) (node (lf 82209907429036952849072136) (lf 1466519) (lf 15101198496) (lf 3211601)) (node (lf 828750302635278472) (lf 15503777927) (lf 110016824881924623227781164) (lf 83572547584016)) (node (lf 811043) (lf 62127843434573) (lf 2039929) (lf 16107044894))) (node (node (node (lf 1138699) (lf 131955220676686) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 53332555817045) (lf 3326247)) (node (lf 1812127763) (lf 136901614280857) (lf 6913024039) (lf 3408225)) (node (lf 119857237680274) (lf 99739700883462732043010058) (lf 1657386792527921232) (lf 138548129792016)) (node (lf 1368103) (lf 132505178595473) (lf 68726792364093) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 139103053766869) (lf 3473723)) (node (lf 46730922074131) (lf 68723839311925) (lf 108807751456828358694338600) (lf 3457387)) (node (lf 1288047087694594062) (lf 1053962173263995018) (lf 7718199347) (lf 133051108442136)) (node (lf 7046897705) (lf 133605361361107) (lf 3195139) (lf 548910)))) (node (node (node (node (lf 1335431) (lf 16241279034) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 1098999269653364884) (lf 3522833)) (node (node (lf 25840603750407) (lf 138554572243056) (lf 25840603750407) (lf 25840603750407)) (lf 12148170901) (lf 53332555800609) (lf 3211591)) (node (lf 48929945346057) (lf 696397) (lf 129207784521898) (lf 3342711)) (node (lf 53330676293657) (lf 1504246261309063182) (lf 134706483601589) (lf 286750))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 1558296054712647754) (lf 3473695)) (node (lf 114910844559497) (lf 1515577) (lf 128658297348258) (lf 3342675)) (node (lf 32437673631771) (lf 7047028807) (lf 139104127639757) (lf 9664053264)) (node (lf 1859747) (lf 62127843434513) (lf 8121032793) (lf 376867))) (node (node (node (lf 2885804043) (lf 123159932829786) (lf 2885804043) (lf 2885804043)) (lf 35737416622097) (lf 51133398229021) (lf 3359023)) (node (lf 5570256915) (lf 1414163272303001626) (lf 127008828350631) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 129206509478091) (lf 132507057856721) (lf 10939990040)) (node (lf 11342766215) (lf 132506252353681) (lf 1711436585126035516) (lf 15704342563))) (node (node (node (lf 9887797121271134789642) (lf 15704342629) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12148170899) (lf 139103053766813) (lf 3326269)) (node (lf 117108525703317) (lf 95509714816837451367415836) (lf 136905372803241) (lf 3309933)) (node (lf 18144022470681) (lf 6241787981) (lf 134706483585203) (lf 10469269532)) (node (lf 11879653513) (lf 16309182611) (lf 3293443) (lf 827438)))) (node (node (node (node (lf 89070240874630) (lf 13825065024) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 14094483606) (lf 3277079)) (node (lf 113809185431691) (lf 16443187381) (lf 1585320401323032608) (lf 3244363)) (node (lf 84628054144109948558278664) (lf 1630279) (lf 62129722712109) (lf 3219847)) (node (lf 123705863938193) (lf 114912858267791) (lf 139104664330421) (lf 524318))) (node (node (node (lf 22541666230281) (lf 16241279043) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 121510733439179) (lf 3195173)) (node (lf 7674638247921714299016) (lf 66524816023593) (lf 860261) (lf 3359067)) (node (lf 50029859659795) (lf 5436416009) (lf 139104396091565) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 53331750363153) (lf 13872496542763149099064) (lf 524323))) (node (node (node (lf 5033517067) (lf 131956025983066) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 68725987057741) (lf 3522863)) (node (lf 14161191059) (lf 35738222026805) (lf 127558852591782) (lf 3309923)) (node (lf 121506572181645) (lf 129206375243915) (lf 132506722107568) (lf 10201096216)) (node (lf 1384489) (lf 1080987069898653840) (lf 139104127525053) (lf 16241279011))) (node (node (node (lf 95118293049483) (lf 16912449637) (lf 95118293049483) (lf 95118293049483)) (lf 1482805) (lf 123709890863261) (lf 3440961)) (node (lf 1237015) (lf 138551150149804) (lf 1925227) (lf 3457393)) (node (lf 18144022437905) (lf 7315496973) (lf 133605831098546) (lf 10469507100)) (node (lf 15637749897) (lf 5973385299) (lf 3514795) (lf 16241279022)))) (node (node (node (node (lf 2617368583) (lf 15435874368) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 53332287332377) (lf 3244315)) (node (lf 113259362508934) (lf 12416606359) (lf 15101296848) (lf 3408207)) (node (lf 6789122479188201341064) (lf 12027736542807803314182) (lf 68727060930605) (lf 3473789)) (node (lf 123156108083344) (lf 114363102445710) (lf 991347) (lf 15033171998))) (node (node (node (lf 84122371432583) (lf 123159127523406) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417102) (lf 120960977617050) (lf 3326245)) (node (lf 1204243) (lf 16711622837) (lf 7047274595) (lf 3539291)) (node (lf 85232590957988797898440714) (lf 50033081294923) (lf 1135037413930401964) (lf 128652524994576)) (node (lf 1417385) (lf 132505178595533) (lf 16712106168) (lf 13825761358))) (node (node (node (lf 13624254603) (lf 15033213024) (lf 13624254603) (lf 13624254603)) (lf 97318323159184) (lf 123709890978005) (lf 3326259)) (node (lf 12013756563) (lf 33539064504349) (lf 62129454243913) (lf 3309929)) (node (lf 8117414157133615939724) (lf 129207314768011) (lf 7852679219) (lf 10201374744)) (node (lf 7046766631) (lf 12470512450370236071954) (lf 139104060407996) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 136354877866086) (lf 112711552966797) (lf 112711552966797)) (lf 7852171315) (lf 9298167940976811344076) (lf 3547567)) (node (lf 10268893331) (lf 1441187618913386528) (lf 1630362445917470762) (lf 3539315)) (node (lf 53328528793617) (lf 14832771277) (lf 68727597867093) (lf 123155772080156)) (node (lf 58827026571307) (lf 5973385237) (lf 3211529) (lf 548922))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149244bc3eb0825 0x9643f248998972 0x944399489b84a6 0xe3244ec89b0e5e) (w 0x22742a6489f8756 0x228e042823e9143 0x19cc452c7250c51 0x1d82454c165114f)) (q (w 0x1c9433948ab884a 0x22be45382fe915b 0x223443284250ec9 0x22ce09e81649163) (w 0x216c3d588110302 0x22de031809a916b 0x19f245cc3c10739 0x22ee180867d8bf2))) (q (q (w 0x22ae43f88ab10c1 0x18c418085f70cf5 0x1c463898710917b 0x134245fc13d1009) (w 0x1c9432748c1895a 0x23160c084989187 0x231e429813d1011 0x5a4464c8a50d89)) (q (w 0x198e39286629197 0xee439e48cd8d8a 0xee439548cf90f6 0x1b0c31e48d18f4e) (w 0xc44469c1b70d12 0x235e0c8849891ab 0x10ea327c8ad0c9d 0x7ac27a48d986b2)))) (q (q (q (w 0x23761f5843a91b7 0x1bca46fc02b073d 0xf0418a48e18e4a 0x239606f857691c7) (w 0x1bb2319c5f90c65 0x149431c88e78e12 0x1494473868491d3 0x1b3c30645258622)) (q (w 0x141a473c6fb0c1b 0x230c37948eb8ada 0x23be128830091db 0x23c632986f90c5d) (w 0x1df2479c2db0f0d 0x106247ac2fd05b6 0x4f40b348f78206 0x8fa47dc18111f3))) (q (q (w 0x1e4c3ca88fd840a 0x6040be873a91ff 0x12642da854c9203 0x19cc36286f30602) (w 0x240e1e2839e8b6b 0x168442c84ad10a5 0x1c5432c49058b3e 0x19660db826d0c6a)) (q (w 0x1672483c2dd05f5 0xefc18a4909852e 0x59a486c3291217 0x8ac2ed490f91e2) (w 0x198c33949118452 0xb7417e82cd1227 0x118c41449158302 0x154248bc8191036))))) (q (q (q (q (w 0x14a428549198a52 0xbfc45381689237 0x1c6c38e86c6923b 0x24861e184a6923f) (w 0x17a62f486b3084d 0x1b32359c5fb0e31 0x249633d89238d9e 0x24a617f8927892e)) (q (w 0x1a8a350c6f90d41 0x18a2351c6550d9e 0x232424b46b38d66 0x1c6c38e86749257) (w 0x5a497c2ff125b 0x1ada498c1410286 0x24d636289338e4a 0x199249bc5f70cd1))) (q (q (w 0x24ee31589398e3a 0x200a49bc9370d79 0x5a498c7b51262 0x24cc38c47c38f86) (w 0x24fe3f08016927b 0x5a3dcc7b9002d 0x1ed400b47c78f8e 0x1844378863a8f6b)) (q (w 0xc52074c0e9036e 0x128c308c47508e2 0x250e19083989283 0x2516235834d0881) (w 0x194a4a3c92505fd 0x19e412086538bea 0x52400881469293 0x5261de8314828f)))) (q (q (q (w 0x18a24a5c267059d 0x17e437e494d91c2 0x17e432b494f8a9a 0x254e235831492a3) (w 0x18c24aac71d0e35 0x24a43cf45f78bee 0x1c5c31b46318f2e 0xc424abc1b70cc2)) (q (w 0x1f840e249598d02 0x6dc2f9863e8fc3 0xc4414188d28be7 0x234e06e843e8c7f) (w 0x1b124adc5850b7d 0xfb420a495d9186 0x258629a855092bf 0x258e413859f1049))) (q (q (w 0x15ca474c8e9036d 0x12b428449658b0a 0x25a64a482fe92cf 0x1b144b5c7250d39) (w 0x25be38e86b892db 0x25c618a83c9093d 0x16ea4b9c321073d 0x1a8431749758b0a)) (q (w 0x15524bcc39112ef 0x17a4341497b8a6a 0x19404d45e98622 0x25fe1ad843a92fb) (w 0x260616e82db0f19 0x260e40482db0f05 0x26163c482db101d 0x261e3b982ed0ff5)))))) (q (q (q (q (q (w 0xaea4c4c8bd02d1 0x262e43a895792ae 0x5a4c6c7b1002d 0xa3c07947bf8f7e) (w 0x9044788168851f 0x11f41798160931f 0x243429c85509323 0xf9420a4993862a)) (q (w 0x7560d481d4932b 0x265e0f481eb0aad 0x20243d1812f0f05 0x266e2fa86f69333) (w 0x2676034850b0965 0x1dfc4358451109d 0x8a411a850a933f 0x268e18983d69343))) (q (q (w 0xb424d2c7250dc5 0xc024d3c2e5040a 0x252418049a9849e 0x26b647685489357) (w 0x26be02e80630165 0x13fc2a488e10dc5 0x26c628885528dc7 0xbf24d9c1ed04bd)) (q (w 0xf8418a49b5925a 0x26e638a85e2936f 0x26ee0db80090c6a 0x90a4dec2450aa9) (w 0x193c17f49bf840a 0x178c00449c1847e 0x255437a45e38bca 0x270e38e86508bcb)))) (q (q (q (w 0x244c17e46658cca 0x271e48982d0938b 0x272640882050ff1 0x173a2fcc5f90cd5) (w 0x6bc258466b8a22 0x272e33187188963 0x273603380690a1d 0x143a4e7c5110b95)) (q (w 0x14224e8c06300ca 0x238434e49d38a52 0x1bdc2fa86788d3b 0x1bde16a85dc8beb) (w 0x254a470c5290bb1 0x275621d895388ce 0x1b9a4d6c9ad047d 0x276633389d78df2))) (q (q (w 0x276e2ef82990bb1 0xb424eec2050a01 0x1b924ecc50113b2 0x14442ef49df8e3a) (w 0x23b6476823e93c3 0x1aa2372c9c30dc9 0x1a4a354c6810e2a 0xd1c34086938e2a)) (q (w 0xf0c24f49c38622 0x27961ac844293c7 0x1d024f3c5910bb9 0x9444f4c7f5049e) (w 0x27a644e89e893d7 0x16ea4f6c5130b9d 0xfac22149ef89b6 0x27ce289854a93e3))))) (q (q (q (q (w 0xe724fac3210741 0x118418a49f780c2 0x27ee22f843a93f3 0x10fa4fec2e50eed) (w 0x7c427949ff86f6 0xbd2500c5510aaa 0xc8c20d4a03845a 0x281e1bc8314940b)) (q (w 0x8143fe4a09893e 0x283620283149417 0x16ec2e182970b35 0x27e622f89f8941f) (w 0x98e13281bf04c5 0x99626d85790b75 0xabc508c4db0b85 0x16fc0fa84f09427))) (q (q (w 0x23b42a54a158b76 0x28661e18398942f 0x5a32bc94f0cad 0x1c642e7474f8e9e) (w 0x26e434045fb8bf6 0x128a340c3110012 0x5a4a7c415080a 0xdfc25141b98372)) (q (w 0x251c24a49b9894e 0x120c1898484928f 0x12161dc84988907 0x1bea50dc3eb087d) (w 0xfac20a4a1d8d9e 0x11ac1a98440943f 0x288e20585709443 0xe62512c3e7087e)))) (q (q (q (w 0x7d42df4a2786b2 0x42400b41f58b76 0x232424a4a29820e 0x4a422281651457) (w 0x28b61f589f10876 0x18aa4ffc9ff0885 0x24ec0b34a2f8e3a 0x28c616e817d059e)) (q (w 0x1762519c4ad0ae1 0x1a41b24a35846a 0xbf21b2c43f0876 0x65c1ea4a3785da) (w 0x28e6189849f0946 0x1ada51dc3850a7d 0x28f621785fb8bf6 0x124a51fc411081d))) (q (q (w 0x29061d5838f12da 0x112521c51309f9 0x291e0f98a458052 0x1ae2524c4e90aad) (w 0x10cc45986b9945e 0xf2418a4a2f827a 0xd0c09884329497 0x15441188a3a949b)) (q (w 0x1be435d4a3b8aae 0x140c21786e78dce 0x232424c4a4f8686 0x592529c16714a3) (w 0xa842694a55825e 0xf841b14a578b72 0x9c0224a59862a 0x106a013c0bd0172))))))) (q (q (q (q (q (q (w 0x112c2194a5b8642 0x27de03489f694bb 0x297e21889350929 0xd242f886710d35) (w 0x14bc2834a618012 0x1b32532c34f14c7 0xed42a346cd943a 0xfac3f54a1d89be)) (q (w 0x12644b6838c94cf 0x29ae528816494d3 0x134a536c3ab0a8d 0x1262537c1d109d6) (w 0x7a40ea4a718752 0x29ce0bd875083d3 0x1d42345c68b0621 0xa9c20a4a758246))) (q (q (w 0x161c53cc57514ef 0x29f62d087f894f7 0x16843f84a7f8fe2 0x2a0e08287509503) (w 0x127a542ca7b14fd 0x24b42e74a878746 0xb740c782fd1513 0x1b141d184969517)) (q (w 0x153c2dd4a8d873a 0x2a4616e87e2951f 0xb943b94a938fca 0x104c0188414952b) (w 0xe7401683988063 0xc8c01583a0952f 0xb941674a99940a 0x151c36684929537)))) (q (q (q (w 0x2a7e1e18a96953b 0x227c550c69d0a8d 0x29dc2bb4aa38756 0x104a542ca85095a) (w 0x59a552c0310652 0xee40bf84971192 0x25c3c9872f027a 0xe7454b8081002e)) (q (w 0x2a94464c7e30f62 0x2a9e22587f504e6 0x1e4c554c1810fc9 0x2322556c4951557) (w 0x170a557c415020e 0x16240e28ab18586 0x151c26d84dd0ff2 0x1bd455787e90756))) (q (q (w 0x15e42e4871b0e3a 0x14443d88aa70aea 0x1fd4299838106fa 0x1fec225852b0fe2) (w 0x1c6e54283150a5e 0x127a553c3ab0a95 0xc54557c381070a 0x1c6c3f68a851567)) (q (w 0x1c6c21d87ea8e37 0x2a1418a838506fa 0x13b40e884d28e37 0xa440e2859d156b) (w 0x1c6c25685710aee 0x2a1418a852f0a66 0xfbc464471b8f62 0x2ade49a84969193))))) (q (q (q (q (w 0x2ae609e81810862 0x2aee3f187930fca 0x112c46487e90756 0xf6429783810ff6) (w 0xc52464c7f50e36 0x1c6c4648abd87c6 0x14ac55e48c98fda 0x1e4a464c71b1192)) (q (w 0xdf455e4abf82fe 0x1c6c533871b1192 0x23241f18ab29193 0x60452f471b8e36) (w 0x1f8c3c987e5027a 0x2b0614e85729193 0x2b0e2c482710ae5 0x1722342c6850621))) (q (q (w 0x16ac562c5470bca 0x236c26c4ac78b5e 0x16ea564c4d111b7 0x4f43c94acb89d2) (w 0x2b3e2c285d8959b 0x5c568c1070829 0x112c362849695a7 0x2b3c31487fb0e4a)) (q (w 0x5ec1d1837f1166 0x1e4c3a887e3073a 0x1ec4514810500c6 0x18a607b834f0a16) (w 0x3fc539ca730f25 0x105256ac7b1002e 0x142a314c71b0c52 0xbd256bc1fb067a)))) (q (q (q (w 0x18a45524ad99342 0x27dc5694629862a 0x1f92569c7b11532 0x2b4c5524adb946e) (w 0x27fc1a9843b06fe 0x18a618a86290fd6 0xe7428580631451 0x10545528149069e)) (q (w 0x1c6c3d886290fda 0x4f41694629862a 0x1cba569c7e31453 0x9c42ba4add8322) (w 0x15e42e44adf8b12 0x2b8e09e843295c3 0x29fa344c6890621 0xa442ce46298c52))) (q (q (w 0x1f92572c5710aee 0x25b424b4ae7831e 0x1f8a575c38f15d3 0x89c2aa4aed827a) (w 0x1aa6354831095df 0x18a2578c6cf0d79 0x22b435b462994f6 0x18a453f48ad85fa)) (q (w 0x99c0fd8ad28c53 0x4cc3f14ad38f26 0x2bd6077840e95e7 0x4f424a88cd059d) (w 0x1ac1b148cd8302 0x2a0a57bc5090a0e 0x1762541c7e50572 0x17643fd4af988e2)))))) (q (q (q (q (q (w 0x176257dc4450896 0xc400b4afd8c22 0x1ac1b1843f01be 0xc94139801695ff) (w 0x102c2c38ac915fe 0x1ac2bb85710626 0x2c06114821295ff 0x1e4c0438a310fc9)) (q (w 0x4a41e787e30e5e 0x1fa41b1843f093e 0x1fec4f1826700d6 0xc4c2c5840b15fe) (w 0x28c62b885770f62 0xdec57fc379093d 0x141c51883151607 0x1c6c3148967095a))) (q (q (w 0x1af45668a5c9463 0x2b4c3f186690d9e 0x2b3619084128d7b 0x173235ec6bd0ff5) (w 0x177c35e4ad39396 0xc541a9837b0fd6 0xcf451887ed150a 0x15dc283806b1602)) (q (w 0x1c6c3148967095a 0x13a42a846298f62 0x17344c387e48d7b 0x10c435b87250e32) (w 0x1ade3fd87730262 0x59a392c08702cd 0x1cba3d8c08712f2 0x3541474979810e)))) (q (q (q (w 0xa3e0d784ae81ab 0x12ca13ac1ad04e9 0x6ac10944af835e 0x8360d1820c8427) (w 0xc7a259c4b709c9 0xc141a5431f8606 0xd2618283488697 0x83a1a3c305068d)) (q (w 0x12dc273420f8346 0x139e25d858289cb 0x149a136c1a504d9 0x12e429145278972) (w 0xf7e18383de8a47 0x732105c1a30415 0x69c25541cd8342 0x12ae07f8994834f))) (q (q (w 0x196203fc07f1321 0x1f6c4c54583834a 0x262e2398a388cb3 0x26724c8c30514c1) (w 0x5dc459499d835e 0x17be2f780089463 0x222f8c5f10011 0x17ac00445e78bce)) (q (w 0x262f680088bd7 0x6da2f6c635036d 0x18e40db46358c6e 0x18e631d81b68c6f) (w 0xc420dbc63d036d 0x1a1c188463b8d06 0x18f638585a48623 0x1692341c7070b49))))) (q (q (q (q (w 0x1c3c2d246878e1a 0x169638285a48e0f 0x186a311c71d0c45 0x1be4305461b8e26) (w 0x189636786248c17 0x1872307c67f0c1d 0x19fc313461d8cfe 0x19fe38a86d28c4f)) (q (w 0x181a346c7150d19 0x1c5430946078e2a 0x190638a86408c27 0x1692324c7150c91) (w 0x1c5c36a45a58e2a 0x192e38b864a8d9f 0x179a34ac7170d29 0x1c5c31a45e78e2e))) (q (q (w 0x18ee38b863a8c6b 0x18da2f5c7090bd5 0x1c2434246378e12 0x2637880088d0b) (w 0xc4231cc6f10c71 0x1b0c30043118de2 0x1a6636186988c03 0x17ba356c6c30d59)) (q (w 0x1b0c34445ef8d86 0x181633886048d13 0x197a323c6710c8d 0x19c4337465f8ce2) (w 0x17c633885f08cdf 0x5a0d4c1a9002d 0x6bc00b41bd837a 0x6ae0d58016835f)))) (q (q (q (w 0x5a0d6c1ad002d 0x1eec00b41bb8376 0x1b0e3e480168ce3 0x5a369c791002d) (w 0x1f6400b46d58f9a 0x1be63ea80168de3 0x5a382c771002d 0x1f4400b47098fba)) (q (w 0x5e39680168e17 0x712007c00f0389 0x540e240138026 0x12d418481a6802b) (w 0x7161f089fa834f 0x18a2386c0671339 0xabc56d470f957a 0x19f42d087f90b7e))) (q (q (w 0x2bcc0b684310d7e 0x11dc1bf8773094e 0x285453e4713888a 0x1fc4389849f0792) (w 0xf6438d8afd0ff6 0x141a38ac6290e1e 0x1c3c38d856d1606 0x18c4c6470f8c52)) (q (w 0x1c3c38a4717873a 0x1c3e31483eb0fd6 0xc9438ac1d309b1 0xfa41b181ab064b) (w 0x2c0c035831507ce 0x12b4283862912ce 0x1a7a387c70f0e36 0x13cc2ab471d92de)))))))) (q (q (q (q (q (q (q (w 0x13ce29f8231037e 0x15c229fc1331535 0x29f2396c70f051e 0xc543f8872d0b0e) (w 0x6b23b8c31507c6 0xbf23c8c013001e 0x4cc3b947bb85b6 0x1f2622284770862)) (q (w 0xf641e48713093d 0xf2424f86110ff6 0x1cb43b887f1142a 0x1552389c7eb14fe) (w 0xef4552472d870a 0x14d450047cd893e 0x17e429f87e28fa3 0x16143fd87eb0e46))) (q (q (w 0x29fc147857704ce 0x1f923eac70f0e26 0x1f542e687d985da 0x15e422284770ee6) (w 0x1c4c53f85850ff6 0x1f363b887cd0ee2 0x111423b8a950b99 0x1f7633e82fe8fab)) (q (w 0x1f5438c89330f91 0x1fec1ec87eb0fc6 0x1f5616585008f93 0x267617f85f50a95) (w 0x1f8c3f2889d05ba 0xf2c1e487f50a26 0x1fec3e4849f0746 0x26e40b68a7f0b0a)))) (q (q (q (w 0x15e438787f30ee2 0x1052389c7130f9a 0x1ae40b347c981ee 0x118457f843a8f9b) (w 0x1dc438989fb87d6 0x1dc62028a228e27 0x288e2b984070aed 0xe4c51cc97702cd)) (q (w 0x29f60b3879294c3 0x29e21b3c06506cd 0x1e4a53cc4050816 0x1a9431987e31166) (w 0x105418b80f7071a 0xd943f583430826 0x5b424f83a30fd2 0x1fcc18a8a790946))) (q (q (w 0x29fe3898acd0e1e 0x1774542c2350a79 0x29fa54dcaf9152b 0x152a53fc31507c6) (w 0x2b6e1d183c5113a 0x10ca57cc2eb0be5 0x114409985cf127a 0x161c5654aff85ca)) (q (w 0x1ace35985ce9603 0x2c1616e85f505fd 0xf143f2889d15b6 0x2c1e1f18acc95b7) (w 0xe8c1e78979071d 0x2c262288a4c92f3 0x173a585c99b0a95 0x293449987190fb2))))) (q (q (q (q (w 0x1dcc22285130f26 0x1f7435f47d988ee 0x2bcc3f28433130e 0x1f643fa8555048a) (w 0xe1423b837f0ee6 0x5b41a185c5088a 0x226c2a547dd9372 0x21c1c7896b0de6)) (q (w 0x1cbc3fa85130f26 0x127c1d183cb0792 0x29323eec3430fba 0x1dcc4c384510bf6) (w 0x1f7453f45fb8b8a 0x250a3eec70f0fe6 0x261e1de849f06f6 0x1fa2579ca8905fd))) (q (q (w 0x29fc38987dd130e 0x1f7625485768e27 0x1b660d385f10db1 0x17ee3c985fb0fc9) (w 0xf7c4c3c5f10d5d 0x54007898c961b 0xf642ba4b0f8026 0x135a589c2671623)) (q (w 0x2c5618b84db038e 0x21c51cca39071d 0x5b43c98aed162f 0x1fa41a1872f1372) (w 0x1fcc1d183cb077a 0x1f72387ca7f0e1e 0x127a3eec26707b2 0x1c4c3fd84750e1e)))) (q (q (q (w 0x272c168470f94fe 0x28ee2748a3a8e27 0x155c288824515e5 0x2372579c4e90aa2) (w 0x13f258cc37908c2 0x2c643f54b1b93be 0x97a58cca7f0e1e 0x15542ef84eb045a)) (q (w 0x263258ec5350aa2 0x263258fc1070212 0x118424f4b21864e 0x2c6453f870f0fd6) (w 0x29fe193841a8e1f 0xe3258cc9550b99 0x19f417e4b23862e 0x2c9e49e8430964b))) (q (q (w 0x1fdc594c59f0ff1 0x1a7a596c70f1657 0xd0c51e4b1b9636 0xa8c20a4b2f8a26) (w 0x102c20285bf1663 0x1732599cb2d062a 0xb940998b27964e 0x2cde3508392966b)) (q (w 0x173429f85610861 0x2cee45382fc9673 0x1a762a3869d0719 0x1144176892f0b99) (w 0x5943c9492f8af6 0x2cfe5918412967b 0x143c5a0c22b0a81 0x12c45a2c5071687)))))) (q (q (q (q (q (w 0x2d1e2098acd072a 0xabc54182b914e9 0x2ccc2514a758fca 0x2d2e07b84189693) (w 0x2d3629186890ddd 0x26325a7c0651319 0x2d4620a803101b2 0x2d4e21d843f00d2)) (q (w 0x2a5c4c64b5587c2 0x1c9221cc43913ee 0xf3c397897912ee 0x2a5e2288b3492f3) (w 0x2cd628f851d11a9 0x151a5abc9550b95 0x2b4c29f4b598a26 0x157622885670aba))) (q (q (w 0x157c35f85f90a7d 0x1f8c2ae86b70862 0x1f9417684510262 0x1fdc4c587730f26) (w 0x1ade2e283150e1e 0x13a42038b310b85 0x1adc2d187f11596 0xc54596870f0fee)) (q (w 0xa4c58746b78fd6 0x16fc2ec85dd0a62 0x1fea598c59103ea 0x2cb45998b310d6e) (w 0x144c2fd46b7862a 0xc543f487f51316 0x1e4c57689788bf7 0xd0c5a4816d0bf6)))) (q (q (q (w 0x17ee599849f0fd2 0x17642ee8a8f1509 0x127c2fd87fb0b22 0x1fcc18a8b2d1666) (w 0x16fa2fdc7eb0d6e 0x101c20c86b78546 0x168c3f88b470642 0x127c4f187f71662)) (q (w 0x144c56d87e292f3 0x1fcc24f87f502da 0x278c3878b4912f2 0xc545968b330bf6) (w 0x164454a85d895b7 0x25e456d87fb152b 0x2ccc2fd89e30e1e 0x10fa2fdc315165a))) (q (q (w 0x4a422049798252 0x16442ec4adb867a 0x2ccc5aa85fa968f 0xd645a245fb862a) (w 0x2d161ec84149667 0x2d2615785790b7d 0x2b125adc2a50829 0x4cc59c4b5d8af2)) (q (w 0x17d42a64b3988a2 0x11442184b5f8602 0xa642ef4b618262 0x177c14c859896c7) (w 0x1c6c5424b658bb2 0x162c2228afb0bba 0x844c34a85862a 0xe3c10480cf07be))))) (q (q (q (q (w 0xe343f1842f0866 0x1fcc25483430a06 0x26941f186290ae2 0x124c362896b1266) (w 0xc541fa858b150a 0xeac3fb87af0fce 0x29cc53442098fea 0x104c20a8317020a)) (q (w 0x24d421a49878756 0x1f943c9813d118a 0x261c1ec8b678fc6 0x1fac1a187f50756) (w 0xc7c18683de930f 0x33c2f886910d5e 0x10bc2198021009a 0xd5c59046af913e))) (q (q (w 0x12b41f785071592 0x261c3f9871b0c52 0x8243fb87f91502 0x104a104c7e90fd6) (w 0x261e217831707b2 0x2da64998b21913e 0xdec2834b6b92d6 0xf3456e82fe96db)) (q (w 0x2b762a98551048a 0x15b417982130a11 0x113457d85df0ee6 0x8742934b6f888a) (w 0x2dc6281852789fa 0x177c16a8add0fc9 0x235a5b9c4450a6a 0xf3433d872f1246)))) (q (q (q (w 0x15441d1855115ba 0xbcc3f28b0f09d6 0x2bec2ef858d05aa 0x11343b984450a6a) (w 0x63c15c8b2491af 0x13f43f287510dd6 0x144416a84a901de 0x2bec2ee8571081e)) (q (w 0x235c18a858b07c6 0x2b76222844d0ee6 0x1f945bac189128d 0xb542aa8773048a) (w 0x17642ed837f08fa 0x261c1c64b778a6a 0x124c362896b1266 0x13ac1168b0e930f))) (q (q (w 0x261c1d185510aaa 0x251c16d87e2930f 0x1dcc12287e50312 0x177c1bf847d0aaa) (w 0x14d45bb858d130e 0x261c2ed4b798686 0x1aa635483de96f7 0x124c06783a9074a)) (q (w 0x2bc4491842f0866 0x2dec28884fd0dd2 0x15c42ba84a904e2 0xc541fa858b07c6) (w 0x16843f88add16f2 0x1fdc3f387ef0686 0x15b41ab850696f3 0x23825b7cafb16de))))))) (q (q (q (q (q (q (w 0x12b42b68a0106fe 0x177c2c6898696f7 0xde41bd8a0111c2 0x2dbc5bd8507067a) (w 0x1c6c31483e3062a 0x1fdc3fc8b790fe6 0x1fec3f587e90412 0x261e010831e8413)) (q (w 0x2de61d5838f113e 0x8225bdc9230925 0x1a42104c7ed1652 0xf7402680210be2) (w 0x10cc44f838f16f2 0xc521eec3ab085e 0x177c23ec47b08fa 0x29d414d85da96fb))) (q (q (w 0x1f9417f830105aa 0x91412e825b161e 0xe8c1d685550e5e 0x2bb43c94a75892e) (w 0x10ba5c0c43316ff 0xc5c499841707b2 0x151c34e81050de6 0x1c6c3f983430b5e)) (q (w 0xeac21287510a22 0x141c19e842e882f 0x2e0e31484ad07b2 0x2e0c3f983431701) (w 0x2e1655584969703 0x1fc45c0896f0d8e 0x1fac1d584170b42 0x2bc45768432970f)))) (q (q (q (w 0x12a43c984fd0dd2 0xd0c2c583e30ae2 0x1c6c29a87f3062a 0x2aac53a46e98a22) (w 0x1afc4b7867d0d8e 0x1ba42d087f11702 0x1fac3f48b870fea 0x1fec59487f70ff2)) (q (w 0x16bc5508b788dd3 0x1c6c3f983430b42 0x18a253ac4210a22 0x1fdc5428aa196de) (w 0xbf433e86a4950b 0xd0c2d085b316f2 0xb543f28a850fe6 0x1fdc3fa8a750bbe))) (q (q (w 0x1a3c246848f088a 0x1f9c3f784490c76 0x2bd253ac421083a 0x2a82542c58b07c6) (w 0x7dc0934aa18a6a 0xbf41578b731506 0x2bec2c68b0f05aa 0x14d42ef87e505e6)) (q (w 0x2bb62268773088a 0xe3c1c685a1130d 0xd0c576867312d6 0x2a1418a8aa10fe6) (w 0x18ec3b9868f14ea 0x1124247848d089a 0x2ca43fb86e9088a 0x108420e84250ea2))))) (q (q (q (q (w 0x1fb43f387ef0412 0x1fec3f587e90ff2 0x1a4406785f08413 0x10bc21980530042) (w 0x14045208b79113e 0x2a743f984e30686 0x1ebc3f385110e36 0x69c58d448f8756)) (q (w 0x1a2434786d716f2 0xf6446446e98c76 0x2bb612d8b0e9543 0xe3c1c6868f130d) (w 0x2bd6210848d0c76 0x2aea58dc18f05f9 0x2dbe3148abb87b2 0x1fe43f9859f0fee))) (q (q (w 0x2dce3fa83ab0896 0x106420980dd07e5 0x2e1e376852296f3 0x10625c4c3d90861) (w 0x5b455b4b8b820a 0x122c1c582091702 0x2e3659487f70852 0x1fdc20b85a10fe2)) (q (w 0x1fd41d587f91652 0x2b1c2898b72882f 0x1fd41d587f9082e 0x2dce06783de882f) (w 0xc545c7c3e30829 0x1b5a5c8c1050a6a 0x33c0d383df0d5a 0x269452e842f09fa)))) (q (q (q (w 0x1ab62e487191266 0xd0c3568b910ff5 0x1fdc288871b0fe6 0x1c5619387149723) (w 0x18a41ab83ef131a 0x2e4e256850715ee 0x2e5612283010fc9 0x124435f85550cfa)) (q (w 0x1fdc5c68b810746 0x16ac5c887f10b66 0x10943a884170b42 0x2e0659487f9083a) (w 0x2dce52e8b73085d 0x261e1c789870719 0xe8c2488b950aa9 0x1aec33e86a1130e))) (q (q (w 0x1a3c3558b730d7e 0x1ab428c863b0622 0x2e041a187e70fde 0x1fc45c88b930fe6) (w 0xe2c2d085b30b56 0x1fdc20e84210852 0x1fe421287511652 0x1abc5204417882e)) (q (w 0x123c5c187f30686 0x1fc44b58933134a 0xeac24985a10d8a 0x1fdc3fc87af0fce) (w 0x1fea247c4171652 0xfe418a85c90a6a 0x2b92248c51107ea 0x1c6c5c946ad895a)))))) (q (q (q (q (q (w 0x8406786d88d5f 0x10cc21784fd009a 0x24cc4d2838d071e 0xd0c24986c512d6) (w 0x13f42548ae48db3 0xc5438c8535134a 0xf6435483f50922 0x1fbc219842f019e)) (q (w 0x124628887f70fce 0x824344857f0b91 0x12540d3816d0dae 0x275c363871909fa) (w 0x124435d896f1266 0x122c3fc87e70fde 0x1fdc3f886af0fe6 0xea41d285110852))) (q (q (w 0x1ebc3f385110db2 0x1abc3f98343082e 0x1fd43fc85a10fe2 0x10a459487f7091e) (w 0xc344c344918716 0x179c355868f07be 0x13401080cf0012 0xe341c78433085e)) (q (w 0x124c362896b1266 0xab426684128043 0x2c3c1578a8304e2 0x136c275825b0b6e) (w 0x1b663fc85510aaa 0xfe455686c90e22 0x10bc06783d90d52 0xd0c3f387ef0866)))) (q (q (q (w 0x10a43fb86af0fe6 0x125436289330716 0xe941d6872f1556 0x124401083a30752) (w 0x1fc435787f30686 0x105c24787f50b42 0x1fe41c587af0fce 0x8659487f70852)) (q (w 0x1fea067c4ad0a0d 0x2dc220bc44b14ea 0xd0c57a869f13be 0x105c2a186af0fe6) (w 0x1b5c2d087f1034e 0x108434286890dda 0x1fe41c587e70fde 0x112459487f70852))) (q (q (w 0x105e01084470896 0x2b72247c3e30ae1 0x1fec38d87f30686 0x74426b44918896) (w 0x29062c5848e8d5f 0x105c2d084910fe1 0x1fe459487f70042 0x2bec2c583148923)) (q (w 0x112c3fd88d70922 0x105c59487f70042 0x12463fc85a10fe2 0x235e138858d0ae5) (w 0x248c24c816d0411 0x1ba427185470df6 0x144438d87f30686 0x122c1c587e70fde))))) (q (q (q (q (w 0x112459487f70852 0x105c010844b088e 0x1fd41d587f90b42 0x64c3a844e38922) (w 0xbfc17e889d0572 0x12643f286d10cfa 0x8242ef816d05aa 0x1114214848b0ff2)) (q (w 0x11343b9844b0ff6 0x12443fa83ab09c6 0x861c58021082e 0xe34028801d0be1) (w 0x6243f242098722 0x12461788b0e882f 0x117634286c108b9 0x141a271c3eb0c51))) (q (q (w 0x2632360c52b06a6 0x10ec22083ed0286 0xe34028834a8dd3 0x40c53940518722) (w 0x42453f4a7595aa 0x2a0e1f58b5294ff 0x11143fc859f0fee 0x263256ac0210fd6)) (q (w 0x17cc3704add87da 0x173448f849495eb 0x1f8c3c982dd0302 0x249424a4afb8fca) (w 0xb740c08b2985fa 0x16b43f187e50f26 0x2bee3fc8ad515f6 0x2c742bc85350db1)))) (q (q (q (w 0xd9421d8b7706f2 0x1254364871112a6 0x138c3f287930302 0xcf459f46c987d6) (w 0x1b144b589530876 0x1b243fa83ab0926 0x1fdc1f58afb0ff6 0xe2c2d0859f0fe2)) (q (w 0x2b5401087eb0ff2 0x1b6611482128d93 0x27c256ac52f0629 0x41450f4afb8286) (w 0x10943a8859f0fee 0x1fe401087eb0d92 0x7e602081f88043 0x1672364c2db16e9))) (q (q (w 0xdec57b4b1d8532 0x10625a9c4ad019e 0x24ac0b24b71864e 0x2dd618b84d096e7) (w 0x241e12b82b7120d 0x17ea5bbc51d0a8d 0x2d125c0c49f0792 0x2cb43f64b8d81ee)) (q (w 0x14d45b240218042 0x2e365c68430965b 0x26c25c8c5f30e05 0x11a418a49b1848a) (w 0x2e563b98b9388da 0x141c28783851681 0xabc2bc85bc9683 0x19f44aa82fd0b9a))))))))) (q (q (q (q (q (q (q (q (w 0xe8c24b86d10d8e 0x19341064af395e6 0x168c3f8420d8c6e 0x2bce2748af2972f) (w 0xb9424b891f0b9d 0x28ec3fa4b9988b6 0x2e525cdc3a30756 0x19341a2820b1732)) (q (w 0x156c31b8a4309fe 0x173c0f1821f0afa 0x144c2a3854b0b92 0x1b144d287af0fde) (w 0x1b1c4aa86cb1336 0x170a105c445092e 0xf4a150c4d30542 0x154c2a881ed15da))) (q (q (w 0x156e5aa8a0e868b 0x84a326c52b0a0d 0x141c287853300ce 0x1c344aa89ce95db) (w 0x16fc4c6862b0af2 0x3dc151810902ca 0x4a457684cb0832 0xd4c21d844107da)) (q (w 0xb745aa8a0f062a 0x273e3f287fb0fc6 0x168c3f887e50302 0x1e4c3f687f70042) (w 0x4245b84b998fd6 0xfb4033898c973b 0xd4c21d84410a1e 0xd4c18a4b9f862a)))) (q (q (q (w 0x2e8e2058a0e9743 0x15425d2c4e91596 0x2e943f84ba78a56 0x2ea63fb80210b46) (w 0xbf25cac1751729 0x2d2616e85cd1692 0x2cfa5d5c7e50fc6 0x2eaa21bc33d086e)) (q (w 0x1b44363867d12aa 0x1fec5ca8b3f892e 0x2ea43fa83ab088a 0x1e4c5cc87ed0042) (w 0x7b45874b998fd6 0x154c2c985c3045a 0x14a447084e90bbe 0x26864d085de9753))) (q (q (w 0x2b543864bab8a62 0x2e7c37483ed028a 0x2e845ce843b0882 0x1fdc5cb80211662) (w 0x2e644a98b990fd6 0xf845ad4b318fd6 0x13a450785c309a6 0xd5456e84129733)) (q (w 0x136c5518315062e 0x2d543748a0f067a 0x29c087816895bb 0x2e7e16e82fc821f) (w 0x125c22d8add0ee5 0x843fd83ab173a 0x151c26d855a95bb 0x2aa456e86cb1336))))) (q (q (q (q (w 0x845cc87f50756 0x2b760a0843e8ab7 0x1ba41aa898d07da 0x1fd4289855a9743) (w 0x156e01087fb1732 0x156a5d6c2dd05fd 0x1fdc5cb87f3095e 0x2cc43c987ed0fd6)) (q (w 0x2ebe27482a08ab7 0x2ec620c82a509a9 0x10ec21f835516a1 0x2ece13589ba96a3) (w 0x59c16782790122 0x19f431985f905fa 0x15ac1348bb2976b 0x227c1c884f90122))) (q (q (w 0x2ca27cc5170756 0x4140ce856b808a 0x1bfc27c83170832 0x95c0978bb50d4a) (w 0x8cc3f2889d0fc6 0x15e42c982d5161e 0x145c12285d90bbe 0x1fbc2a3854d0a22)) (q (w 0xeac01087af0fce 0xab227cc7730fda 0xbf416782af04ce 0x106426687e505b6) (w 0x18cc2fc8a5501ee 0x4a437e87e30cfa 0xd54220806109f2 0xf641f6898d008e)))) (q (q (q (w 0xc545d0877316a2 0x2e745aa84db09da 0xa8401087ed1552 0x168c3f88baf0fea) (w 0x12bc3f987930fee 0x1fac2ad80211662 0x164c15f85bc89f3 0x2e5410587f48ab7)) (q (w 0x1fdc0108b9b1732 0x2e5c3fd87f3095e 0x2ec42e1420b8fee 0x13e44a9820a8dff) (w 0x1e4c3f687eb1662 0x13e61a98a628417 0x128c3c9816d139d 0x2e5c010820b0fd6))) (q (q (w 0x1c943c949cf8fee 0x4a42a386fd0c66 0x283c397844109b6 0x17ec18983cb06f2) (w 0x127c1d184a302da 0x273c3f985130042 0x1fac5c087f50ff6 0x11842fd49cf8416)) (q (w 0x82c3f589cf08c3 0x298e082819a939f 0x1e4c3d883170832 0x177c220812902a6) (w 0xf2c1c083790e5e 0x127c1d184a302da 0x82c3f589cf08c6 0x2cfa0a9c20b0bf6)))))) (q (q (q (q (q (w 0xb7457987f50756 0x1fc455487e30fca 0x1fdc01087930b46 0x1fb40a987fb0896) (w 0x273e5c681648417 0x266c2e482650a8d 0x99636389550d96 0x1654598c2bf0b7d)) (q (w 0x2d4614c859a967f 0x1b143198933139d 0x177a4e7c4970da2 0x2e562988b8d85e6) (w 0x170c2c9837f0689 0x2ea42748acb0aa2 0xd16010838b0a52 0x12462ee81f50921))) (q (q (w 0x2c3c5ccc4ed1561 0x1dcc5ca84910b26 0x273a248c445089a 0x1e4c3f18aa9027a) (w 0xd143fa83ab0922 0x82c01087ed02a6 0x154c0f685c2868b 0x49a248c52909de)) (q (w 0xd145cb49cf8082 0xc4c2fd43458fee 0xdec25885069553 0x17ec5c084e90a56) (w 0x2c16582854c9753 0x2c0c5d9c4cb0a0d 0x10a45bc85fb155e 0x845548a0f02a6)))) (q (q (q (w 0x7042cd4bb5868a 0x2ed45dbca1509e2 0x2aa40108a0f1752 0x2ecc3f84ba9868a) (w 0x17ec2978b030b46 0x10a45bc8ba90fee 0x2ece1a28aa902a6 0x2c3c504852f1341)) (q (w 0x1fc45cc85fb0c22 0x2ecc2dd85930b46 0x841a28aa91752 0xbcc58743458fee) (w 0x1dc29e49a185e2 0xf94189898d02c2 0x104c5bc8b9d0812 0x13f42b184350252))) (q (q (w 0xc5c3798933134a 0x10a42888aa30a8e 0x168c3f887f30686 0x177c3fa83ab0fee) (w 0x111422687731342 0x1fc427684e909b6 0xf725d4c7f70b46 0x1bcc196896b1266)) (q (w 0xd0c5518547153a 0x1b2c5c243dd8756 0xfd45bc4a9d8d42 0xcb44c3868f0c76) (w 0x2c844b786c70926 0x145454e889f062e 0x1fd41d58ba907ba 0x136c2d187f109d2))))) (q (q (q (q (w 0x10a43d787e70fde 0xd143f983430fee 0x8410587ed02a6 0x13441d18b2287bb) (w 0x14ec2ef468f8aa2 0x2e644d08b0f062a 0x16ec3f885910b26 0x111422687730b46)) (q (w 0x82c3f681530fee 0x2a724c3c3dd0042 0x14ec2a8868f0746 0xc542c98b99161e) (w 0x1b12347c5bb0b22 0xeac24b8a9d16d2 0x1f940c7868f0fea 0x12bc2e182c50ea2))) (q (q (w 0x54c1a287f30686 0xf74010820b0fda 0x82e3fb8b97130e 0x127c18b83a30d39) (w 0x1fd428987d916f2 0x283c2fd84db09d2 0xd143f983430852 0x82c554802102a6)) (q (w 0xf763fb8b970ff6 0xe344b586f31141 0x2de41d183cb062e 0x1fd42fd8611093e) (w 0xd0c21484db09d2 0x2aa40a983450fe6 0x1a3e01083dd0416 0xe3444e88bb0d49)))) (q (q (q (w 0x5b41d183cb0fea 0xc5c4dc849f1702 0x2ec42fd86110fca 0x12bc34785c3055e) (w 0x54c1a287f30686 0x2e5c1ee80210416 0x3dc59e41538fee 0xd165bf84308417)) (q (w 0x17721eec2dd128d 0x111422687731342 0x1a761ec84348d1f 0x11142268b950ee5) (w 0x22865258ba68fb3 0x2cc245dc3ab16dd 0x96c39749878b12 0x2a761d183ad0aaa))) (q (q (w 0x1fd42778b0f16de 0x1c6c45dc9871176 0x840a987fb0896 0x26d64da85cc9547) (w 0x1f943a8818f1522 0x170c2bc82af058a 0x112c5518a918b76 0x15da551c7fb0042)) (q (w 0x138c3f54b2187e2 0x54c3f68aa31647 0x14c43ec88ba9547 0x7d42dd8987161e) (w 0x2a8c59185850fda 0x22b23ecc02102a6 0x10bc3f1818f05ba 0xb7457948ad8fca))))))) (q (q (q (q (q (q (w 0x2a8e49284989177 0xb141ec88ad0ea1 0x54c2df8571055e 0x1bca456c44b0042) (w 0x144c2a38b2396d6 0x2cf622583430756 0x2a7455d838b1549 0x161c18a85390896)) (q (w 0xa3c4c38b0f115a 0x2cf43fa84e909de 0x1fcc1a1802102a6 0x1b3424b48ad89b6) (w 0x26c64d884fc953b 0x22b42258a910041 0x14442ed48ad8ff6 0x266c17e854705aa))) (q (q (w 0x125c36886cb0cfa 0xb143a887e5031e 0x105c3b94a91855e 0x2a424d0c9a1082f) (w 0x16ec26d85bf0756 0x2a4601081530b0a 0x1afc57382d51649 0x10bc3a887e50bb6)) (q (w 0xc541ec82c50a6a 0x13a41478a410ae2 0x1fcc1a18a910fea 0x16142df82af0b76) (w 0x1a3c0108153115a 0x54c456858503ea 0x22b63ec87ed0042 0xc36273830d09c9)))) (q (q (q (w 0x2a461c2837d0875 0x1fd42b8851316b9 0x2a945cd84e90996 0x1fec3f9838b09b6) (w 0x105a55dc413088a 0x25ac21b89f10286 0x125c2e48a750e32 0x11142dd82650af2)) (q (w 0xeac1f584151506 0xc5220bc7fb0a26 0x29d651d843786fe 0x29d4147829f0aed) (w 0x1fd42dd85c30b0e 0xfac20a8abb082e 0x840a987f31506 0x844a98a828043))) (q (q (w 0x54c3ec88ad0fd6 0xeac5ac40218fda 0x2c3c1638a72882f 0x22b61ec8aa48fb3) (w 0x176a059c0790165 0x12b41504a738a6e 0x54c387802094eb 0x54e1728b388043)) (q (w 0x134255dc943172d 0x20453e44d18642 0xe8404b89a294fb 0x1364257835d0732) (w 0x2c7c2df8acb054a 0xc845bc8419080e 0x1fdc2d187f1159a 0x2c9611582129347))))) (q (q (q (q (w 0x237e19188df0831 0xc5259cc5911429 0x25c4c64b3d880e 0x10a44d14b5d8132) (w 0xd225b4c0210fd2 0x7521a4c9590d26 0x176a5b5c4ef09d2 0x1f663ec89a10a62)) (q (w 0xe8c04088cb092d 0x1e4c1cc83a115ce 0x3dc082835b0ea2 0x2e741f68419131a) (w 0x168c3f88acd0642 0x232e3fb80210fd2 0x2686205840711b1 0x1fb254aca950629))) (q (q (w 0x232e5b487eb1196 0x2d1e4a98b470629 0x250c46f8b4f073d 0x1b342a54b4f8642) (w 0x2e065c9844096d3 0xc845a780dd0831 0x232c5954b4f959a 0x2cae031839c9197)) (q (w 0x19325c2c35d0a1e 0x38421c464d869e 0x10e61ac88d90882 0x17ca2bdc57b0b99) (w 0x2e0a5cdc25504ae 0x9e42c14b838e36 0xbf412b80cb174f 0x251c12a88b3119a)))) (q (q (q (w 0x1f8c3f2879305ba 0x19f42ac87ef1192 0x138c3f586d10c66 0x233646587fb0fda) (w 0x2e0e3148b8314cd 0x2ea60828aa10829 0x23343f58ae70ea2 0x232c3fa87ed09c6)) (q (w 0x138c5d487ea919b 0xcf41ce4ba98fda 0x2b9c5d487509763 0x1fb446684951196) (w 0x1b84381830c919b 0x152c0f1821f0be6 0x2d3a186c2890a8e 0x12f418686e18746))) (q (q (w 0x266c2ac87af0fde 0x25542e485cf0d96 0x1fec186c5130d8e 0xfac1a287ea9753) (w 0x2ea4147857107b2 0x24cc4aa85c90af2 0x843f486c50d8e 0x2ea63fd87f30a26)) (q (w 0x1c06344870109cd 0x1fb44668ba91559 0x1052466c7f51196 0x232409e83d90416) (w 0x1fac3c987e31556 0x2ea6368863309c6 0x12542df81f50fb1 0xd123ecc5851752)))))) (q (q (q (q (q (w 0xf6453386c51266 0x2c1c18a4345959a 0x2afc5a7872f0782 0xfac46487ea94cf) (w 0xd14147857107b2 0x1f642c280210fd2 0x1fb446587f9119a 0xe8c5a78a148fb3)) (q (w 0x843f487d90926 0x232c3fc88cd0b0a 0x2b9c51647d98fda 0x2c7c3a8835b0f26) (w 0x3dc01087e9020a 0x23263f583eb14b6 0x1e4c57388b30fc5 0x296c07b81050ea2))) (q (q (w 0x1b443198aa10fda 0x2ab401087e90fda 0x232c3f688c90fda 0x1f6454080210fd2) (w 0xc345c187f28fb3 0x1fec3fa86c51266 0x125a186c0210fd2 0x23265a783a314ce)) (q (w 0xc3601087e9061a 0x87c466cb9109cd 0x152c14483fd09c2 0x144c2e785c90a8e) (w 0x1ebc3f78b6f0fe6 0x266c3f887fb0ab2 0x1ebe36389550d96 0x173c3f285451759)))) (q (q (q (w 0x1b4433e8a930fc6 0x2aac3d786c712aa 0xff438045458ff6 0x144c57042898512) (w 0xfac3f9828f0ae2 0x1fd42a287eb09c6 0x232c3ec830d0ff6 0x151636389550fda)) (q (w 0x26343d7c35d0739 0xfbc5684a2d96ba 0x237c516872e94cf 0x2aac24b83a30772) (w 0xf8c2c38570945b 0x2ab61a883149527 0x1cbc4c68b5d073a 0x125c1d183b911be))) (q (q (w 0xa242e44abf9556 0x2a4c55f42898b9e 0x1fd45338a2d051e 0x1fa418685450ff2) (w 0xc3646587ed0042 0x843f483451191 0x161450a88cb0fda 0xc363fc88cb061a)) (q (w 0x1fc41a2c3211715 0xd3c45c45458b42 0x10942a287509173 0x1fa43ec830d0a8b) (w 0x1342186c7ed0042 0x13a45658acd0ada 0x18a455087ea8fb3 0x23e2271c7ed09c6))))) (q (q (q (q (w 0x1cbc3c9817f1456 0xe743f58081012e 0x26344fb835113e2 0x2a4c18a83bf11be) (w 0x299c3f184e3051e 0x232c18687d90fda 0x1c5a271c0210fd2 0xc5428583bf11be)) (q (w 0x18a41f783e30e36 0x1c6e2748a748e2f 0x237c4c6835d0e2d 0xf8c485862907de) (w 0x13ec16947178c52 0xccc354828901a2 0x10c4219849707ee 0x24e44b789550d8a))) (q (q (w 0x4f447c862b114a 0x25c397879302fe 0x27c41ce87eb0102 0xc544fb835106d2) (w 0x299c549898d0fc6 0xa3c2ac87e70fde 0x1fe438b87f30fb2 0x843f488df0ff6)) (q (w 0x1fce54983148fc7 0x1c5c14787e3077e 0x1fe401087e90fb2 0x1fe446587ed09c6) (w 0x7b42ab44e3861a 0x238420286288fb3 0x18a414787708c53 0xefc5478315159e)))) (q (q (q (w 0x176a314c5851596 0x14d45878555045a 0x29042b983150516 0x7d42df8717051e) (w 0x138c31485851596 0x1fa418688cb0ff2 0xd9c1cf44e38042 0x242a1b3c3211286)) (q (w 0x18a65668b4f07c6 0x1c5e01087e91502 0x13ce500837d09e5 0x138c18687171195) (w 0x138e5bf8a7c861b 0x126238bc37b1419 0x23262a387e38d9a 0x1fc4465c4e909a1))) (q (q (w 0x28362cf85a30ff2 0x2cca1a3c34709f9 0xac5b884b115da 0x110437483230742) (w 0x2e8418a46e986b2 0x2d5420c84d9005e 0x12bc2d187f10642 0x116c3b984450dd2)) (q (w 0xc343fd844b0fd6 0x1fdc01087e90fda 0x23641df89b68dd3 0x112c3f584450872) (w 0x843f487ed061a 0x8450687e88873 0x1fdc3748439095e 0x111454144398ff6)))))))) (q (q (q (q (q (q (q (w 0x112c3f584390dd3 0x10e63f6830d0ff6 0x2b723b9c1d309ad 0x268c3fc47fb87e2) (w 0x2b324d1c7f70b3e 0x2836190841901ba 0x1fa2516c2a50b7d 0x2cb24d1c0211346)) (q (w 0xac5b84a758626 0x11041d08061131a 0x111446c835907da 0x843f48321061a) (w 0x263403083a094fb 0xc54017834d128a 0x13645aa8a0d0832 0x11141908a7d095e))) (q (q (w 0x1fa421c89a3061a 0xe0418a498d8042 0x1fdc4c68b969347 0x82e1058a5a931b) (w 0xe7c35480bf16b9 0x12141d183b50e5e 0x82c45286c50932 0x1f9c3f783d90856)) (q (w 0x111c224898d0ab2 0x1fa419087ed061a 0x138c1cf40bf8042 0x2d9a105c3210fd6) (w 0x10ae1d187eb067a 0x82c21584e30741 0x1262105c3210fd6 0x82c45286c50dc2)))) (q (q (q (w 0x1fb401087e9017e 0x16f205fc7f50fd6 0x2fa105c4ed0586 0x263401087e90c52) (w 0x16140fa868e817f 0x1fc42d087f90857 0xc3421c898d017e 0x1fe205fc7eb0fda)) (q (w 0x843f4842b0a8a 0xc343f5898d0872 0xc3205fc0bf0fda 0x2fe05f898d0dd2) (w 0x2fa186c6cd0a99 0x129a05fc7ed1556 0xfbc209442b8292 0x138e07f81208873))) (q (q (w 0x2aa42a2c149093d 0x16f601087e9017e 0x2fc2de84770bf5 0x121c1bd8aba8b7b) (w 0x2aa40a4849f0b7a 0x16f605f80210fd2 0x2fa2fdc93705a1 0x2aa40a4849f08c2)) (q (w 0x2fc2de80210fd2 0x118438787f688c3 0x184424f4461817e 0x1fa455481490b7b) (w 0x8623080bf0042 0x121205fc4051549 0x10c2230c3b916d2 0x3740d446298266))))) (q (q (q (q (w 0xc8c20c402f805e 0xf7622583dc8d1f 0xffc14180c501d1 0x10c40f082210226) (w 0xbf417f8151029e 0x1b1433e86271266 0x18fa074c2db0da2 0x784110837307fe)) (q (w 0x251a110c151029e 0xe421ffc2ed08b6 0x249c5d6463f92d6 0x12b428746e18896) (w 0x1c3e17285ce8dd3 0x27ca397ca891759 0x12cc2db47eb8bea 0x109415c8b288967))) (q (q (w 0x1fbe327823e8fdb 0x1fc609a81390be1 0x1fd615982e705f9 0xb9c17e82850b99) (w 0x91c12585ec931b 0xb744e38bac94fb 0x4dc09d85ee9503 0x11dc2398314826f)) (q (w 0x1b22541c49f08ef 0xac417e46c9889a 0x11ec4f34a8985ae 0x25ee1e6897a93cf) (w 0x2a4e123824b036d 0x291452381f70b85 0x64412786e0948b 0x2aa606885829543)))) (q (q (q (w 0x2aae22080e10875 0xe3a55dc935085d 0x34c0b14abf92da 0x7dc01340d382be) (w 0x8c42ef4ad1817a 0x12b45a14add845a 0x8b42aa4ae1819e 0x2bb6098816695cf)) (q (w 0xe720c3c1870ed9 0x272c4f64b0f8136 0xe7a4e5c2e5134e 0x10fa191c3230132) (w 0x2e8c2dd4b1f92a6 0x2cce5db8a0e965b 0xbe209802f0831 0xe6232bc6570481))) (q (q (w 0x8144764b439216 0xde41e948ed93e6 0x2d564e382fe969f 0x10da5b3c0db0359) (w 0x10de2218441080a 0x15da472c3ef11c9 0x8644dd4b6987d6 0x9643f58bac96df)) (q (w 0xb6c0c282fe8fd7 0x21941e3873a96ff 0x141a5c1c251049e 0x1402592c50f164a) (w 0xc8426c46e58dca 0x2e5e21b839c9723 0x26ee0e581c91375 0x126e4f986cd0935)))))) (q (q (q (q (q (w 0x17742ed83850901 0x2e8e12987309743 0xf5a5d4c5e50a99 0x10625d9c39d06fe) (w 0x193c11e4bb58642 0x2ede19084d68c9f 0x2eb25a8c5d516a1 0xe8c5d84bb9849e)) (q (w 0x2ef627484d29777 0x2efe25384730291 0x2f06284837d0a1d 0x1caa4d6c2511359) (w 0x1cda5e1c0890126 0x2f165e1879b010a 0x23225e3c3af0a99 0x2afc24c48c98756))) (q (q (w 0x5fc3994abf8756 0x1dea5e4c81b0f2e 0x2f2e400879b025e 0x20343d3812f0f0d) (w 0x2f3e22d8494979b 0xe3a5e8c52d0a11 0x24c3cb4bd38756 0x3c3784bd5902e)) (q (w 0x3c3da4bd78026 0x1b4a5ecc0150026 0x2f6e00a800f0026 0x3c00980150f71) (w 0xeb41a18aea97bb 0x2f8625684d897bf 0x211a5f1c4ad09a5 0x1e325f2c3ad0772)))) (q (q (q (w 0x1d225f3c44b089a 0x1dd25f4c78b084a 0xe3a5f5c805089a 0x14a42a94bed92d6) (w 0x2fc61a1838c97df 0x10525f9c343071d 0x2cdc35d4bf587de 0xc5259bc42f062e)) (q (w 0x116c42e43e587ca 0x121a5f3cbe70efa 0x176a5fbc4a31372 0x190436d4bf98b0a) (w 0x2ff64aa866a97f7 0x2c4229ec3850a79 0x2f9c4cf4b118af2 0x2f9e28987a4933f))) (q (q (w 0x14f62ed853d0bb9 0x2ffe0c884a30f3d 0x1202600c3cb0629 0x11f41bf861112a6) (w 0x50c2204c038816 0xf2603c35f180b 0xf4a01ec33b0036 0x2643694c098626)) (q (w 0xeac24b4c0b812e 0x1ea45fc87aa981b 0x1522607c5a30b42 0x9745ed4c1189ba) (w 0x2d8c4704c1384b6 0x300c2ef4b638a52 0x159c2c14c038bb6 0xb3c0f08283018a))))) (q (q (q (q (w 0x17e452f82fd029e 0x1b44074867d0c4e 0x113409984970c62 0x1e7c0c487a10f1e) (w 0x281c21d40c58f2e 0x154a074c3eb0b16 0x1eac3d1828389d2 0x1e72503c59f0b46)) (q (w 0x3a452580c5818a 0xb541d185d50b16 0x254c06240e99806 0x1ea407485d915fa) (w 0x8b43ca876d140e 0xe8c60182d505e6 0x2b9a062c537042a 0x175606280e98a6e))) (q (q (w 0x1e943cd8bc517bd 0x1e5c2858943030a 0x304c113872b0f26 0x1e743b6837b0aaa) (w 0x11f43d183150f3e 0x1114205861112a6 0x17542ed85df181e 0x31629b81c3018a)) (q (w 0x2ac22eac0690289 0x16440fa4a0789de 0x2bf62c98b3095cf 0x2f7e5038b3197b6) (w 0x10ca607c3430f39 0x341944c158686 0x177260bc3f316f2 0xa742df4c1985e2)))) (q (q (q (w 0x2b02282c5050ae6 0x6cc1364ac1895a 0x17bc322865d039a 0xb34168801f019a) (w 0x230c331823d047e 0x306e10282fb0ce6 0x198c11f804d05a1 0x306c339804d9186)) (q (w 0x13260dc20505f6 0x81427f404d840a 0x26bc5ff872a983b 0xe241d18b0502da) (w 0x7dc0f8821300ba 0x33c28584f1037e 0x1e5c3c982510f2a 0x17324d7c4db0f4e))) (q (q (w 0x1e7c22583ab1752 0xde43cd879d093e 0x9444d7834f06a6 0xb7426d87a70f26) (w 0x1e724d7c7950f2e 0x7445ed4ba98896 0x2ffe25685710b12 0x2b841158a6f17b5)) (q (w 0x2b8625680cf0a1e 0x8dc11a81610ed9 0x1eb4288854115fe 0x308619386d2983f) (w 0x1b4a611c06b04e6 0x15dc612c32707de 0x308e256806b1846 0xf9c61080db0829))))))) (q (q (q (q (q (q (w 0x2f0418a8a2306be 0x1e52610c4ad1846 0x14245ed8bd1183e 0x12b45e083150ee2) (w 0x6fc5378540983f 0x15c42c7840d183e 0xd8c03483e31482 0x2f0418a8c210f3a)) (q (w 0x12b419e8c230a12 0x163c57043638642 0xc4c1f18a410ae2 0x6243184ae1895a) (w 0x1e5c17283ab04a2 0x2abc3b6879f133e 0x15cc14c829b02c2 0x1eb41c2879304e2))) (q (q (w 0x26b43cb46318f4e 0x7c40fb80b71786 0x2f6c0e884d309b6 0xe0429787a70c62) (w 0x1e5457083150a56 0x2744033805d0f26 0x8ac28883210f36 0xd8c28781fb019e)) (q (w 0x2b545724631895a 0x33c2568c2515c2 0x18c631889ad86c6 0x18c44f880671359) (w 0xd8e25683630a1e 0x2f6c2768bff09a5 0xd8c25680cf0456 0xcc13986d28c63)))) (q (q (q (w 0xdf435e89af09a6 0x2f04318837906f6 0x16242c38579062a 0x3094256857706c6) (w 0x30942b846318f5a 0x259a318c4ad0c62 0x2ad45ed85311222 0x12b42c2857304e2)) (q (w 0x1424282850e92cf 0xd8c4b386310422 0x161c18a4505895a 0x2f6c1088bc10a0a) (w 0x18c41388505956a 0x26b6256836312ce 0x26b42b985890a09 0x12b41b189670c62))) (q (q (w 0x1416295831486c7 0x15cc511858909ea 0x8440678bdb04e2 0x12b426c81eb00d6) (w 0x1b4a318c3631182 0x1364139896783a6 0x26be22285de935b 0x26b456ac3ef0aed)) (q (w 0x259c1b184ad0c62 0xd8c25684d90c62 0xd8c46d88c08c63 0x18c45e087f3095a) (w 0x163c24747f3895a 0x1fcc5e8850517b6 0xd8c46084d903d6 0xd8e25686310a12))))) (q (q (q (q (w 0x1062247c0690295 0xbcc2f045058556 0x10943a5463188fa 0x38e07182748fe7) (w 0xf52148c2910ade 0x283c24f856f8626 0x38420a48c1965a 0xe3c56b87a491b7)) (q (w 0x2f141d688ff047e 0x1e4e3c9872b0f36 0x259e1e183cf1789 0x288c4d6c3e314ed) (w 0x2ffe1b187a895c3 0x307e2d0859f0f46 0x190431d80050399 0x77c27286db0dba))) (q (q (w 0x6443cf4005896e 0x152a480c9010e56 0x7ec28549e193c2 0x2a7654e854c9843) (w 0x165418a4c23888a 0xde41c0850a984b 0x30a61d58498984f 0xc5255fc093157d)) (q (w 0x62449445978b2e 0x102c5a8492985b6 0x24064808bc896a3 0x1e4201ec1dd0079) (w 0xc1c3544791802a 0x1c0625d87008d53 0xffa1a4c3050691 0x12e459a43ff8312)))) (q (q (q (w 0x26ee0d089ba966b 0x27604e800b013d 0x157204fc47b1509 0x63c3f6455d85ca) (w 0x288c2ce85728fdb 0x2f264918494950b 0x30ae42683ad0e8d 0x134a616c34315fd)) (q (w 0x1ac10944f589ea 0x29a617c5090a0e 0x2bd427240838106 0x1cec1d7883e95eb) (w 0x30ce082874a9863 0x30d62848bc10a81 0x3c00980150e11 0x30e61a18434986f))) (q (q (w 0x105261dc3430a05 0x24f42e64c3d880e 0x1b9c2814c3f96c2 0x31061f083648dcf) (w 0x6ba473c8e7014d 0x310e0078013002a 0x166a622c0150351 0x18e43364c47880e)) (q (w 0x31262058b328cdb 0x17c2625c3eb0061 0x17c2626c12d0256 0x266c2a64c4f81f6) (w 0x27b42f289f298a3 0x9961328c0c8bcb 0x1732629c2530e55 0x1e92588c4311622)))))) (q (q (q (q (w 0x315e3d48c5586c6 0x316615f82c31885 0x316e2cd84070061 0x3176033806b13e1) (w 0x1d3a4a4c94905f5 0x317e0078013002a 0x1c2a51aca350bb9 0x318600a8013001e)) (q (w 0x1ec44cd84c1178d 0xebc47c813d0c5e 0x3c0d54c63810e 0x3c3df4c65802a) (w 0x1df2633c0150026 0x59c47c8c69825e 0x81437288fc98d7 0x81409787848dcb))) (q (q (w 0x18ac49c82cd059e 0x8144ec4c6d98d6 0x20fc1a1884e93b3 0x31a609e8c6898df) (w 0x2122539c5b914e5 0x3c3e34c718112 0x1db2639c013002a 0x23e263ac133027a)) (q (w 0x1b5263bc23f11e2 0x31e60098015001e 0xe3a5ebc01517ad 0x31da63dc23f0d46) (w 0x8140bf8c7d810a 0x6b41ad8aa498ff 0x225c2ba84cb01b6 0xc5420587711896)))) (q (q (w 0x10fc4ff8a1f13e2 0x13c5b740db87d6 0x10524ffc241047a 0x94417f4c8196ce) (w 0x130c0ef84e49907 0x321e049883e990b 0x322612780851311 0x9b4273865f0e05)) (w 0x4e784fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(16,46),(19,62870636630567371377090700),(23,13288923274),(24,1720455),(30,1188999232510689289),(38,124825538748690652589318155),(40,827043686533867342118183862342),(63,9334975834338937225364),(65,673463562802440916150167601159),(78,13825605775),(79,1139544310682984601),(89,53199119357155448965939336),(95,126458669998286),(98,139104395567134),(103,1094504467595583690),(105,8117414157133615882380),(106,116560246309013),(109,133606300934298),(113,133055068405939),(116,1139543210836074669),(135,47525417885100442990887960881211252750),(155,122407096840658888262115334),(163,14631010459),(164,123709286916303),(169,940939013525403965817992208413),(195,702614870398582801),(211,194621209362531),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(226,123709756711114),(230,1324114368224616454),(234,126455112851590),(244,126455716831366),(250,16712106153),(252,70124486732194071539032209),(260,8296332496021207130562548075782162),(261,136905574113449),(262,2150183021712667094620374800023562),(263,10994736881380184383498),(265,11544125578),(272,212523165492200682788326650029407069528578917757329434),(305,16107577488),(306,5050629510475226618364532559044640),(310,1378164161628233746),(314,133052988022930),(321,1121528814205984944),(324,517249969341432039186687935647780430217282),(327,15705358563),(328,16443400371),(336,136904768807138),(390,1589832797848731696),(392,14794739153262386675778),(399,1468229558448218118),(401,114363102011527),(402,127008761307271),(418,15503843481),(419,7343049349592778218679346689310730),(420,262473514573395310948597170186),(421,12175328519691929477130),(433,133606435250206),(434,8634067138824709456076),(435,8634116677870720508108),(494,309514329630174497402702397472),(495,1522279351851835410),(498,14161641619),(511,4612122915974116933661),(523,111225787599529900205940815),(533,123709286899872),(539,120410550648986),(540,16309076115),(558,2515266406971510306941989988876316),(560,34156139337730741036646417),(571,15101304989),(574,16980353181),(577,1135030266232520860),(578,12987016787981636993041),(583,119860391796882),(584,1139547611097555113),(589,2535581007247682056356713288040480),(597,14295441555),(599,16242262243),(600,16242229475),(601,62481017768964913116192491671568973864),(616,127558852821199),(625,720660062952120456),(626,13282196222757367775272),(627,4427745561524495081490),(633,76171477306278366437572811),(634,9150666051479267508390),(636,1139539913509396685),(642,1622183),(657,13429734148749316948012),(658,2515288693821595292415957181939756),(659,7383693401798483610300883088785451),(670,9335151511563211866284),(671,11585118278274758623261),(674,123709823811791),(685,139104932921525),(686,4612203982417885093917),(693,435805674616520401644369838214),(695,1080981022584717456),(701,14020088512500852293692),(705,34458075442046894512341010),(715,139104664256693),(722,213863065600102),(730,1020099166546597742856454406176),(734,16980386000),(746,111610900471954),(753,14351864145614343323654),(754,37783101309053563100954672),(755,14499438098204019736582),(756,297135835857880420980431011864),(757,14647012050793696149510),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,3023169),(763,3514655),(764,3547451),(765,1562782060006162458),(768,3318025),(770,3350797),(771,3186959),(773,3481873),(774,3514641),(775,3547409),(776,16980386013),(777,3186967),(781,3449113),(782,3547417),(785,3416349),(786,3514653),(787,3547421),(788,12765561280206010277917),(792,1139544861982433437),(793,3547423),(794,14499591230488700059682),(795,14647165183078376472610),(796,14794739135668052885538),(797,14499591248083033849922),(798,219910379552870),(799,1860030631871299598),(800,3186983),(803,3350823),(804,3186987),(805,3219755),(806,1085496717980852429),(807,1445681871819456550),(809,3481903),(811,34155991687194967395319822),(812,74957828291418468139728920),(817,3383611),(818,2580783),(821,1711498158918041660),(822,11695686131284848214050),(823,3350845),(824,80273610948675),(830,3547457),(831,3187043),(832,2028448957264014187361744988487686),(833,215512333041766),(834,14647165200672710262850),(835,222109402808422),(836,14942313105852063088706),(837,15052993570294320398402),(838,3187015),(839,13892763783),(841,3187019),(842,3219787),(844,3318091),(846,1558361475654434842),(848,3481935),(849,2744623),(852,34458075586179676921987090),(854,76171477315286115515269330),(855,127558852591785),(857,1292601819780579388),(859,16712106135),(860,2842911),(862,1121528814205984976),(864,1085496717980950733),(865,80273610948709),(868,29319808829428677921341469),(870,3023201),(871,3219811),(873,80273610948638),(874,1035908187906162790),(876,12684976266),(880,309514329630138468605683433504),(881,34156139382775536758947882),(882,32644945066125572801159182),(883,1562807901146923050),(884,1094503917571096746),(888,1089951383434608754),(891,139104597278781),(892,1080944184179867760),(895,1121523866068074694),(896,297140974714950986839901093940),(898,702641815480746012),(899,224308426063974),(900,1116972981198831736),(901,1053922586415644778),(902,1090000867430719627),(903,14020088505352482938909),(904,3449209),(905,1715904447336759322),(906,15503999111),(907,14832787659),(909,1121529914053189863),(910,2842959),(914,10551893412126692425745),(918,1085489020191482032),(919,309517654212968340240143351840),(935,684627416971264024),(952,133605831188693),(953,127558852591751),(968,98968060395688),(969,827035228849805951620799135774),(983,1058460275534053515),(984,24181431293125797785845777),(986,80273610948666),(988,80273610948672),(989,11806208973589243494429),(991,927821796849270862),(993,981864992377716826),(995,1008886590141939808),(996,1720343),(998,1562766664964194318),(1000,9335169526511208890573),(1002,109411771653769707727052827),(1004,1085495067505270953),(1006,133597307232307),(1008,1135006073687965820),(1009,1661881594719895584),(1013,309519165923712737481087778833),(1014,4464548965583463874585),(1015,1445681871819456526),(1016,123615100291544634567647238),(1017,684613670324084766),(1018,11806479223652350337056),(1021,1094495670428213395),(1099,16309248198),(1100,13429788191944845393964),(1101,7583703057),(1102,9664602161),(1103,12322934001327489499206),(1104,8892389116998885998797),(1105,11142049619144025038865),(1106,3383583),(1107,2629919),(1108,1445673074652561430),(1109,9150621011629736509529),(1110,15436726355),(1111,1292568831210160160),(1112,9150666047626010296409),(1113,10551947470165694996502),(1114,86447346669357241903620118),(1115,94017909022854),(1116,1058459725644046478),(1117,5050916748228279694518374927654944),(1118,1292568830941724704),(1119,1008859099196284955),(1120,623997044361407792359725973648),(1121,3383599),(1122,12986944725439260139551),(1123,1035947767907999771),(1124,34156139369260888915304480),(1125,1121528813870399695),(1126,2434178864865468816020628893401122),(1127,8855473062466563088465),(1128,1080943081916342302),(1129,990912324880752787),(1130,2028448957264014187371642338213922),(1131,139104530219189),(1132,1058466873409683663),(1133,10403102867),(1134,133605428519114),(1135,13960339591),(1136,1139544862318485724),(1137,116562259992721),(1138,133605830647955),(1139,111526358554691710335696904),(1140,2515288693821595256373964144181282),(1141,9039999100585275711690),(1142,309519165923712734181814820878),(1143,11806425149669892284448),(1144,2482463),(1145,8855139778499468304443),(1146,792347517355601883927392223264),(1147,13288808583),(1148,10551947470165694996494),(1149,86441775180659589822799886),(1150,11142315338119512449038),(1151,1360145914559447054),(1152,15033565217),(1153,1013423728900579470),(1154,1058470721632542810),(1155,96718677800186443045756969),(1156,1135043461982617785),(1157,132505379938511),(1158,8892366588004559020166),(1159,1364608281359892494),(1160,139104596893867),(1161,2629947),(1162,309514328670813196232205615135),(1163,995363693812990016),(1164,1139543212648366288),(1165,1139543212648120490),(1166,19647258394216945615552526),(1167,3121505),(1168,132506252337312),(1169,3514721),(1170,2892097),(1171,1445708812874547232),(1172,29319845686888028321480733),(1173,1292586425543950368),(1174,3121473),(1175,309521584070549411513952895005),(1176,707150362641645626),(1177,3383643),(1178,2892123),(1179,2842939),(1180,3416379),(1181,2580767),(1182,3121499),(1183,1134987379708313724),(1184,16980385952),(1185,127007553347786),(1186,1139531116141191322),(1187,29319845722916825407553568),(1188,19647258430254539801411598),(1189,1414228693312036890),(1190,3023135),(1191,123709353623702),(1192,3547439),(1193,16980353243),(1194,3416445),(1195,297135834677144667480610062360),(1196,14315123807345938333762),(1197,139104933011640),(1198,2892079),(1199,14698070163),(1200,1139543212446843085),(1201,16644980800),(1202,1139547611231699122),(1203,1085491219280551951),(1204,19647258394225192422604814),(1205,3383631),(1206,2892111),(1207,3416411),(1208,132506252443860),(1209,127007553347726),(1210,139104933011688),(1211,2744607),(1212,120960977616923),(1213,1139543210634641553),(1214,111610095067270),(1215,990912328639307915),(1216,1134992872366907451),(1217,1035913683047817277),(1218,1089956879381569597),(1219,16712097973),(1220,19647110820264355939139598),(1221,1080987619922919581),(1222,114859759342597481028821024),(1223,14508844000472858901004302),(1224,262466865186225991416331452422),(1225,72846340956976084891836550),(1226,14295416979),(1227,132505111175335),(1228,126454307012635),(1229,3481969),(1230,34156139261156903793066016),(1231,1135030266030686301),(1232,1103511116020621519),(1233,15906537681),(1234,3383659),(1235,94905289007684416478355482),(1236,11806208971939372072977),(1237,19647110820272602746191886),(1238,16309199027),(1239,139104060145757),(1240,109416679050661412314103857),(1241,101716705247376),(1242,37783211921949166198521888),(1243,14698569932),(1244,15101173920),(1245,2089335797133173826439968242941962),(1246,132506990542897),(1247,11142315338119445266446),(1248,19647258394225192691040270),(1249,2028463814962558657141726528421898),(1250,1418669620776599584),(1251,1445688469694529562),(1252,136347495784491),(1253,309519165923766777377276010522),(1254,129207784136843),(1255,6789163015433339715729),(1256,129207784038539),(1257,1139543212648317098),(1258,139102919475402),(1259,3481963),(1260,32644945066126123295170586),(1261,139104060407989),(1262,13355929156954310008879),(1263,3416427),(1264,111230510447942460804562992),(1265,132506252443855),(1266,1058466323049865370),(1267,1139547609218121885),(1268,131951059542065),(1269,1080943079768596527),(1270,14020088508102268911676),(1271,16712106089),(1272,133605361270938),(1273,13577366650333239574576),(1274,127007486197902),(1275,114363102093451),(1276,15101305051),(1277,133605764063437),(1278,702630265642000443),(1279,3367548648892260790728930442054176270729756678),(1280,1117025214578606288),(1281,103915929870492),(1282,115462613680263),(1283,16712081577),(1284,123709823811787),(1285,58828167438379),(1286,15503843475),(1287,1135044011537268948),(1288,16711614569),(1289,16710967353),(1290,136905574187238),(1291,34156139261147557071765518),(1292,1085491219147604166),(1293,133605428519066),(1294,13577312604388663763017),(1295,16309248150),(1296,1139539913039519898),(1297,133605831123122),(1298,1094498968963555482),(1299,1058466322915647686),(1300,11584965138294637936671),(1301,1292586425544015904),(1302,136905573589143),(1303,27808651491856696322809878),(1304,86441553675596823252877329),(1305,1099011915513651410),(1306,139104597278893),(1307,11806479192865420607517),(1308,24181431311140196295327758),(1309,76171514199766513923891408),(1310,37782916774058281973399612),(1311,9003002016999626956948),(1312,139104530219221),(1313,13356005721448725102666),(1314,136902553567369),(1315,109413823348873),(1316,1121528813870252208),(1317,132506252378321),(1318,104576031414278396255133725),(1319,32342381650910976496230442),(1320,1292586425275514912),(1321,29319698112917294823981070),(1322,10551803340134145040406),(1323,1121531012893655225),(1324,950372784764706954),(1325,127007687565462),(1326,12765709902292852490266),(1327,29319845736440270149648410),(1328,23879015370781403396653070),(1329,88521156255888),(1330,1139539913509298381),(1331,1990803),(1332,29319698112943136233275424),(1333,29319698112917294823981078),(1334,13577312604388730871887),(1335,132506655146153),(1336,12986944725439193096224),(1337,76473745654669618575777965),(1338,9335169527061703000269),(1339,1720499),(1340,16309264597),(1341,136905506857170),(1342,117269494144196338226946082),(1343,15503868039),(1344,37781330205425513064038426),(1345,15101198493),(1346,9298276039463032750258),(1347,15101296721),(1348,11806208973589042167833),(1349,309517654397557380915957006361),(1350,124526997282158517313830944),(1351,1121530463809020113),(1352,130306826453197),(1353,122105197422654854925770786),(1354,9335174029561348980940),(1355,4612208486017445355549),(1356,115462614106247),(1357,626471413208890032881827225804),(1358,34155991763780352531103776),(1359,1085491219147604103),(1360,309514329630138468605683425297),(1361,1445708812606111776),(1362,15436759246),(1363,13577312604388260962352),(1364,34458075581659033186435112),(1365,120960977551507),(1366,116562125742219),(1367,15906644173),(1368,16712007849),(1369,15906644180),(1370,136904701657257),(1371,1562802403186180128),(1372,240188176272891670370858786847),(1373,1589821252104241226),(1374,16309182668),(1375,279803768576604378913216659487),(1376,1099011915513651385),(1377,136905506963637),(1378,37783212016548400826384464),(1379,37783396483989137116569680),(1380,1117024664487215302),(1381,136905574195431),(1382,15503868111),(1383,1139547611231781084),(1384,70427603630808318149271692),(1385,1418702609883824188),(1386,133605830836371),(1387,129758143275051),(1388,1058456975791521948),(1389,120960976511003),(1390,139102986313901),(1391,136905506832565),(1392,16309305557),(1393,12765561280205473407007),(1394,9298276039463033012434),(1395,139104932765865),(1396,1508759207657734176),(1397,29319845686895725909377038),(1398,10551947455322220896270),(1399,1085497266528428203),(1400,3514715),(1401,5050916748228279694518374927663136),(1402,2434149150677748454006948261855266),(1403,8707921672962785788108),(1404,1012672734756945604285477224482),(1405,1094495119531548811),(1406,16980582581),(1407,4612172457219889520669),(1408,1121529914053157077),(1409,15101173963),(1410,309519165813032273038830600224),(1411,133606166667471),(1412,104576695564619044209549341),(1413,1914091971287842864),(1414,282275719461735382393766887430),(1415,7674777890846378377350),(1416,7708172377343631389729685710012442),(1417,134156726722611),(1418,127000640020519),(1419,24181431311140196295327761),(1420,1878069771875614780),(1421,11806353092076122865689),(1422,1135043461982617789),(1423,139102919475354),(1424,1094498968963268755),(1425,111527576260509947222679626),(1426,129207784521866),(1427,37783211921963461326110746),(1428,29319845722916825407619104),(1429,936862535503929483),(1430,1135044011537268957),(1431,309519165923766794971811274812),(1432,1139547606466494494),(1433,9298280542513844240596),(1434,2535581007851665260734022372622370),(1435,60147454136610015368790030),(1436,1139547611030405333),(1437,1292568831210225696),(1438,16443400396),(1439,16711852213),(1440,9298240006267967611082),(1441,1085484072322023622),(1442,1228883),(1443,1139547610761879756),(1444,940931153109499728499986358304),(1445,1622039),(1446,2271899778577775247328590166507564),(1447,1008921229322182800),(1448,134706416558269),(1449,73450951463264434129682638),(1450,19647258443765338347929626),(1451,1878069771875745852),(1452,13577366650333239771216),(1453,14094377127),(1454,932325396946477102),(1455,34155991687204313848217632),(1456,12765709898993713274909),(1457,1139543212648267957),(1458,9335169527061367455956),(1459,98416425255046),(1460,133605831172274),(1461,1121528814004134022),(1462,1062978719844114637),(1463,16616688737389691836617105506075492358),(1464,15503376519),(1465,29319845686869884500394006),(1466,127558852821063),(1467,13577366650333038248013),(1468,133055538430150),(1469,1932097572630626384),(1470,139104060145821),(1471,11806208973588706598929),(1472,120410080518298),(1473,67707557569739948162424879),(1474,1058470171206344843),(1475,14610325769466728251436),(1476,1558361475721682970),(1477,1622169),(1478,1139540462862180509),(1479,16309198998),(1480,127008761307302),(1481,14832853149),(1482,1139539913106366621),(1483,986402131404865678),(1484,16711999657),(1485,123616834470152191827386402),(1486,1892487),(1487,11806479192865622130720),(1488,76473561110659443088392348),(1489,648580472641036335),(1490,9298280542513911357661),(1491,34458075464564892649193490),(1492,981853444753825822),(1493,1139539913106604205),(1494,11806479192865622065184),(1495,136905372786914),(1496,114363101986891),(1497,72543814313632103021019278),(1498,15503843478),(1499,127558852665510),(1500,96718677547955175890878481),(1501,113808983597131),(1502,1121528813870399654),(1503,1013431426086076573),(1504,129207784546474),(1505,79170139185167),(1506,113259361722383),(1507,13577312602188029493265),(1508,1932097572630626336),(1509,113260167282715),(1510,131951865233435),(1511,12987070831177165439005),(1512,1085496717980573866),(1513,12322934001327489499150),(1514,113253993013263),(1515,1089970077414260850),(1516,98967590600762),(1517,98967590600734),(1518,98967590600768),(1519,1139547611097038878),(1520,1094503917571063974),(1521,1094503917638443174),(1522,1080977166776803345),(1523,1053911039865626654),(1524,9150287705671201398812),(1525,1008892084679827514),(1526,1860030631871332366),(1527,1139543212648366256),(1528,12322906976431257542726),(1529,12322906976431257542670),(1530,16308682899),(1531,9298172442926768193692),(1532,1139547611231781052),(1533,2957607),(1534,1878131345130750012),(1535,129208119345182),(1536,123709286916241),(1537,139104060317884),(1538,990912328102027403),(1539,1058466873409249419),(1540,1008923428546789520),(1541,932325396946477086),(1542,12987016787981905813536),(1543,981843547941068830),(1544,13577348635934797389872),(1545,1085466478122246174),(1546,12765628834750780792858),(1547,8929260079450714431694),(1548,1139544860908757149),(1549,155186539809360769894013406616960666820642),(1550,13355929156955920621615),(1551,15771574302),(1552,129758144315435),(1553,66797320966296613190762528),(1554,136905641001141),(1555,129206643695786),(1556,12987016787981637378080),(1557,9298086833846011830353),(1558,37782916841612276182507549),(1559,129758144512172),(1560,8265069165717538734161),(1561,10133684248),(1562,9298240006267967209642),(1563,1116991675178483832),(1564,12765628834200420999194),(1565,13355924648408021327914),(1566,16443416726),(1567,309520072064724675183499272221),(1568,8634067138824910782668),(1569,124806650757288),(1570,6641602578041531351174),(1571,1135041812513841332),(1572,76171514217785311083938013),(1573,16309248135),(1574,123615100178952994481725446),(1575,1012654900665982928595003260938),(1576,1914091971019407408),(1577,648580472037040158),(1578,133606165790750),(1579,127001244287006),(1580,136904432885932),(1581,1135041812513587335),(1582,133605361016971),(1583,810742502202212376),(1584,1053941280395296874),(1585,2292167328366708793777896890294289),(1586,810742502403670154),(1587,927840490828922958),(1588,981870484633411611),(1589,86446239585456102966550542),(1590,38884340828257813667862648739894386702),(1591,8265123242997524987979),(1592,8929151935873978343439),(1593,1008905284121591904),(1594,85768014356507),(1595,225322920576877649162462814222),(1596,1035926881885814886),(1597,24181431311148993462222862),(1598,225322920576877649162462814225),(1599,264948488215770193770485899281),(1600,115460734533766),(1601,11806425149670160719904),(1602,1621361843598065703),(1603,8265069139324829949967),(1604,19647110815760756311769105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197e4f5889d1045 0x2e405a81ef04c1 0xbb42288c3e8e07 0x17ee2fd8432987f) (w 0x168416b82b31835 0x11140af4c8b8b3e 0x4f40428166991b 0x32461028c7c991f)) (q (w 0x2c6a649c4530d11 0xb9c57c4b1b8572 0x2dde1d88b7695f3 0x325622b84530d15) (w 0x324a538c42114e1 0x7c0e64c9388ae 0x126264bc23d047e 0x151e1da85470672))) (q (q (w 0x115c22983ab1385 0x27b44f985470896 0x19ec4aa899b1246 0x144c17f86750cf2) (w 0x17b43208c969387 0x14961ba85249933 0x2aaa64dc44b092d 0x1a4418f4c9d86b2)) (q (w 0x2f2264fc5f10d23 0x17344da87210b66 0x16b42d58b289793 0x2b6c2814b299792) (w 0x2f2633189a505a2 0x328604b835b0739 0x2e1a651c1390bc5 0xd3c2854b878c6e)))) (q (q (q (w 0x142a653c52b194b 0x129a654c52b06a6 0x11cc6004cab878a 0x2f1a656c4a70946) (w 0xccc3544caf84b2 0xf642bc8b269963 0x32c61fb8cb0964f 0x2c42659cb011495)) (q (w 0x5aa588c95512de 0x326a0b5c2d11276 0x91417f4cb58772 0x741998680996f) (w 0xdcc02484030182 0x59424a84970b9a 0x1c640a8814f02ce 0x198c31285f71246))) (q (q (w 0x4bc22d82cf0cd2 0x112c5b9404985ca 0x13ac5f740c1827a 0x100e35c8a4c86e7) (w 0xee42a546258e4a 0x32ee2c285dc9973 0x270265ec3a30d79 0xe1418a4cbf8126)) (q (w 0x328e09a8ca29983 0xc52661c4210925 0x16444854cc58a6a 0x33261228240998f) (w 0x332e047808b0bdd 0xc54666c58b0bb9 0x33462948554999f 0x2c42669c8f1047d))))) (q (q (q (q (w 0x2e5a66ac44b027a 0x335e28789d100ce 0x335266ccc931525 0x2b8a66ac13d1296) (w 0xc4431e4cdb8686 0x89c118850a99bb 0x1344e1850099bf 0x19cc4d282050a26)) (q (w 0x13616e825105fe 0x270e2aa85390629 0x270c670c3cd0629 0x339610282cc99c7) (w 0x1c040da827f169a 0x173c2e6837107fa 0x19d4199866312aa 0xbfc37083dd0ce6))) (q (q (w 0x2e9a673c44b05ba 0x33a616882cd019a 0x2e2675c0f71165 0x71c1564ced80f2) (w 0x33c625688d699df 0x1522679c4450bb9 0x8c6514cf58b62 0x33e604988f899ef)) (q (w 0x2c82586c0cb1619 0xd0c4ee4b2184e6 0x12fe25f854893bb 0x128a67dc4c30481) (w 0x19941684cfd8332 0x323a332c20511fa 0x216a515c44b1456 0x135a67fc8950896)))) (q (q (q (w 0x187c09f4d01862e 0x23c412145eb8bd6 0x2c44315461f82d2 0x341612789c09a07) (w 0xbba683c3b30d15 0x1740b0466d8cda 0x342e22585cc9a13 0xc52686c0851239)) (q (w 0x8b41414d0f86d2 0x93c6864d11846a 0x1cdc1d587409a1b 0x23c09b4be597ca) (w 0x2d465a885be9a27 0xf1c277825d0aad 0x34060e38d009a2b 0x5a268bc2b5036d))) (q (q (w 0x4c6324d198126 0x346e16385be98cb 0x14bc6524d1d8b26 0x1041648124994b) (w 0x347e07981248593 0x1852690c5370aa9 0x221a691c0fd0bce 0x2a4a692c88d0a52)) (q (w 0x2244e04d27826e 0x2c2c3174d29849e 0x2a9e1288aa69617 0x1b3655386cd1819) (w 0x3032695c25117a9 0x2972186c3ab061a 0x112c39c4d2d8686 0xdfc1e94d2f8e8e)))))) (q (q (q (q (q (w 0x2ea65d487ac9a63 0x34ce3c382ed111d 0x2bb269ac5111615 0x115434544038806) (w 0x18cc5764d3788b2 0x20f4099877a9a73 0x97e0f8825e9a77 0xb4269ec2cb047d)) (q (w 0x19a417f823b8476 0x13a42e14d3f8cf6 0x178c0f285ec9a83 0x33b612d8cec83cb) (w 0x57a6a1c35d00d9 0xf1c6764d4580f2 0x309661285be9a8f 0x16fa6a4c07b02b5))) (q (q (w 0xbcc6a24d4b8b22 0xe24069848e9a8b 0x3536077815a81a7 0x3b408f4d4f88d2) (w 0x35461278c90823f 0x354e0a181410f7d 0x21226aac9c9110d 0xb044e74d578b3e)) (q (w 0x185630a80fc939f 0x356629882f317f1 0x172a6adc2771525 0x1c405a4285850a) (w 0x34e069815e9abb 0x357e0c481910e51 0x16fa661c3a91985 0x22026b0c2c70b12)))) (q (q (q (w 0x144c4234d638896 0x30344464d65908a 0x3c00a87049acf 0x16843d147058026) (w 0x1be26b5c7ab1ad3 0x35b6009800f002a 0x21443e0882d11a9 0x21c441a88d49adf)) (q (w 0x111c3454d718fa6 0x222422588549ae7 0xbdc119815a9aeb 0x35de0ba87768467) (w 0x1dda514c2051451 0xb146a04d79889a 0x35f630989589af7 0x17226bfc44d1499))) (q (q (w 0x89c63245c9927a 0x34e435f4d8183e2 0x35fe6bf81751b07 0x36163cd8c8f0e6d) (w 0x361e226892b15d9 0x36260ba817f0e51 0x269a629cc530f4d 0x22543c587ab025e)) (q (w 0x2ac1c44d8b9022 0x23f442240ab815e 0x81444140af9002 0x360c5844d8d901a) (w 0x36240c3872a9b07 0x20040498794830f 0x2e8e5d1880c9b13 0x29526c7c5a310f1))))) (q (q (q (q (w 0x2ff42aa4d9182ea 0x7ec2888a1697fb 0x364e0b8877e942f 0x1d520bfc17f1455) (w 0x1d2a0bdc18102f6 0x1d2a515c181031e 0x1d643ad875319f2 0x4c00787c29b2b)) (q (w 0x10944254d97802a 0x10944084d998eb2 0x18cc307810e9b37 0x1dac2128894821f) (w 0x366e6cd87529b3b 0x21326cfc45b0f15 0x1e1a6d0c77b08b6 0x22526d1c88f08b6))) (q (q (w 0x8dc05b4d9f9b3e 0x369e01d81169b4b 0x125c6cc83ab1161 0x173a6ccc48b092a) (w 0x2c926d4c84d1aca 0x27dc3844b2586b2 0x36b63c889649b57 0x106a6d7c529185d)) (q (w 0x104426c44cf899e 0x204c09e885c89b3 0x36ce1be85549b63 0x5821b3c3671286) (w 0xdfc23f4db58252 0x20242d088109b6f 0x1ce409e87309b73 0x36ee0b48165010a)))) (q (q (q (w 0x36f60838109035d 0x36fe2cf85a110f9 0x22426c5cd8b110d 0x50c21e4dc18b46) (w 0x37162cf87449b87 0xeb43a14dc78e86 0x361441e4dc99092 0x1243c54d859002)) (q (w 0x20e43ed8875112a 0x23e442b40499022 0x8144444dcb901a 0x301c42d4dcd9026) (w 0x2254222844b1b3e 0x2b261908ac89b9f 0x37066df8dc110fd 0x212a6e8c59f1119))) (q (q (w 0x168c43d4d579aae 0x210c2d188489ba7 0x1b141d68bec9bab 0x2b342038b7897db) (w 0x3c6224dd78642 0x4f441e4c458026 0x5a40b280931b12 0x2fae5f588029bb3)) (q (w 0x1c222cccc3d0b31 0xc5c2094ddb973a 0x153426083909bbb 0x1dd409888029bbf) (w 0x378e0a087089bc3 0x9046f2c4c90721 0x1bf4379895112d6 0x37a61298bc71bcf))))))) (q (q (q (q (q (q (w 0x75257dc35f15f5 0x22cc3be40338066 0x101c5664deb94aa 0x7440f884d29bdb) (w 0x37be0d5850e83e3 0x2232487c90f047d 0x1e1a65cc7451972 0x215a6f8c7290772)) (q (w 0x168442d4df393da 0x16844434df590a6 0x31c663887429bef 0x2a6a6fcc1f70089) (w 0x12dc57a447188e2 0x2bd625c8b4c9537 0x14925a6c4b9170d 0x64c65645258972))) (q (q (w 0x34360be8d0c970f 0x322a644c17d1911 0x5dc0874c8b8362 0x11c62c58470821f) (w 0x361a671c25b19c5 0xeb41c7417582ea 0x1ce422687289b0f 0x8ae1158c649bf7)) (q (w 0x2bb26fec1330f19 0x21643c4808502e2 0x29526ffc7a90e86 0xebc4764e0182de) (w 0x1cec6c9879e9c07 0xc5c5a54187830e 0x138426f88d49697 0x126024886891ab)))) (q (q (q (w 0x18a255ecabd1549 0x198c49982cf1626 0x1ec426482409627 0x380e1298e029b27) (w 0xb94702c12f059d 0x253e4a78c009c0f 0x1292704c9b90629 0x33aa705c0f7129e)) (q (w 0x40e64ceb8c66 0x69431a85830c86 0x12d425c8c1c8003 0x87c13d81d90002) (w 0x23f451482d10486 0x277c3298001840a 0x4f4315862f1272 0x76647f87a4834b))) (q (q (w 0x12d643085a110d1 0x113460689351829 0x31a43ce48ff8266 0x69467c4e0d98ea) (w 0x6ac61a4e0f8126 0x257e083895e986b 0x1e5a708c5a10da9 0x672515c17b1456)) (q (w 0x384e05d80b700e2 0x90a0c6c18d0e65 0x10fa695c23d1a56 0x214c3c183eb0286) (w 0x1fb41ee83ff088a 0x21ec3b082dd04a2 0x36e42d08881103e 0x385e20585749c2b))))) (q (q (q (q (w 0x386620a8489054e 0x299c5158e151c21 0x22aa708cdc10042 0x122c7088e158b42) (w 0x386e16e880e9c23 0x214a70ec5a1103d 0x41444083dd143e 0x38741288db90b42)) (q (w 0x35a60c08d689c3f 0x37040108e1d1c3e 0x50c5c04e1f9c22 0x388e2d0887a9c43) (w 0x112c4da4e1f9c3e 0x16cc2d582dd10a6 0x22022d5cdb90b42 0x35a42d58e258b42))) (q (q (w 0x41420a83eb1c3a 0x16ae7088dc11c3e 0x1102708c1070f71 0x5a270fc35b12a6) (w 0xeac04985b5114a 0x251418a45b584a2 0x193e32782fe928b 0xae445988a711dd)) (q (w 0x16846b5876110a6 0x16d44214e279b72 0x389c2d087a31c3e 0x3dc01085ab1c3a) (w 0x19f447745b5820a 0x17c41da8d729c53 0x109407c8499092a 0x19ec49188c50762)))) (q (q (q (w 0x214c15c80fb11de 0x21b445587610f46 0x389c2d087cb1062 0x35ce02380210916) (w 0x1eba3f1c7e30a99 0x11f46a247af812e 0x64c0388e278e06 0x38ae1d188cf012e)) (q (w 0x1f8c36885b11c51 0x210a714c2510932 0x1e0c71483ab1c56 0x38b601082510d92) (w 0x21e45788d3f0cc9 0x38ac3d784311306 0x20241d1848d119e 0x15342fa88ee9c57))) (q (q (w 0x38be12885af0b66 0x38bc1d58e2b1085 0x4f4716841507b2 0x168440487a310a6) (w 0x8470e82511ae6 0x251a715c5ab0b6a 0x38b6222846f1306 0xcf41ad8abf1085)) (q (w 0x38c61288e2d0882 0x251442183ab1c5d 0x1e8c718841507c2 0x16d47158e1d0b42) (w 0xc522dac0210b56 0x389c1e0847d1a9a 0x38726a6c071012e 0x6343aa4d699ad2)))))) (q (q (q (q (q (w 0x16d66b485b4831b 0x168436a8a671b7d 0xbc400a45b58b6a 0x10423e8d4502ba) (w 0x35dc3cb4d4581d6 0xc5411880aa9aef 0x2e405a870308fa 0x27c1d188cf0326)) (q (w 0x1e0c6b98dbf1c52 0x1a412888530d92 0x1684404806100b6 0x16ac01085b51c3a) (w 0x10ec1f58dbe8d93 0x1a412886c91c5a 0x842da8e1d0b42 0x27dc42145ab8b56))) (q (q (w 0x16ac71783a30756 0x16d470e80210b42 0x1b2606c88da8b57 0x16ac2da85a10daa) (w 0x16ac0c08d6a8b57 0xfe41a445ab9c3a 0x35321a4c4330862 0x16ac71145b58326)) (q (w 0x4f45a28a5e8b57 0x1d844c187ec8e07 0x10fc082844508de 0x17b2467c3eb143e) (w 0xb5c00e80950c0e 0x303412c825704aa 0xc0417e88b311f2 0x24cc33e86330d8a)))) (q (q (q (w 0x25609e84310d7e 0x181e18085b10a99 0x206246dc3e30ae9 0x6043b64d4d9af2) (w 0x1e6a6b9cd770312 0x10fa6bbc8170302 0x6043d14d7988de 0x30e440b4e27903e)) (q (w 0x1b4a715c8211032 0x1fb2716c7b90302 0x1ebc3a24e3185b6 0x125c42583a30772) (w 0x221c4918dcf181a 0x22545d6804d0cf6 0x373e12888751072 0x1ebc719cd5505a1))) (q (q (w 0x19cc3a2884b0cc6 0xbfc1d183b90756 0xb6c22681331252 0x38d640887f904a2) (w 0x16d4078847d02c1 0x235c648874500e2 0x94414788871482 0x44413888d0ff2)) (q (w 0x32e22dac8111b82 0x7ec4cd850b0a22 0x1d146478c7d0c5e 0x266c3508dde9973) (w 0xeac67c80930c5e 0x22e423e8cce9bbf 0x16d41ae8cb9012e 0x212c71a878b1b82))))) (q (q (q (q (w 0x9444088dcf1bbe 0x223443f87f9104e 0x35540388d428b6b 0xb44040874503f6) (w 0x229433188f9191e 0x16d416a82ff0ce6 0x1eac09e8ddf1096 0x94442d8e350f16)) (q (w 0x209c44687f91022 0x31ea2dac5ab10fe 0x35543d583ab0126 0xcf41ad835f1096) (w 0x9446e085b513e2 0x16ac413888d0ff2 0x32e65338dc08b6b 0x16d62d585b50e12))) (q (q (w 0x2a32142c28505f9 0x10c418a893306a2 0x2a3620a83d907c6 0x3dc5178bbb16e5) (w 0x20443d5813d151a 0xb5c46a4a8d90b6 0x266c17f854d05b2 0x2e265c4841491ab)) (q (w 0x2dcc36280f71266 0x18ba667c3ab181a 0x2356452867311aa 0x1eac5468ccf1095) (w 0x4a442d8dc100c2 0x333e2d5888d0b6a 0x1d1442588e313ed 0x35541288c7d1bbe)))) (q (q (q (w 0x1eac408887f0ff2 0x22546e0828f1482 0x16d442d8ccf0896 0x350e2d5888d104e) (w 0x22d238ec71d17e1 0xc5446a83e30f92 0x142c4fb852f0746 0x1a443a88390fb6)) (q (w 0x33e245ac81100ce 0x22d442583ab11aa 0x21d441c87db04a2 0x1fe43d5885b1022) (w 0x112c44a8dc11a86 0x216c66784470892 0x223441385b510fe 0x1f246c848b58b56))) (q (q (w 0x370433983eb114a 0xb6c446825105fe 0x50c3d587f90f16 0x16ac4138811116a) (w 0x1b2438447c98b6a 0x16d62da85ab0f92 0x16d43e4c1810f55 0x2caa2d5c5ab104e)) (q (w 0x93c47e45b580d6 0x1f463e88314916b 0x112c46ac2dd1651 0x333e48587d09657) (w 0x21e46b58e0f1086 0x207c59588811482 0x846a1cdb90b42 0xa3c6e085590b56)))))))) (q (q (q (q (q (q (q (w 0x1c0c67586d09b9f 0x24343e84ceb892a 0x36bc2b684131bbf 0x23843c1858b172a) (w 0x377a71ac445089a 0x41420a841907c6 0x35ac71a8ceb1156 0x168440f8b2b1102)) (q (w 0x373c6e0848b1b72 0x22d439348ab8b56 0x9cc56a48b58ec6 0x6b44e98a8495ab) (w 0x33ae0d781ab037a 0x22ac6e7c5a110a5 0x274c1148dae9157 0x33663fa8cd89bbf))) (q (q (w 0x370271ac3ad0e61 0x220250dc8ab1436 0x36e42d0881f11aa 0x286e50d84451c6f) (w 0x286c2d088cf103d 0x1dda467c8ab1b82 0xbd250dc82908b6 0x350c2d54e398526)) (q (w 0x373c010828f0ab2 0x358c4294d439b82 0x35aa6b1c5a11c6e 0x1254368863302ca) (w 0x105407b81051c2a 0x6b4034843b088a 0x4a424583eb16d2 0x37041478d4311ca)))) (q (q (q (w 0x386421d48e5919e 0x142c294852b07d6 0x33ac03480670286 0x23942d588cf0916) (w 0x233c36488ab1b82 0x6440c787268d93 0x304c0c08bdc9157 0x1eba467c48b1202)) (q (w 0x35a436448e5878e 0xd7c1478ae48d93 0x350e21f844308de 0x32826b4c77108fd) (w 0xd7448d4ca1878e 0x339c44381fb112a 0x2141278c91121e 0x60443a88390a86))) (q (q (w 0x225248dc7ab027a 0xd4422583151482 0x23941ce8a8d051e 0x246c3a283c7012e) (w 0x216c2ac87ab0302 0xeb46c9491b9022 0x2a360498181049e 0x87c125827b1551)) (q (w 0x23f41688a29086a 0x21d44438d550686 0x1fe40498811027a 0x24e416e8cd4843f) (w 0x142c19e8a6084f7 0x8fc12081fb0992 0x25ec55e4aa98126 0x22546928aa9048a))))) (q (q (q (q (w 0x1d1410f84f704f6 0x24e44b78653151a 0x212c67c862b0c5e 0x216c408813d1236) (w 0x60443f85ab0a86 0x1fe438488270f56 0x87e6e085590d92 0x1e2c264812f14c1)) (q (w 0x28940498d430c3e 0x3dc1478d551096 0x287c19e835f06b6 0x21fc3fc83eb13e2) (w 0x6046e0821f1022 0x1b2438488270f56 0x41c50f421f9972 0x28d417a85dc8ff3))) (q (q (w 0xd6421b8a269237 0x142c66f8212944b 0x162c46d4a278aaa 0x2a36032839e91b7) (w 0x582554c5871429 0x2e3c0a44abd81e2 0xf961f284149923 0x48265cc3550875)) (q (w 0x3541564d258812 0xd6c4fb844081ab 0xbc0d78b909a87 0xd92017c321141a) (w 0x381c4004a0d9972 0x135a65cc79b0ef6 0xd7c21d4d938a0a 0x11c40a44e1586ca)))) (q (q (q (w 0x2d021dec3c3077a 0x38663b88ae50e2e 0x380a624cc491429 0x272c4014e038112) (w 0xf9c1b249cb90aa 0x62c3b24e378626 0x6ec61a4e3b8e82 0xbb44f64c35835e)) (q (w 0x1dd4405880d1026 0x38fe1f18aa49c7b 0x2b3450a4e419602 0x38da721c4050816) (w 0x35c0784e4593f2 0x49c14a80f281af 0x14a457b40f18242 0x48638e8c1481e7))) (q (q (w 0x22244268c1510b9 0x1c766fe885c852b 0xb421b0c37b06c1 0x37cc42a49c5938a) (w 0x25bc14a84311be7 0x78431c4dfd92aa 0x263410b84bb0d56 0x17341fc83df175a)) (q (w 0xac20c43df85fa 0x33e44224639805a 0x19cc10288a510aa 0x30b2355c2ff1502) (w 0x205c4148c2d8a26 0x208c3bb88191042 0x1db461687a69c8f 0x30b63ce879b0f4a)))))) (q (q (q (q (q (w 0x1ca2724c0d107bd 0x10c2394c17d02e6 0x16844214e4b827a 0x1ae472548439096) (w 0x30246db4e4d9166 0x20f463f87369c9f 0x31fe41f879b108a 0x20826bbcd77107d)) (q (w 0x2062728c8630302 0x4f40904e538302 0x205c0c887368243 0x3242c14e55907e) (w 0x78412a82791caf 0x2eb417e88b3059e 0x1c8c33e86330bf2 0x205c09e82dd1b52))) (q (q (w 0x1e6c4208847107a 0x2b8c49e89ec9cb3 0x218c637879f05ba 0x396e40d8865109e) (w 0x1e92729ce530f39 0x11dc7234e5d9ca2 0xd0c63a85fa9c8f 0x1e740b9877c9cbf)) (q (w 0x1d540b787969cc3 0x814010416f8eee 0x1d22732c5fb1cc7 0xb942fd4e6782f2) (w 0x39ae1a18e698266 0xf7441183ab0935 0xfe428d88cc87bb 0x173c0f087d310e2)))) (q (q (q (w 0x26345cf89ed1a16 0x144c3ea43f985ba 0xf741fc882313da 0x19f460a8343085e) (w 0x1b144d289330da2 0xf7624a86c712aa 0xfe640c82dd1be5 0xeac24dcb7b0e41)) (q (w 0x39625bdc85707f2 0x1e5a6f9c84d1aee 0xd0c1ee8ae31656 0x396624a86c51266) (w 0xb7416880cb07bd 0x208409e88b31c96 0x255472c87a50f9e 0x19f431985f91266))) (q (q (w 0x125436886c50d8e 0xeac24d89ec87bf 0x126e16e81810f4e 0xeac57189350925) (w 0xd0c24d88230f2e 0x122c5bd83df1cba 0x215c66d87a687bf 0xd0c3ea8c148937)) (q (w 0x2c223eac9a51266 0x202c3ba8e3d127a 0x1dc424349359026 0x24f65a984ad070a) (w 0x1ce410282dd1a51 0x2c4a584c8551032 0x2e7c4da86730af2 0x16b461f4cdb85ca))))) (q (q (q (q (w 0x1d64082841507b2 0x30fa71ec84b0572 0x170c2bc84e9115a 0x336c1578e3d0b7e) (w 0x1dec69d881702e6 0x336e426883d0f36 0x340a71ec2051cbd 0x5cc6368cf904ce)) (q (w 0x38f43d287850126 0x340e01082dd18ea 0x8272cc44519b6 0x1ddc1728e5f9c7a) (w 0x111466d8e591042 0x269c49d8c6a9cb3 0x5cc0108c690126 0x1e7442a88190efa))) (q (q (w 0x39662228cdb1cb2 0x111444489811cbd 0x336c72c885d1052 0xafc6214cdb888a) (w 0x13bc2b682270b7e 0x2804283850b0aaa 0x1274557837b1142 0x2a942028bf7090e)) (q (w 0x1caa450ccdb127a 0xb742fd8d29027a 0x2b8a66dc2050686 0x336c3cb88f90d72) (w 0x93c3554cdb8686 0x208439f813d05ba 0x2c245e28cdb0f4a 0x2c264a58b108d57)))) (q (q (q (w 0x339a450c4771141 0x1f742174cdb9656 0xd0c1028ce50a06 0x1f764d289330cc6) (w 0x1f74431883319b5 0x19d44aa85cd0976 0xb742ac8bad0ce6 0x2245f6849699b7)) (q (w 0x16245654bed875a 0x1d740c5873a9cb3 0x89c12f48ab9156 0xe1428585550aa2) (w 0x97e202871708fe 0x205c39b824f18fd 0x228401089010d56 0x2ca442546ab888a))) (q (q (w 0x1ae460a4c7f907e 0x1e7c59587aa9cbf 0x218c13d862a9657 0x2cac63f8e0f19f2) (w 0x31fe01082dd0ab2 0x39b625e84451476 0xdfc23f8b0118fd 0x228422284bd1cda)) (q (w 0x8466d8c6698ff 0x91412e825b130e 0xdfc1c285551402 0x31fc147877108fe) (w 0x1aac4508543088a 0x18cc69f88f898ff 0x4f472586bf15e2 0x841028cbe99b7))))))) (q (q (q (q (q (q (w 0xe142aa8cbf848a 0xa3c3b8847f06fe 0x20f4594885b1176 0x31fc427879d10aa) (w 0x31fe450844505ba 0x18cc736ccf90041 0x4f460a8e6f8d7e 0x205c3cb88211ce3)) (q (w 0x31fe2228c7f1032 0x16043448a931835 0x1eac66185ad0afe 0x173c2bc85191596) (w 0x1f7436287190b9a 0x1e643c787a50042 0x1564222879f0f42 0xb744508c7f1aee))) (q (q (w 0xd0c732457f897a 0x1f762228e51027a 0x15545008ac31825 0x1dc423f837f070a) (w 0x1aac3ee857f051e 0xb744508c7f1aee 0x49c01483288aff 0x2f5400040298832)) (q (w 0x20842ac84bd0042 0x15523eec797027a 0x4144e78987119e 0x209c1bf838519c6) (w 0x207c3b885a108fe 0x28ac0b687dd051e 0x1afc2fc89511036 0x4f460a86bb13ae)))) (q (q (q (w 0x11144108d770f2e 0x31fc355857f1142 0x1aae729884e8aff 0x15fe4508c7f0afe) (w 0x2d4c25683851ad1 0x9145fe86c68fbb 0x1cac1d686e1092e 0x233e16e879f0f36)) (q (w 0x102c2fc894b0ae9 0x173c23f8723080a 0x252e2228511070a 0x19cc33a86631611) (w 0x15541228bad1613 0x393c467813d1296 0x2f6a467c2dd088a 0x155c2aa84ef0a5a))) (q (q (w 0x16fc1578b9e97fb 0x11fc368840b0cfa 0x2ff41d1837f092e 0x1e7c59589871826) (w 0x33e2467c8cf088a 0x2cae0108673114a 0x11fa63fc245175a 0x15541bf8cc3817e)) (q (w 0x35a6450884318fe 0x20fc420882b19cd 0x150c1228c7f0042 0xb3c4898b9e98ff) (w 0x15d42df8267055e 0xdfc23f84050816 0x35a42d38c7f0aaa 0x1564467813d1296))))) (q (q (q (q (w 0xb74450857f0fba 0x244e4c38c12919f 0x261c23f837f17f9 0x35ac4898aa5080a) (w 0x233c480857f0fba 0x41401449139142 0x16844348029858a 0x6040bc88610eba)) (q (w 0x1f74467816d1226 0x1c92467c8a10afe 0x392a489c3ad1256 0x2a9431583d912de) (w 0x11144a5c02119f2 0x22842bf87dd102e 0x209a5fec8cf0f2e 0x5b451585a10052))) (q (q (w 0x233c40d881f17fa 0xa6450857f0fba 0x1f74727825f1549 0x365a12fc8a10afe) (w 0x1cb2467c25d04b6 0x233c661872d86fe 0x2ca442d825f130e 0x213c40c8e5305ba)) (q (w 0x15fc3ee84450052 0x2c046db40299142 0xe14500425f9476 0x337c396457f86fe) (w 0x39bc14a4bfd86f6 0x217409e88290302 0x1114435884d0f5a 0xa543ee894a852b)))) (q (q (q (w 0x21ac22288290302 0x21743d6884d1142 0xb746d440298052 0x11dc6164295902e) (w 0x9dc2ce48a18052 0xf642ba85830816 0x392c100826701a2 0x24cc48382d1059e)) (q (w 0x1c8c38c867d0bf2 0x205c425829505ba 0x11144208847108a 0x340a100c13d0ab2) (w 0x24c010459d888a 0x167623b859c920f 0x1aec4eb89dd0041 0x208c4108513182a))) (q (q (w 0x228409e82010b3a 0x209a100c029088a 0x272c010459d9c3a 0x1e7423b8c690efa) (w 0xa4222820110ae 0x22862ac8df28403 0x104c4b5831717e1 0x2cbc4f683d90e32)) (q (w 0xeac563494b8756 0x1e943d387ab0a26 0x2ca43638d669397 0xf7c4e5827b0302) (w 0x156416e88a11cb6 0x2b1c1ef48a1888a 0x209c41083ab0a26 0x228440b881b1046)))))) (q (q (q (q (q (w 0x105a450c559088a 0x2dec38f899b0b5e 0x215c1fc885b10aa 0x804450884f107a) (w 0x2e7a100c029088a 0x19f40b98c3f0b5a 0xf6431486bf183e 0x24f45528783103e)) (q (w 0x11dc10085a1088a 0x78408686589143 0x53c5d6898d0a3e 0x5cc3878deb173e) (w 0x1eac31986270e32 0x2c2431486bf1266 0x1e2c552813307b2 0x22341008445127a))) (q (q (w 0x228441382dd0052 0x19a42fb88b2821b 0x99c3b482cf02f2 0x10542ba80f7020a) (w 0x78472b49cb827a 0x2b1e5cf8bad1166 0x5e43a28b870ed1 0xb3c13f8ac702fa)) (q (w 0x392c35f86330bf2 0x15642bc89cb07b2 0xb7409e8b0910ea 0x2b5c21949cb888a) (w 0x1c642fc893305a2 0x147c4e585cd0e46 0x4f416e84450a22 0x22cc0bc87689397)))) (q (q (q (w 0xf6420a80f7020a 0x1c6431989330862 0x4f44e585cf0e46 0x209c16e810d0f56) (w 0xa422288a1111a 0x389c6b1410d8402 0x3032450c5a110c2 0x1eac13d81810d8e)) (q (w 0x21a4425888d104e 0x111408687dd1142 0x3862086c2010052 0x804086885b120a) (w 0x15b45a0410d8052 0x9f410d8ac68403 0x53c0a88cb905a2 0x5cc31986270bf2))) (q (q (w 0x210414a877b0e46 0x340c16e8c75185a 0x31d472382dd1612 0xa42ac8445127a) (w 0xce454d421b88ee 0xb4472482ce84fb 0x1b4436385f91bfa 0xa56606891f181a)) (q (w 0x125c450c3a90d51 0x19ec4998923085e 0x78446649058ce6 0x24145cf8bad131a) (w 0x146c1a183dd07fa 0x14662e785cd0a32 0x125c1fb83a51141 0x1c844998923085e))))) (q (q (q (q (w 0xd0c1ee85190e32 0x105c0f1827c87bb 0x1b1437989f30926 0x206c28987d50756) (w 0x1edc40b88231042 0x78e16e82e105c6 0xf742fc80c9059d 0x60435f862b1166)) (q (w 0x1e9c24d813d04f6 0x208c2ac87d310e2 0x2c2414a427d9296 0x20843d2813d0302) (w 0x9f42ac87cf1106 0x78c72d8df304fb 0x111425e821b0fba 0x4342d380290ab2))) (q (q (w 0x2a945938a1483c7 0xa423b844518ea 0x305210dc10d03c6 0x1b214ac5130b92) (w 0x11dc3bb409d813a 0x86e10d82dd05ca 0x64c09181570171 0x44439b83a30eb2)) (q (w 0xabc122808101ee 0x22cc24a8cb5092e 0x1b1c5cf8bad11f6 0x4f413d8b090c56) (w 0x205c3cd8d7705ba 0x55e222883f108e 0x9ee2d3827d1cb5 0x11fc1bd82011549)))) (q (q (q (w 0x55c13d82018816 0x4340f1821b0906 0x43450a84450052 0xb4213dc02903c6) (w 0xda4380427d9842 0xa541fe847f0632 0x20841ef87710242 0x20542ac8445051e)) (q (w 0x206c41183ab103e 0x802090c797027a 0xb840908a150052 0x120c0ab827b05ba) (w 0x169c01481e30436 0x24e466a4121821a 0x2b420f1c62b02af 0x15c2100c37f070e))) (q (q (w 0x1e9a10dc5bb0996 0x944010427b97ce 0xf760b68bad052b 0x102c1efc21b0825) (w 0x19f41ee4417880a 0x2fdc1fc83dd8e46 0x206442b8445127a 0x434014841708ee)) (q (w 0xa542f244178242 0x213c3ee83ab10aa 0x215c41e8445082e 0x48440c82dd0052) (w 0x2fdc1ee85cc882f 0x111450a8aa90af2 0x206416e802910ae 0x4360868121082e))))))))) (q (q (q (q (q (q (q (q (w 0xf7633984c10c7d 0x33a2086c4770219 0xfe412b82551842 0x17e44aa8bad173e) (w 0x125c36886c70cfa 0x206416e885710a2 0x1c5c23f83851ca6 0x15642228aa5080a)) (q (w 0x43442783ab082e 0xa40908857107a 0x17ec6e68020821b 0x1c744c088890686) (w 0x213442e8445127a 0x2b8a090c477021a 0xd0c3d68181156e 0x21ac3ee83ab1112))) (q (q (w 0x217442684450242 0xa4086888f1052 0xfe666d80208243 0x10145fb87ad02da) (w 0x11144c08aa507b2 0x434090882910ba 0x22042d08894882f 0x1d1c12c8c628927)) (q (w 0x318a24dc16d032e 0x30043a3825902fa 0x11cc3d6849b094e 0x20a442e884d082e) (w 0x4844408029111e 0x2ae43d64417821a 0x21ac55283ab07b2 0x213442e8445082e)))) (q (q (q (w 0xa4086888f1052 0x5cc73340298242 0x4862d08860821b 0x105e41e83ab10ad) (w 0x290a239c1fb18f9 0x33e43cf449b8686 0x8144e24519909e 0x211416d81830572)) (q (w 0x212c69d877b0eb2 0x16843c5451b902e 0x822e4c98305b6 0x37dc43c451b8a36) (w 0x1c7630880288bcb 0x81409982db0bf5 0x1c86431877f18de 0x20843bb88ff1045))) (q (q (w 0x10541ec8cda8f9f 0xb6c28d81050042 0x205c3bd879b1aee 0x206c39080208a37) (w 0x3654089814e8e43 0x18cc31382db05fa 0x297c35f8be90cfa 0x1542089cc750862)) (q (w 0x120426585d106fe 0xa9c46d85770aea 0x20820a7c4150826 0xf6408987971c1e) (w 0x12f42ac8021029e 0x44e222851b0e42 0x132c3c988d71825 0x1a842a8824519f2))))) (q (q (q (q (w 0xe1439689510c66 0x120435f86bb06fe 0x10641ec84050862 0x44c082814f0042) (w 0x111428d872118ea 0x44e22287211ae6 0x25ec2408405029d 0x31a44898739197e)) (q (w 0x21543ce818905b6 0x20f440c877d109e 0x1f42089c4450226 0xa3c520848106fe) (w 0x44e38e80290226 0x1c0c66d85b30129 0x1efc20a804707b2 0x1d645ce8a67020a))) (q (q (w 0x211c16d87ed1086 0x212c3bd879b1aee 0x20fc42087bd102e 0x221c7188762812b) (w 0x1b144998c150f0a 0x16cc17e414f9b32 0x30343c3888d05b6 0x1afc499867d0d8a)) (q (w 0x10541ec843114be 0x1c843e7814f020a 0x5cc3cf414f98ea 0x146e6b9881b0efe) (w 0x25628d814f0129 0x215c1d582951251 0x20f440c877d109e 0x1c742228113012a)))) (q (q (q (w 0x44e7078020812b 0x256014847d0129 0x35ac2ce81810969 0x1746711888c829f) (w 0xc52271c0eb09c5 0x2d4c25683851482 0x22b41fc46278052 0x189c6b5859d0b92)) (q (w 0x482381c095088a 0x1c0c23c88690c4e 0x1202313c0950052 0x2d4c25683851482) (w 0x189c308884e8e07 0x17241fc46278052 0xf646fa859d1ad6 0xa42228703154a))) (q (q (w 0x11f4313848b012a 0x184438143f98052 0x189c30884b48c4f 0xa423e80950052) (w 0x2546b983f8812b 0x6ea04ac02908fa 0x6745ce8201013a 0x8b448882c5070e)) (q (w 0x12045d0829305ea 0xd841ef83ef080a 0x51c2c285bb12b6 0x27601480950c22) (w 0x1e743cd8e3d0f49 0x8b40138bc518da 0xb1417a819d0042 0xa2c1bf838705aa)))))) (q (q (q (q (q (w 0x15cc2408ba104ce 0x111404e828f1482 0x18442c281f512b6 0x184428d8029012a) (w 0x9e014847d0052 0x2b6204ec5851581 0x18445d087170526 0x806202895b0b0a)) (q (w 0x636455818d1035 0x274552847d0401 0xa404a895b004e 0xa61028a4e804f) (w 0x208a04ac7030afd 0x4cc589409d91e6 0x24cc52687948403 0xae42228a370ce6))) (q (q (w 0x1dd440887fd0ea6 0x9c400880b1026 0xa2e2418bf702da 0x1e5439881310c49) (w 0x664400880b0eea 0x11145fb816d0516 0xa2e53c8483004e 0x4343a581830ed9)) (q (w 0x9c6dc410d82de 0x20a20b7c28b127a 0x200a0c1c78d02e6 0x28da0b7c16f004e) (w 0x17342bc85bf055e 0x1afc499867d0e32 0x1ff41a182ed085e 0x200440588130eea)))) (q (q (q (w 0x28ec55283d91006 0x39045fb816d1496 0x120c0b78445004e 0x1ff449a87948517) (w 0xa2c01384451002 0xd864968c828517 0xa2e013828b1005 0x15b466f8c590b7d)) (q (w 0x2a9438b85070e5a 0x24f405f8487070a 0x28521c3c16f0516 0x121c1c2838711d6) (w 0x24f455280bf0e2e 0x2fb20b7c16f0516 0x8439888050686 0x1114145c8011016))) (q (q (w 0x5bc23b816d004e 0x2a4c07d8136870f 0x18cc1808dd902ce 0xb9c24a86d10cfa) (w 0x20445948d9b0572 0x1e546c488050ea6 0x1ecc40387ff0ffa 0xfe62028e1687bf)) (q (w 0x11141c3819307bd 0x11dc12f816d004e 0x9c401802102de 0xa2a1c3c0271026) (w 0x5bc013844508ee 0x12d672f81668907 0x15fe12d825d17b1 0x189615e80ed0245))))) (q (q (q (q (w 0xc54313c4050829 0x414312857f0e5a 0x120c1c3844507be 0x5bc23b88130042) (w 0x5bc23b825f004e 0x10641ec8b3684bf 0x97c4014387882a 0x6043ca425f804e)) (q (w 0x97c1efc7fd100a 0x97e013816f08ee 0x1cb2241c0271b72 0x6041458ac30afe) (w 0x11dc23f88050f2a 0x5bc01384450ffa 0x120c12f828f0ee2 0x13fa12fc0271006))) (q (q (w 0xa2e42688451aca 0x9441d58b2313e5 0x203440280210686 0x200440588130ffa) (w 0xd861b089ec8907 0x120a186c2510619 0x5bc013844508ee 0x97e013880304be)) (q (w 0x5ba241c7dd1b71 0x97c241816f88ee 0x2f1411f4483804e 0x2a942b68a148e3b) (w 0x1e4e2058a148e43 0x261c5ec47cf88fe 0x1cb42a88cdf09de 0x11fc1bf838506f6)))) (q (q (q (w 0x1f742418027017e 0x30323e8c25f02de 0x7ec0c0823f12ba 0x1c8428687951b12) (w 0x841288801088a 0x8fa286c7fd101a 0x1432390c2511b12 0x1f443e7838506f6)) (q (w 0x1f742418027100a 0x35fa0b7c16f04be 0x97e40087951b12 0x2082241c47d02dd) (w 0x19da286c7770806 0x61439547cf8c36 0x137418641858eda 0x1f263e48868861b))) (q (q (w 0x1e921c3c343070d 0x310c6d647d1981e 0x201412f80208fab 0x200c0b787750c22) (w 0x5bc23e80271016 0x1f76308816e84bf 0x120404a830d1019 0x1c0c0c48809017e)) (q (w 0x111401087dd100a 0x2044400825f02de 0x120c01387750ffa 0x36240fd89c0812b) (w 0xdec396850b048a 0x120416a85d7142a 0x1c0c0c480bf1742 0x16143ba8611100a))))))) (q (q (q (q (q (q (w 0x97c01080270ffa 0x5bc23e816f012a 0x2563948184804f 0x9c55280bf182d) (w 0x12602487aa82df 0x16fc2ee829317ad 0x14dc18a859103ea 0x27e40b741858a6a)) (q (w 0xc3624f8ba504bf 0x6162c881850bb1 0x39a2241ca8f0bb1 0x337c2aa45d788a2) (w 0x5dc39947038a5a 0x1f7604b819a8e53 0x200440584030ee9 0x27e424f44039006))) (q (q (w 0x18a649b86288fdb 0x121a450cb51093d 0x5a2243c9710e5a 0x2140b448ab810e) (w 0x233631c802e915b 0xe42475c2ed0b99 0x101470448f39696 0x350414b8c4691ff)) (q (w 0x1c40ad49059596 0x107c211868a9223 0xd0c1028c7a9227 0x91402d856a923f) (w 0x24f65ad84d2926b 0x252e1208d010721 0xc0433988c312d6 0x1fdc3a18c710316)))) (q (q (q (w 0x1af4122825b0746 0x24f4257852d0506 0x2f5c4f187671092 0x20941578297058a) (w 0x2b2c5038905174a 0x1af249ec4e90b86 0x16445eb8a4b0a6e 0x24f42ad8acb140e)) (q (w 0x12740c2493d89d2 0x6164a085bd1496 0x257647c88a7173d 0xabc3d48087101e) (w 0x21642df816d104a 0x2fc1f084070946 0x292c55288490e86 0x61444983c3079e))) (q (q (w 0x20469c493d927a 0x1c5c5b0839d0d7e 0x1f741ce49c587b2 0x18ac4b78433067a) (w 0x41c08281650de2 0x4c44e2841501ee 0x5b43c488590f52 0x2a0c46f844513f2)) (q (w 0x24f4186849f094e 0x347a0c2c1851126 0x13c420381c103ee 0x4420a85bf0b86) (w 0x66c04d8105058a 0x11d4599430d8c72 0x127c08383e5132a 0x61404b83c50de2))))) (q (q (q (q (w 0xc360c2830d0c72 0x233420c809714c5 0x66a186c30d0642 0x2ed41cf8105078a) (w 0x1052186c30d0642 0x52450a840714c6 0x31223eec30d030a 0x24f624f88cd8c22)) (q (w 0xc3449e83c50fb9 0xac459a430d830a 0x152c18084e109be 0x22944cd86730a9a) (w 0x28c440747dd8c5e 0x1bc46e188590fba 0x104c07b8107072a 0x101c4498c5b082a))) (q (q (w 0x28541fa8b390b2a 0x20dc1d18149093a 0x6543b3816d0fae 0x65c3a1882504b2) (w 0x127643e81851116 0x16ec15784db16bd 0x127456684070b7e 0x96454183a30292)) (q (w 0xc340cb88250e86 0x1ea40c2888b02da 0x129c7218148861b 0xc360c2830d0946) (w 0x255a24ecc830041 0xc0411281db0502 0x19cc2a4824105fe 0x18bc452899b0ca6)))) (q (q (q (w 0x11dc3c447dd84a2 0x255e0b681730946 0x3dc3c482ed1239 0x224c1ea894f08ee) (w 0x250425384a31372 0x94418688490126 0x1ea44ab81851116 0xba415a85f29373)) (q (w 0x271648e89890502 0xc5c5308057121d 0x3e420c8c4d0be2 0x24c4e280f701f6) (w 0x136c3ee8dfe80af 0xb140cc85c313f2 0x11dc3c480570ece 0x24c3eb883710e6))) (q (q (w 0x222c128830d1092 0x12f42d38707030a 0x1f764dc87a912ae 0x15bc26680d50249) (w 0x6642e184190086 0x15c3b38105058a 0x1f5c41b88730f12 0x222c128830d1092)) (q (w 0x12f42d38707030a 0x1ea44ab8b99173a 0x3563ee849f1372 0x17cc64b821905fd) (w 0xac415a867d12a2 0x9446578b5f0dfa 0xc5c10441258c8e 0x3dc07c896b0832)))))) (q (q (q (q (q (w 0xabc1808c890ce6 0x1d0c09284db0b86 0x3540ca81970ece 0x26e43ee849f0746) (w 0x21cc128870712ae 0x222c2d387d7106e 0xc3442487a9030a 0x3564128021097a)) (q (w 0x101c6f48c010e85 0x228426d8aa50746 0x61444585bf0b86 0x212404980d510fa) (w 0x2212092c7a9061a 0x152427d833d0a16 0x25ac4cd89c10726 0x19e4114823502f2))) (q (q (w 0x1d9c26184c90ce6 0xb144a482fb17ae 0x49415782bf0586 0x614445809304a2) (w 0x21f418688490f52 0x8416a882501aa 0xc541c08c02824b 0x2a94203893d1666)) (q (w 0x35418681850b7e 0x6144664125824a 0xf745af420981aa 0x1d0c04382590602) (w 0x2a9450a84071802 0x5e4104849f0746 0x49415782c50ece 0x212406a887d104a)))) (q (q (q (w 0x61444587a9061a 0x49631f867281ab 0x105422083e11411 0x59c42c8129030b) (w 0x19cc07b88a5191e 0xae423b89a91912 0x5f444887670336 0x1fdc3d48085101e)) (q (w 0x82606a88251b8e 0x2dfc186c8a702cd 0x6543c483dd825e 0x1fdc042824f0412) (w 0x20946e3817d101e 0x1052104c7a901aa 0x15be08284a311fe 0x216420a83e11c11))) (q (q (w 0x19cc07b88a5191e 0x1d9c15c89a91912 0x224440787f70ade 0x3544128dc702fa) (w 0xe42104c2090f52 0x240c424463f8d46 0x5a2351c0810126 0x22944b587dd91e6)) (q (w 0x1a8c19088489143 0x6642b746a38126 0x65c23b8e0a919b 0x22940b3812f0f12) (w 0x203c18089890ce6 0x1ea40bc87f70d46 0x82446687670572 0x35444888251b82))))) (q (q (q (q (w 0x4bc18682fc91ff 0x129c0cb8789130a 0x23fc128888b079e 0x23343b381790572) (w 0x82440787f70d46 0x370444888250f52 0x8ec0b340d581aa 0xbf433988a50cc6)) (q (w 0x20943c48985025e 0x8263d487f7101e 0x20404989731091 0xb5467988928d47) (w 0xbf45cf84950af2 0x1c4433986c50b6e 0x354433862d114a 0xf841be83148b6f))) (q (q (w 0x3dc42c84151702 0x59c0b488f90252 0x1d9c21285b711ff 0x35443382090326) (w 0x1ea4407882502da 0x221466888928b6f 0x277c4aa8c1d0b96 0x69c09781670c56)) (q (w 0x29f40c9867f0f12 0xbe415985ad0ece 0x12f435185b70572 0x1f5c4398dc11122) (w 0x14443d4880f02da 0x222c2ab84db0aaa 0x16b641287f704a2 0x2f442958c2517ad)))) (q (q (q (w 0x16de0fd8205110a 0xab420a827701c5 0x31c09c80f71376 0x90c0b38169038e) (w 0x199c33486530bee 0xabc17c85b719d2 0x1ea4407883710e6 0x94444582470496)) (q (w 0x33122dbc8250fee 0x2e7c16a889313ce 0x23fc452867305fa 0x1ea440785b70412) (w 0x20943fb82511116 0xafc13782ac8b6f 0x1e43788bd7020e 0x64c52280b71c26))) (q (q (w 0x30f42df426f81aa 0x9bc0ce82c5020a 0xc8c1be8b6b062a 0x24c424839f073a) (w 0x12c443e85b70102 0x155c2d684e909de 0x1ea4128888b0aaa 0x5b406a88250fee)) (q (w 0x291c6d28bd684df 0x101c2df82bf058a 0x26522d6c4150832 0x9444124667820e) (w 0x2dc03c819c8cff 0xfde1fb86a891ff 0x18bc4cd8a110a99 0xdd42a546a982ca)))))))) (q (q (q (q (q (q (w 0xec436286f3092e 0x8c06380fc9207 0x24f60b4824102ce 0x10242e082c909e1) (w 0x2143a18315080e 0x240c45288c3127a 0x169418884bd06d2 0x105435886b50c26)) (q (w 0x42c1628105084e 0x20940c0883710e6 0x150c06a88670f52 0x42434742c98b4e) (w 0x328c07c81648c27 0xc541b489590bc6 0x2ed44078a15080e 0x1f5c41b8873082a))) (q (q (w 0x35443388250302 0x2124045808f0ece 0x1a3e45287a90126 0x2c14358ce1f1125) (w 0x1b40fd823d0986 0x1c1c038835b0762 0x1fc43c4885912b2 0x21cc70088b31946)) (q (w 0x23c04087d7106e 0x24c42480850e86 0x60407b81650252 0x203c06a8867104a) (w 0x230c34781070de2 0x1d9c2d38543114a 0x1ea404988490c26 0x89450885488d1f)))) (q (q (q (w 0xabc15882b5036e 0x240c4778c830d12 0x20dc43986730de6 0x35443388250fae) (w 0x32141d88c509293 0xc0436d89590cf2 0x3ec08880530bc6 0x9040b3823f01f2)) (q (w 0x2294461868f02d2 0x169c16487671292 0x6043eb883710e6 0x35443387a9104a) (w 0x1d9c1a288488593 0x224471784250756 0x20940c082c91b82 0xb2606a88670f52))) (q (q (w 0x24f4450836b1af9 0xc8442480930726 0x2294461896b062e 0xc0408286730832) (w 0x224421285b30ece 0x60441b88731b82 0x35443387a9104a 0x101c6878310868b)) (q (w 0x109c2df84150d6a 0x169c08582c5020a 0x109e59e85be8217 0x1124217836b092d) (w 0xdac4db885886d7 0x19cc33d89331246 0xda421382af0602 0x35443388250302))))) (q (q (q (q (w 0xe421b5c41507b2 0x11146a146b58126 0x1bc420a83e11216 0x24f642c895f0c26) (w 0x125c042810f0da1 0x1bc4650893d0e86 0x20940c0885912be 0x354085876710ce)) (q (w 0x21cc3d482c91116 0x24f63098345106e 0x38a4a4ce4b101d 0x38e2df82ad0b26) (w 0x178420385b91325 0xafc5eb853705e6 0x112c3c4889301c6 0x24f44a48445089a))) (q (q (w 0x1ad4424861303aa 0x354433896b1266 0xc5c20a83d9140e 0x1a2434384bd0832) (w 0x1ea4164888b06d6 0xd142d3883710e6 0x164c10a8bd681c7 0x2be42df85f31126)) (q (w 0xbfc15782b1056a 0x17863eb88730602 0xa462df82910559 0x16e462385370aa1) (w 0x254c51a493d8746 0x15c1dd80a31bfe 0x21cc29b86310f12 0x19cc45287d7106e)))) (q (q (q (w 0x1ea40c08a070bc2 0x222c06a8867104a 0x3ec10385e280af 0x214644823f01f2) (w 0xe4c27d823e840f 0x148c10383bb0126 0x24f402b88930512 0xabc15f8bd7042a)) (q (w 0x255424680330522 0x19d4461896b01c6 0x1a9c25e85e10ce6 0x18ec34586ef0d0e) (w 0xc5c1b5868912b2 0x6043eb84150832 0x169c43387a9104a 0xd140858767140e))) (q (q (w 0x20dc06a82c91116 0x16545eb405790e6 0x384c1a8825b062a 0x24c42483c7073a) (w 0x384a071c7a90102 0xf1c04b8bd704b6 0x109c18a8aa50b2a 0x19cc2f0868b06d2)) (q (w 0x21cc0718169114a 0x1ea44128181106e 0x1d9c50380d510ce 0x341a103c5bf1a82) (w 0x182c33980a70bc2 0x5a408a862f114a 0x81c3a180851912 0x1bc415185c31bf2)))))) (q (q (q (q (q (w 0x15c07b8109020e 0x219c3d488250302 0xd140858767140e 0x20dc06a82c91116) (w 0x112424b405790e6 0xee4053410b874a 0x81e08386f0822b 0x27d2164c44d1251)) (q (w 0x424103434580d6 0xdae0618da6840f 0x17c21ddc12f02cd 0x28ac4c4448d81f2) (w 0x219c07b81050f52 0x5a227dc82501aa 0x1786042852399a6 0x6c21282b90235))) (q (q (w 0x1a3c26f854c8037 0x19fc49186c50df6 0x108c02b468f8fee 0xfd4347c68f0932) (w 0xf0444583150cfe 0x1d9c2da83a3078e 0x21f46e08207020a 0x2143a180d510ce)) (q (w 0x1ea43fb80931092 0xd161a282068d4f 0x164c2c882d51579 0x224c3c4816b08fa) (w 0x3040ba813d0b7e 0xe8c6e086a710b2 0x219c2da8345172e 0xa8c0fd80f701aa)))) (q (q (q (w 0x41408387a9101e 0x1ac033805d00c6 0xe8c1374345840e 0x132450386b50ad6) (w 0x9143d4887d1b82 0x222c412824f0e86 0x732353c7f70cfe 0x1a9c25e85a50036)) (q (w 0x2a241258a7d0c82 0x194c3508673047e 0x18b431788a50c36 0x21240498d190c3e) (w 0x18c02e8767068a 0x1ea41038109020a 0x219c3eb8873101e 0x3dc3fb882501aa))) (q (q (w 0x6043d4401b83f6 0x209406a8867068b 0x294200dc01b0d4f 0x8f2377cd190756) (w 0x4dc354493d83b6 0x2e442d382a50d0e 0xd7442c84af1592 0x20dc25e89f506b6)) (q (w 0x81c35380f70fae 0x24c424808f0102 0x1fdc445867f0f52 0x21f43478dc0854b) (w 0xc5433f83f5054a 0xe8c1e383c11116 0x1d9c35380d510ce 0x1fdc0498849020a))))) (q (q (q (w 0x107c02b42a58f52 0x1fdc06a88670846 0xb2c095866c8d1f 0x27cc14089ff0432) (w 0x266c18082ff047a 0x130c270867d12a2 0x29ac3f186d10d96 0xdac665412b8932)) (q (w 0x203a1b5c08f0c02 0xdac0db86a985b2 0xbfc0b28281056a 0x19f4319861d0602) (w 0x20943eb883710e6 0x28c35380f70fee 0x1ea408287670d1e 0x145c25f84fe86d7))) (q (w 0x1ac442c41ff83fe 0x20dc43981371926 0x1a0225fc1290fae 0x462061c4010186) (w 0x27fc8ef0f9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(2,36271648864107700828045351),(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(13,133052383813746),(16,46),(19,133605495619790),(20,264948790484262719457119920175),(23,127007485673606),(24,1720455),(25,126457193234599),(30,1188999232510689289),(36,76171477229674284435521568),(38,20771479611373918284407259527203119136),(40,827043686533867342118183862342),(43,73144218345200422004064303),(63,9334975834338937225364),(65,673463562802440916150167601159),(74,85771571175457),(78,1080949679992578107),(79,1139544310682984601),(85,71334740848004539675189385),(87,91282533384915406173888526),(89,53199119357155448965939336),(95,126458669998286),(96,309514329630138465305336471574),(97,16617236399593237087901235419493253126),(98,139104395567134),(103,1094504467595583690),(105,4787193425973211725245748555784332),(106,16242188402),(107,954879131560116373),(109,133606300934298),(113,22747351401682375382396881573558791048279955464207),(116,1139543210836074669),(120,64078972100324597892792456),(121,76473450479738995181469900),(133,12986944727088460570656),(134,10470228001),(135,1072082975572320985181528924174),(137,282282671486287056044931940383),(138,673473537104535523494402834440),(143,55617266144289887205113992),(144,126458870571104),(146,1445699466153213966),(149,5675155953963935824160680264245797674152630688794724062642182),(155,122407096840658888262115334),(163,14631010459),(164,123709286916303),(167,136354878717985),(169,940939013525403965817992208413),(171,1032515439619671655611281924127),(181,18136064199188363872485390),(183,126458670039246),(186,3579078221848289452046),(189,83569393541151),(191,309514329630174494103362068497),(193,1134992876326101023),(194,1013430877135519894),(195,123155772473377),(198,123155504037921),(210,5821333838919515698717910129434638),(211,194621209362531),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(226,123709756711114),(230,1324114368224616454),(234,126455112851590),(236,1360215733547810830),(241,710651029405472784137509625887),(242,16616688727486171559200521059907477510),(244,126455716831366),(248,127008761061545),(250,16712106153),(252,70124486732194071539032209),(255,911233280870161108712624087085),(256,1022612225890252600466699935773),(259,133051041529970),(260,8928926755893214060576),(261,136905574113449),(262,2150183021712667094620374800023562),(263,10994736881380184383498),(265,11544125578),(269,9187577560622601748679),(271,1117019161760940129),(272,212523165492200682788326650029407069528578917757329434),(277,130304208887976),(281,623988277693590458920372224148),(285,94902890714776554564698127),(303,126458938499278),(305,16107577488),(306,5050629510475226618364532559044640),(310,1378164161628233746),(311,73147686724941783078158385),(314,133052988022930),(317,1080992561818869790),(318,94909384761408148256284698),(321,1121528814205984944),(322,940931148534630622182609690656),(324,517249969341432039186687935647780430217282),(325,896344759624742151614636867626),(327,15705358563),(328,1121512318041374870),(330,7583834161),(336,136904768807138),(338,8929165467020403032079),(356,29319808793399880902377501),(390,1445673074652561422),(392,14794739153262386675778),(399,1468229558448218118),(401,114363102011527),(402,127008761307271),(418,1089933788496535585),(419,7343049349592778218679346689310730),(420,470970237928200221631537325737655631298570),(421,12175328519691929477130),(432,309519165923766780676683456544),(433,133606435250206),(434,8634067138824709456076),(435,72846414748459278496555184),(437,1072129219604795798010959626255),(441,9335137998015349260457),(451,5534505157856636559374),(477,10551803340134145040398),(478,9335147004664445804751),(494,160950038533970314825782403086),(495,15032860705),(498,13691437203),(507,34458075608697675058839570),(508,133605495578802),(511,4612122915974116933661),(513,4746623651377054813670966399590414),(523,8855419053355559501905),(531,136903359299768),(533,123709286899872),(539,120410550648986),(540,16309076115),(558,2515266406971510306941989988876316),(560,34156139337730741036646417),(568,76473524289237686672859340),(569,423402998674928286149736914961),(571,15101304989),(574,16980353181),(577,9335174031760841998545),(578,12987016787981636993041),(579,76171218979794943164678300),(582,1012654900665982928595003195398),(583,119860391796882),(584,1139547611097555113),(585,138555109982332),(589,109412398870107956041179215),(590,1441214007528095776),(597,14295441555),(599,16242262243),(600,16242229475),(601,62481017768964913116192491671568973864),(602,264946977058585738679398121486),(607,551297647757595774260604263918121932513286),(615,1040456322586566806),(616,127558852821199),(620,1040455772897853591),(625,720662262310920328),(626,13282196222757367775272),(627,4427745561524495081490),(633,76171477306278366437572811),(634,9150666051479267508390),(636,1139539913509396685),(637,8928904237895077199886),(639,2292130182306663800595177550299156),(642,1622183),(646,4746470112355399432226868566417422),(652,708169410360348741612343779360),(653,15033663521),(657,14508844018487257410486286),(658,307042076882487431396084695084),(659,7383693401798483610300883088785451),(670,9335151511563211866284),(671,11585118278274758623261),(674,123709823811791),(675,111234162421339913628229664),(685,139104932921525),(686,4612203982417885093917),(693,435805674616520401644369838214),(695,15100805273),(701,14020088512500852293692),(703,1085466478122246202),(705,34458075442046894512341010),(715,139104664256693),(716,1117027414004105366),(718,16644882496),(722,213863065600102),(725,1117024664419352673),(726,338961451407585704707494542200093549903986),(730,114363102224523),(731,41377130298781479377071542588659728398),(734,16980386000),(740,9150620974240502358075),(744,136355549855856),(746,111610900471954),(747,4612095886679368613917),(752,14508844018487257410486289),(753,14351864145614343323654),(754,136355147202666),(755,14499438098204019736582),(756,297135835857880420980431011864),(757,1825580289944514897476308764278790),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,3023169),(763,3514655),(764,3547451),(765,27808651491857247890653210),(768,3318025),(770,3350797),(771,911220587444230069240163860512),(773,3481873),(774,3514641),(775,3547409),(776,16980386013),(777,1695879),(778,1765424249612419078),(781,3449113),(782,3547417),(783,14206428078128464511811598),(785,3416349),(786,815239504021627030),(787,14832803990),(788,11621863147636018077725),(792,1139544861982433437),(793,3547423),(794,14499591230488700059682),(795,14647165183078376472610),(796,1171591),(797,14499591248083033849922),(798,219910379552870),(799,1364634672860545038),(800,3186983),(803,3350823),(804,3186987),(805,3219755),(806,1085496717980852429),(807,19647258394225192691089440),(809,3481903),(811,34155991687194967395319822),(812,74957828291418468139728920),(815,131951059410991),(817,3383611),(818,32340979549718945017839630),(819,1745043),(821,1711498158918041660),(822,2515266397298923014271456770277404),(823,3350845),(824,80273610948675),(830,3547457),(831,1089933789570146351),(833,215512333041766),(834,14647165200672710262850),(835,222109402808422),(836,14942313105852063088706),(837,15052993570294320398402),(838,3187015),(839,1089933787959525401),(840,1837524727892598790),(841,3187019),(842,3219787),(844,3318091),(846,1558361475654434842),(848,3481935),(849,73148535419258516692787215),(851,16241279009),(852,1089933786349019181),(853,123159932780577),(854,76171477315286115515269330),(855,127558852591785),(857,1292601819780579388),(858,12322785372643577421855),(859,16712106135),(860,2842911),(862,1121528814205984976),(864,1085496717980950733),(865,80273610948709),(868,1117019160418656353),(870,279807093454708262015361998880),(871,3219811),(873,80273610948638),(874,1035908187906162790),(876,12684976266),(880,309514329630138468605683433504),(881,34156139382775536758947882),(882,32644945066125572801159182),(883,1562807901146923050),(884,1094503917571096746),(887,279803768576604364068803043350),(888,1089951383434608754),(891,139104597278781),(892,1080944184179867760),(895,1121523866068074694),(896,297140974714950986839901093940),(897,1085496716772851885),(898,810742502202245148),(899,224308426063974),(900,1116972981198831736),(901,1053922586415644778),(902,1090000867430719627),(903,14020088505352482938909),(904,3449209),(905,1715904447336759322),(906,15503999111),(907,14832787659),(909,1121529914053189863),(910,11142761241211866308650),(912,91281499948405366939050026),(914,10551893412126692425745),(916,648553532928286745),(918,132505983885488),(919,309517654212968340240143351840),(935,684627416971264024),(952,133605831188693),(953,127558852591751),(968,98968060395688),(969,1121528264047435989),(983,1058460275534078091),(984,24181431293125797785845777),(986,80273610948666),(988,80273610948672),(989,11806208973589243494429),(991,927821796849270862),(993,981864992377716826),(995,1008886590141939808),(996,1117015860943790113),(998,1562766664964194318),(1000,1053962164874338334),(1002,9335174031206992150696),(1004,1085495067505270953),(1006,100955857835763100998164494),(1008,1135006073687965820),(1009,34155991763778153507848224),(1013,309519165923712737481087778833),(1014,15101288656),(1015,1445681871819456526),(1016,123615100291544634567647238),(1017,684613670324084766),(1018,11806479223652350337056),(1020,16309248147),(1021,1094495670428213395),(1057,136354878570574),(1099,16309248198),(1100,13429788191944845393964),(1101,7583703057),(1102,9664602161),(1103,12322934001327489499206),(1104,15237370936287136309262),(1105,11142049619144025038865),(1106,3383583),(1107,2629919),(1108,1445673074652561430),(1109,10551893412126692392977),(1110,10551749296938616537105),(1111,1292568831210160160),(1112,9150666047626010296409),(1113,10551947470165694996502),(1114,6125867102185684126416274194628622),(1115,94017909022854),(1116,1058459725644046478),(1117,5050916748228279694518374927654944),(1118,1292568830941724704),(1119,1008859099196284955),(1120,623997044361407792359725973648),(1121,3383599),(1122,12986944725439260139551),(1123,1035947767907999771),(1124,34156139369260888915304480),(1125,1121528813870399695),(1126,15100747921),(1127,8892312527214696603738),(1128,1080943081916342302),(1129,990912324880752787),(1130,37783396411922745173434400),(1131,139104530219189),(1132,1058466873409683663),(1133,139104530112690),(1134,133605428519114),(1135,13960339591),(1136,1139544862318485724),(1137,116562259992721),(1138,1085496716705276043),(1139,111526358554691710335696904),(1140,2515288693821595256373964144181282),(1141,14020088509750529499165),(1142,309519165923712734181814820878),(1143,11806425149669892284448),(1144,2482463),(1145,1504246261308645390),(1146,792347517355601883927392223264),(1147,13288808583),(1148,10551947470165694996494),(1149,86441775180659589822799886),(1150,11142315338119512449038),(1151,4543774787473436254814842137985160),(1152,15033565217),(1153,15200626076826045120544),(1154,9298280542513911357651),(1155,5301854223),(1156,1135043461982617785),(1157,132505379938511),(1158,8892366588004559020166),(1159,14508844018487257410519054),(1160,66496823744058005491163275),(1161,123314123386405014953541657),(1162,309514328670813196232205615135),(1163,995363693812990016),(1164,1139543212648366288),(1165,1139544860908748956),(1166,19647258394216945615552526),(1167,264946674421302480245042307086),(1168,132506252337312),(1169,3514721),(1170,2892097),(1171,1445708812874547232),(1172,29319845686888028321480733),(1173,1292586425543950368),(1174,3121473),(1175,309521584070549411513952895005),(1176,707150362641645626),(1177,3383643),(1178,3407841001077535926276414782881841),(1179,2842939),(1180,3416379),(1181,2580767),(1182,11142090152090762821673),(1183,1134987379708313724),(1184,16980385952),(1185,127007553347786),(1186,1139531116476752026),(1187,29319845722916825407553568),(1189,6775072593529606585026371066912782),(1190,3023135),(1191,1013424825862111377),(1192,3547439),(1193,16980353243),(1194,3416445),(1196,14315123807345938333762),(1197,139104933011640),(1198,309512515282083774287235506190),(1199,1794195),(1200,1139543212446843085),(1201,16644980800),(1202,1139547611231699122),(1203,1085491219280551951),(1204,19647258394225192422604814),(1205,3383631),(1206,2892111),(1207,3416411),(1208,132506252443860),(1210,139104933011688),(1211,2744607),(1212,120960977616923),(1213,1139543210634641553),(1214,111610095067270),(1215,990912328639307915),(1216,1134992872366907451),(1217,1035913683047817277),(1219,16712097973),(1220,19647110820264355939139598),(1221,1080987619922919581),(1222,114859759342597481028821024),(1223,14508844000472858901004302),(1224,262466865186225991416331452422),(1227,132505111175335),(1228,126454307012635),(1229,3481969),(1230,34156139261156903793066016),(1231,1135030266030686301),(1232,1103511116020621519),(1233,15906537681),(1234,3383659),(1235,94905289007684416478355482),(1236,11806208971939372072977),(1237,19647110820272602746191886),(1238,16309199027),(1239,139104060145757),(1240,109416679050661412314103857),(1241,101716705247376),(1242,37783211921949166198521888),(1243,14698569932),(1245,2089335797133173826439968242941962),(1246,132506990542897),(1247,11142315338119445266446),(1248,19647258394225192691040270),(1249,1085484072388919469),(1251,1445688469694529562),(1252,136347495784491),(1254,129207784136843),(1255,761196308224721041),(1256,129207784038539),(1257,1139543212648317098),(1258,139102919475402),(1259,3481963),(1260,32644945066126123295170586),(1261,139104060407989),(1262,109411771653779054783848495),(1263,3416427),(1264,111230510447942460804562992),(1265,132506252443855),(1266,1058466323049865370),(1268,131951059542065),(1269,1080943079768596527),(1270,14020088508102268911676),(1271,16712106089),(1272,133605361270938),(1274,127007486197902),(1275,114363102093451),(1276,15101305051),(1277,133605764063437),(1278,702630265642000443),(1280,1117025214578606288),(1281,103915929870492),(1282,115462613680263),(1283,16712081577),(1285,58828167438379),(1286,8634067138824709456011),(1287,1135044011537268948),(1288,16711614569),(1289,16710967353),(1290,136905574187238),(1291,71635164107590728847581198),(1292,1085491219147604166),(1293,1134992874514653248),(1294,13577312604388663763017),(1295,16309248150),(1296,1139539913039519898),(1297,133605831123122),(1298,1058466322848465050),(1299,8892393622246639878282),(1300,94904624852840169098043423),(1301,10201341985),(1302,136905573589143),(1303,27808651491856696322809878),(1305,1099011915513651410),(1307,11806479192865420607517),(1308,24181431311140196295327758),(1310,37782916774058281973399612),(1311,9003002016999626956948),(1312,139104530219221),(1313,13356005721448725102666),(1314,136902553567369),(1316,1121528813870252208),(1317,132506252378321),(1321,29319698112917294823981070),(1322,10551803340134145040406),(1323,1121531012893655225),(1324,950372784764706954),(1325,127007687565462),(1326,12765709902292852490266),(1327,29319845736440270149648410),(1328,23879015370781403396653070),(1330,1139539913509298381),(1331,1990803),(1332,29319698112943136233275424),(1333,29319698112917294823981078),(1334,13577312604388730871887),(1335,132506655146153),(1336,12987052816778052313120),(1337,76473745654669618575777965),(1338,9335169527061703000269),(1339,1720499),(1341,136905506857170),(1342,117269494144196338226946082),(1343,15503868039),(1344,37781330205425513064038426),(1345,15101198493),(1346,9298276039463032750258),(1347,15101296721),(1348,11806208973589042167833),(1349,309517654397557380915957006361),(1350,936862535571259531),(1351,1121530463809020113),(1352,130306826453197),(1353,122105197422654854925770786),(1354,9335174029561348980940),(1355,4612208486017445355549),(1356,115462614106247),(1357,297137347494716228791800496162),(1358,34155991763780352531103776),(1359,1085491219147604103),(1360,309514329630138468605683425297),(1361,1445708812606111776),(1362,15436759246),(1363,111225344855148633803726895),(1364,1121529913986040021),(1365,120960977551507),(1366,116562125742219),(1367,15906644173),(1368,16712007849),(1369,15906644180),(1370,136904701657257),(1371,1562802403186180128),(1373,1589821252104241226),(1375,279803768576604378913216659487),(1377,136905506963637),(1378,37783212016548400826384464),(1381,136905574195431),(1382,15503868111),(1383,1139547611231781084),(1384,70427603630808318149271692),(1385,1418702609883824188),(1386,16309305491),(1389,120960976511003),(1390,139102986313901),(1391,136905506832565),(1392,16309305557),(1394,9298276039463033012434),(1395,139104932765865),(1396,1508759207657734176),(1397,29319845686895725909377038),(1398,10551947455322220896270),(1399,1085497266528428203),(1400,3514715),(1401,5050916748228279694518374927663136),(1402,277331515939597768003812868140),(1403,8707921672962785788108),(1404,123617277192009961460531234),(1405,1094503916765421707),(1406,16980582581),(1407,4612172457219889520669),(1408,1121529914053157077),(1409,15101173963),(1410,309519165813032273038830600224),(1411,133606166667471),(1413,1292595222710714416),(1414,282275719461735382394102431750),(1415,7674777890846378377350),(1416,1032515441575152628765896966170),(1417,8377239354492949303023205873852442),(1418,127000640020519),(1419,24181431311140196295327761),(1420,1878069771875614780),(1421,11806461196059701379097),(1422,1135043461982617789),(1423,139102919475354),(1424,133605831172243),(1426,1058470171944542346),(1428,37783396411922745173442592),(1429,11843219566322291834911),(1430,1135044011537268957),(1432,1139547606466494494),(1433,9298280542513844240596),(1436,1139547611030405333),(1437,1292568831210225696),(1439,16711852213),(1441,1085484072322023622),(1442,1228883),(1443,1139547610761879756),(1444,940931153109499728499986358304),(1446,277331515939561726010775109666),(1447,1008921229322182800),(1449,73450951463264434129682638),(1450,19647258443765338347929626),(1451,1878069771875745852),(1452,13577366650333239771216),(1454,932325396946477102),(1455,34155991687204313848217632),(1456,12765709898993713274909),(1457,1139543212648267957),(1458,9335169527061367455956),(1459,98416425255046),(1460,133605831172274),(1462,1062978719844114637),(1463,16616688737389691836617105506075492358),(1464,15503376519),(1465,29319845686869884500394006),(1466,127558852821063),(1467,13577366650333038387277),(1468,133055538430150),(1470,139104060145821),(1472,120410080518298),(1473,67707557569739948162424879),(1474,1058470171206344843),(1476,1558327940617035802),(1477,1622169),(1478,1139540462862180509),(1479,16309198998),(1480,127008761307302),(1481,14832853149),(1482,1139539913106366621),(1483,986402131404865678),(1484,16711999657),(1485,123616834470152191827386402),(1486,1892487),(1487,11806479192865622130720),(1489,1080943079298834479),(1490,9298280542513911357661),(1491,34458075464564892649193490),(1492,1135026959375114270),(1493,1139539913106604205),(1494,11806479192865622065184),(1495,136905372786914),(1496,114363101986891),(1497,72543814313632103021019278),(1498,15503843478),(1499,127558852665510),(1500,96718677547955175890878481),(1501,113808983597131),(1502,1121528813870399654),(1503,1013431426086076573),(1504,129207784546474),(1505,79170139185167),(1506,113259361722383),(1507,13577312602188029493265),(1508,1022604971449958754996294475818),(1509,113260167282715),(1510,131951865233435),(1511,12987070831177165439005),(1512,1085496717980573866),(1513,12322934001327489499150),(1514,113253993013263),(1515,1089970077414260850),(1516,98967590600762),(1517,98967590600734),(1518,98967590600768),(1519,1139547611097038878),(1520,1094503917571063974),(1521,1094503917638443174),(1522,1080977169931051089),(1525,1008926173768163386),(1527,1139543212648366256),(1528,12322906976431257542726),(1529,12322906976431257542670),(1530,16308682899),(1532,1139547611231781052),(1533,2957607),(1534,1085496717645291693),(1535,129208119345182),(1536,123709286916241),(1537,139104060317884),(1538,990912328102027403),(1539,1058466873409249419),(1540,1008923428546789520),(1541,932325396946477086),(1542,12987016787981905813536),(1544,13577348635934797389872),(1545,1085466478122246174),(1547,8929260079450714431694),(1548,1139544860908757149),(1549,155186539809360769894013406616960666820642),(1550,13355929156955920621615),(1551,15771574302),(1552,129758144315435),(1553,66797320966296613190762528),(1555,129206643695786),(1556,12987016787981637378080),(1557,9298086833846011830353),(1559,129758144512172),(1560,8265069165717538734161),(1561,10133684248),(1562,9298240006262598221958),(1563,1116991675178483832),(1564,12765628834200420999194),(1565,13355924648408021327914),(1568,8634067138824910782668),(1569,124806650757288),(1570,98967590600871),(1571,1135041812513841332),(1572,9298280542513844240605),(1573,16309248135),(1575,1012654900665982928595003260938),(1577,1080943078694838302),(1578,133606165790750),(1579,127001244287006),(1580,136904432885932),(1582,133605361016971),(1583,810742502202212376),(1584,1053941280395296874),(1585,2292167328366708793777896890294289),(1586,98967590625448),(1587,927840490828922958),(1588,981870484633411611),(1589,86446239585456102966550542),(1591,8265123242997524987979),(1593,1008905284121591904),(1595,225322920576877649162462814222),(1596,1035926881885814886),(1600,115460734533766),(1601,11806425149670160719904),(1602,1621361843598065703),(1603,8265069139324829949967),(1604,2398328957001978265617),(1605,299613830707999702000601530415),(1606,6936696433977169379421),(1607,86441553675605619815735313),(1608,1094498418536603798),(1609,122408351372412926619615298),(1610,123315045737123898500644930),(1611,91284746525813397331984424),(1612,50180425894263872336332128754988285986),(1613,12987070831177367158816),(1614,1058466873409659027),(1615,252561531298705554139634548742),(1616,1085487920612253835),(1617,117570471193471488694116358),(1618,1139539912234213546),(1619,1085496716705767594),(1620,1085496717511073962),(1621,123708950970513),(1622,123705796829329),(1623,13577312602188029632529),(1624,34458075608697675394416658),(1625,9187573055923462873297),(1626,106390084321065885076029457),(1627,1441249191900184608),(1628,11585483105583132950578),(1629,1139547611231649980),(1630,1121528814205984849),(1632,15906611412),(1634,139104396091604),(1635,9335174032310597722319),(1636,1360184397399375886),(1637,122406174417886809864421391),(1638,1139544311153205436),(1639,9335169526511208923343),(1640,1139543212648169648),(1643,8670987648569691422859),(1644,29231426707906249435325580566021436396928479019040),(1646,297140067577936480091343749186),(1648,132505379938449),(1649,132505379643537),(1650,11585037196439035723823),(1652,6368958896100940945220405467365416),(1653,74962367019223544285446278),(1654,72845455256526777952116878),(1655,101167016362023),(1656,1139544312159985845),(1658,13577348635934797013040),(1659,963137300016940955029874106391),(1660,86441553765684210439553055),(1661,11142306355109513519118),(1662,123709823328401),(1663,9298276025712023183453),(1666,19647258389718843613388814),(1668,66497856824778177679360139),(1669,14020088509750865256508),(1670,2398346971400487747601),(1672,1121528813870096557),(1673,1002758937318736161087940681743),(1674,1121528812259319953),(1675,1000285777286411091199117246489),(1676,10551893420373096783894),(1677,136905573703833),(1678,139104932503705),(1680,1139543210835968173),(1681,19948530510337430280814598),(1682,7859263322892843270280),(1683,136128068075627420567365118791552516448262),(1684,23878683284360327426474001),(1685,11142761224169368928294),(1686,104576695564622343550132250),(1687,9298140877039728304144),(1688,1008927826593300624),(1689,9298239962829606625341),(1690,1292663392767180848),(1691,123314123386407213708361757),(1693,8043708243427744768027),(1694,91276150149420264703877134),(1695,1059696320886729280101571313679),(1696,136905372786872),(1697,990912328505090187),(1698,626446022704158281875865084041),(1699,72845418363038630533013646),(1700,66498483964537087903039633),(1701,139104932765880),(1702,981870487184056384),(1703,66196547657538609962229900),(1704,264946673867810079443064709137),(1705,8080601732130087682126),(1706,136355146301483),(1707,136355683876942),(1708,9335174031210683146397),(1709,122108185952827929656680482),(1710,62870046285209169762017416),(1711,702640713217089569),(1712,136905506594969),(1714,8855491110951476633678),(1717,16644882462),(1718,1080962878159519856),(1719,539769061058762446553242501160),(1720,594245071879327059109264850984),(1722,9298212975316300472413),(1723,123159127375905),(1724,1139531116342124698),(1725,136905372786841),(1728,128105185681579),(1729,309517351944682983435171766286),(1730,86446239810682816666394656),(1731,12322861933837510909966),(1732,113253590360079),(1733,94909975115782900746747951),(1734,1080992560945946667),(1735,128658296430698),(1736,10551974491763392094230),(1737,15571148998),(1739,981883686357368922),(1740,871584749913088801011032358944),(1741,1116976276981882938),(1742,9298275989428407902297),(1743,9298275991627162722397),(1744,9298086840441269624910),(1745,9298239962829606887517),(1748,940910601039015841510602686524),(1749,74961075593972016821092472),(1751,1139543212648317100),(1752,1135026961186545691),(1753,1085481873164558512),(1754,8117414155483744403483),(1756,16644882490),(1757,86446239531406310368337942),(1758,15234949258),(1759,16242229369),(1760,16644980966),(1762,136349106462736),(1764,8929151952371149709393),(1765,86447051521447660141928462),(1766,1135035757279698987),(1767,126458467917914),(1768,136355548913776),(1769,131956831314032),(1770,133056343687246),(1771,1103514965116666063),(1772,86446239810629487265308694),(1773,1117019710979915896),(1774,1720391),(1775,1139543212648317117),(1776,981870484566302747),(1777,74961481197161656525832312),(1778,12322888955985366671374),(1779,111527207249060129654824974),(1780,279805884750195533073965260814),(1782,134705678295247),(1783,8670987639219748421766),(1784,8855139796093801996316),(1786,136354878668890),(1788,128103306305670),(1789,8043483056850581823504),(1793,37783101309046414865981457),(1794,11584825526706189361181),(1795,11585118260681968443421),(1798,119857236893723),(1799,2312459644815663563120083462258719),(1800,83022390018112),(1801,554660008236408864685138469000),(1802,8117553796213143863435),(1805,1089939836951339069),(1807,1139531116140773515),(1808,120410080518283),(1810,138553901154425),(1811,126450683093025),(1812,299615645240530850851462701088),(1813,104580717454789893650120730),(1814,657601420891791393),(1815,36574175408367542557073440),(1817,94909827478717237681414170),(1818,648571678091763770),(1819,8966171583096624423118),(1820,103916265373852),(1821,8855121781696299016225),(1823,133606099558606),(1825,1121528263443390671),(1826,8966171585845403492558),(1829,12765561280206010277919),(1830,27808651527885493341773846),(1834,1008919575892967457),(1836,1121529914053157045),(1838,128657893703713),(1840,981870486714064929),(1841,7181131819),(1845,309517351981630540618521722909),(1846,10551947481162623221791),(1848,32342160285471893740584991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c27f82b11a2d 0x1f5c41b8873097e 0x81c02380f7104a 0x12540498849011e) (w 0x19fc347836b0da2 0x1ea408287670fee 0x30e35380d510ce 0x1a2401d80e7022d)) (q (w 0xad40db86011996 0x186c33983010562 0x30c0b2862d114a 0xdac37586fd03fe) (w 0x1a3c09583b50762 0x1f5c41b88730cfe 0x3dc41280d510ce 0x4143b380a30d4e))) (q (q (w 0xa943d78885011e 0x1fdc0498849040e 0x38c35b40c38f52 0x30c4458d15008a) (w 0x81c06a887d1b82 0x24c42481050212 0xa9435187a90fee 0x1a3a061c7a90fee)) (q (w 0xf1c24c888b0cfe 0x25c190839f0746 0x81c3fb80d510ce 0x229436281050ece) (w 0x1a9c07b80c302d2 0x107c66e40e38f52 0xdb4212842301cf 0x45e1c78499092e)))) (q (q (q (w 0x2a4a073c42501cd 0x13ec095c119050e 0x1f5c34382b91636 0x18b430d87f7104a) (w 0xea41d280e70ce6 0x1a8445286c5022e 0x1ea407b81690c5e 0x38c42486a70186)) (q (w 0x219c0828767097a 0x7fe439883701aa 0xabc15c8d411121 0x7fc34484010232) (w 0xe9444580e7092a 0x212408b83ab0752 0x20dc43984bd01c6 0x1d9c41280d510ce))) (q (q (w 0x1a84316861b020a 0x5a445286c50c5e 0x1ea435380f70186 0x11041aa842681c7) (w 0x224c0a18d79055e 0x114c42c87890232 0x81c22384550802 0x18b430d81050ece)) (q (w 0x125422280e31b82 0x30c0b488a50d8a 0x35443387a901ee 0x86429140e78d4e) (w 0xad454981b7123a 0x4ac17e41178562 0x1f5c439811709f6 0x4143b387f7104a))))) (q (q (q (q (w 0x2294339862d0c36 0x1a9c07b80c302d2 0x1644449412b8f52 0xd4422583150b7e) (w 0xabc650839d10b2 0x212408d888b012e 0x1a241d48337076a 0xe8c1b780e70256)) (q (w 0x20dc4398499092a 0x1d9c10380d510ce 0x1b14316861b020a 0x3dc0618169114a) (w 0x38c6e087a90d4e 0x224c64a85cc81cf 0x15e41b483150b22 0xbe42df85f30d12))) (q (q (w 0x21cc15782b1022e 0x18ac4aa87d7106e 0x1a9c07b80c302d2 0x354433841f0846) (w 0x1a3c41282470496 0x1ea4082876701ce 0x45e0718dc10fee 0x25c2ab8df91c25)) (q (w 0x219c1d183a51092 0x3284424411b81aa 0x11241b68859071e 0x354433811b092e) (w 0x18bc3508109040e 0x30c0b488a50d8a 0x222c12286a701ee 0x1d9c073868f0cfe)))) (q (q (q (w 0x46e3fb87a9020a 0x2f5c29b80730471 0x17cc57c82771126 0xbf416a811b1226) (w 0x91c4458a07022e 0x1a3c122867f0496 0x19cc0718dc101ce 0x1d9c0618169114a)) (q (w 0x20dc4398207020a 0x209406a88670fae 0x6c35380f70fee 0x251442c401b8f52) (w 0x224c4fb83f5088e 0x37241db8c930d16 0x1a3c24c84950746 0x20dc10381050ece))) (q (q (w 0x6dc2f980d510ce 0x32244c781db0502 0x93c2f082190fae 0x1b1443988251a1a) (w 0x1d0c0428169114a 0x1a9c07b87f70036 0x15c24c40c38f52 0x30c185830f0766)) (q (w 0x2140b488a50d8a 0x1ea400d8743049e 0x35443380f70d4e 0x79200dc7f7104a) (w 0x76c5b740198032 0x8fc06380530046 0x25440b481670482 0x36fa061c2810c66)))))) (q (q (q (q (q (w 0x198407c82bb176a 0x21cc2f686350bc6 0x38e00d87d7106e 0x12c2073c6a91049) (w 0x224c44289d31af6 0x1fdc4128bad040a 0x8f4448880f03f6 0xad40ed82b70ece)) (q (w 0x19f418089510fee 0x328c4074117904a 0x38c2f68a6b0237 0x22c42480e7022e) (w 0xa04061808f0126 0x20dc439830105fe 0x19f43fb88250fae 0x35443384990da2))) (q (q (w 0xdf42d683148257 0x370468a839d0aaa 0xf1c122801b176a 0x20943fb824f0e86) (w 0x7fe1f68a5a83cb 0x23ec378895f10b1 0x7940408099012e 0x1d0c06a8867101e)) (q (w 0x81e41287f7049e 0xa1c08e83310075 0x185c07e82b105fa 0x178c00485fd14fa) (w 0x59c063802500aa 0x24c68c86b5071e 0x93c12582071092 0x18cc30e896b0256)))) (q (q (q (w 0x126436886c50cfa 0x219c3eb883710e6 0xee3fb882501aa 0x3f641282d7101d) (w 0x132424a896d0725 0x90c33681cd192a 0x17bc029812d00aa 0x31c4a880931946)) (q (w 0x19042f986331a32 0x90c165880e823b 0x2a4c53e811d0046 0x20dc43982fd01fa) (w 0xec1d480930fae 0x91c12580d510ce 0x18cc68c8951104a 0x2ca207ec8490fee))) (q (q (w 0x33142aa411d992a 0x20dc439811d1126 0x4ae41280d510ce 0x4ac15d80fb0235) (w 0x18d4344866107ea 0x21cc5498a7d0be6 0x92c12287d7106e 0x209417c87f7048e)) (q (w 0x4b601982908257 0x170c2778aa50832 0x4ac15988911492 0x18cc68c80fd055e) (w 0x1fdc1d1801b104a 0xec42483a50752 0x3f612280d510ce 0x12c4095c5b70aa9))))) (q (q (q (q (w 0x13bc1228a4910fa 0x1fdc42480930473 0x356a143c2450aae 0x13ac1fa8bd70d12) (w 0x155c29b8535062a 0x336444982a58aaa 0x12541438dc11122 0x20dc43980fd0da2)) (q (w 0xe8c3fb88250fae 0xec42483a50752 0x3f612280d510ce 0x1f5c41b88730549) (w 0xa1e12287f7104a 0x1b7c15985810965 0x224c64a8c930be6 0x370444884bd050e))) (q (q (w 0x219c3eb883710e6 0x91c125854301aa 0x57a143c8250fee 0x2f5c1378237046a) (w 0x26f42ab824509de 0x2f3c2f9878904ee 0x1f5c41b8873192a 0x20943fb82470496)) (q (w 0x3544338495088a 0x2cfc18a4237848a 0x9be29b853517ae 0x224c2ab84ef0aaa) (w 0x248c24a8287046e 0x3f433b867b0e22 0xea46e483a30252 0x219c01d8849074a)))) (q (q (q (w 0x9ba07ec24501aa 0x2be4142423789de 0x8dc4498c950be6 0x1f5c41b88730a22) (w 0x155441280d510ce 0x20943fb82470496 0x91406a8867092a 0x1b1424a82870aae)) (q (w 0x22944aa87110ce6 0x3f40b3862b0c5a 0x1fdc04983a3048a 0xec42483a50752) (w 0x243a07ec0d510ce 0x216410286e515b6 0x1a2c69b84470cda 0x111406a88670be6))) (q (q (w 0xc0417f82810b8a 0x20dc3eb87f7104a 0x3474448426f90e6 0xad415b8bd70ece) (w 0x2162142c82503ae 0x4a419e83430882 0x9bc10c890f0a02 0xbfc06186eb050a)) (q (w 0x1f5c41b88730602 0x11143fb8093104a 0x34dc223813e84df 0x242f886210d16) (w 0x23f4063802300a6 0x34640b38241047e 0x9bc33988a51186 0x21cc2948537110a))))))) (q (q (q (q (q (q (w 0x35443387d7106e 0x4fe28887f70126 0x31c01180530be1 0x34640b38241047e) (w 0x9be04988a51186 0x19cc142cbad101d 0x4fc4498c9504de 0x20943eb883710e6)) (q (w 0x21241d283a90fee 0x3f406a88670076 0x224c1428824827f 0x209417f82d50bbe) (w 0x1af42584287888a 0x23f44428b6513a6 0xfd422388930bd6 0x31c01181fb00a6))) (q (q (w 0x8fc3458d37192a 0x9bc68c81670482 0xa1c33988a51186 0x20dc4398445027e) (w 0x1fdc04983a30fae 0xec42483a50752 0x4fe07e80d510ce 0x1b4433e80c30601)) (q (w 0x3f409f8495128e 0x20dc43988490126 0x209406a88670fae 0x46c0b240fd8fee) (w 0x22c08b80e30bda 0xa0406180e7011e 0x18cc10389470602 0x21cc24a86d10cfa)))) (q (q (q (w 0x35443387d7106e 0x38e07e87f7104a 0x3f4073c01b1769 0x8dc2e141178f52) (w 0x224a08dcdc10bbe 0xb5408b811b050a 0x209418082ff055e 0x45e3d480e3088a)) (q (w 0x8145e484c70479 0x1fdc6a18b25110a 0x203c43e84b11186 0x112c42c880f05ba) (w 0x111441280d510ce 0xcf45868434827f 0x204047808b073a 0x111c47d88b3027a))) (q (q (w 0x2f5a103c933114a 0x177c15f82c30a6e 0x2f5a08dcdc10236 0x3a42a884ef13b6) (w 0xa1e2e985ba850b 0x224c08d8285046e 0x46e2228dc1027e 0x156c2578ab517ad)) (q (w 0x1af427485290a6e 0x19cc073811a827f 0x3f401d83a3022e 0xd9a073c7a901c6) (w 0x2164225889319a2 0x6c06a886703fe 0x8e42ab41178de2 0x25c04c81171b82))))) (q (q (q (q (w 0x93c0f287430102 0x3f407180e7048a 0x1fdc412803b0746 0xe5c095403b8f52) (w 0x1a3c12281e50102 0x75414882c50ece 0x12c443e8dc1140e 0x184c20c84150642)) (q (w 0x2ea04cc03b0036 0x18e419440bb91fe 0xb145eb8a450176 0x10540198291057e) (w 0x281c00d80d50832 0x93c3a182451b82 0xce04c88250fee 0x38e20c812d0829))) (q (q (w 0xcc3478767058a 0xec00d8dc1140e 0x39e09f89048067 0x2244210841d00ad) (w 0x354433841501ce 0xe1a073c01b0fee 0x22141f088590896 0x219c29c852d062a)) (q (w 0x3f600d841501aa 0x9dc2f98e1b0239 0x1f5c41b887317ae 0x45e41280d510ce) (w 0x212404980fd0aa9 0x9143fb87a90132 0x3f601d803301ce 0x74427582c103f1)))) (q (q (q (w 0xf8470788588237 0x14d44428315101e 0x45c4498cd10aaa 0x12f404c88490f52) (w 0x105421082470496 0x10943b3811b0036 0x3544338a491122 0x20943fb824f0e86)) (q (w 0xcc01d80e7048a 0x3f46908892822f 0xcc0738245022e 0x18c410440338076) (w 0x108420e80570b32 0x219c14188910b66 0x1fdc01d801b01aa 0x1a9202bc5370386))) (q (q (w 0x1ad418082ff0186 0x106445083170ce6 0x20943eb883710e6 0x1ea43fb80930036) (w 0x1b1464d885881cf 0x219c20a88a107c2 0x1fdc049801b01aa 0x1d0c67087a901fb)) (q (w 0x21241d180e7049e 0xcc41287f70132 0x4762c88aca822f 0x2164549810b0d11) (w 0x2f5c1f086c504ee 0x1d9c08d84151142 0x47444884250842 0x21cc08b889300ae)))))) (q (q (q (q (q (w 0x35443387d7106e 0x9143d480930036 0x93c3a18ce107ea 0x26442483a301ce) (w 0xcc41287f70076 0x18c40ba87888077 0xafc5a38bd710b2 0x219c2c885bf151e)) (q (w 0x15e50383a301aa 0x370402b80fd1125 0x1d0c1e68ce10076 0xcc1d180e7049e) (w 0x1ea404c88490126 0x2922019c7f7104a 0x26a201dc6bd0462 0x14b414140579546))) (q (q (w 0x8145d688988133 0x45e7178e2881fb 0x3262095c1e71535 0x2ed4424412d927a) (w 0x1fdc33f80e6827f 0x222c06a88670756 0x39e00d813f0066 0x170c14881eb09e1)) (q (w 0x1a3c3b3413f882a 0x19fc00d813f058a 0x37043fb80331116 0xd341c441e581ce) (w 0xc5442c853b00fa 0x1ea4203859b040e 0x11143a18a15101e 0x126424a84850746)))) (q (q (q (w 0x2f5c339867b1246 0xabc15f82c311de 0x1f5c41b8415027e 0x1fdc41280d510ce) (w 0x3704019888b0036 0xbfa03ec1e501ce 0x30e33e83010186 0x126209fc2c5027d)) (q (w 0x1a3c04980c30da2 0x1f5c41b88730f52 0xeac3fb867f104a 0x222c433807d1092) (w 0x39c6e0813f0ece 0xd1406a801b0066 0xce06a8867104a 0x357203ec0ad02c5))) (q (q (w 0x25b41c840ad812e 0x125206ac3ab0932 0x94c45140e7884a 0x7ae225842e83cb) (w 0x10d20fcc13d0ff9 0x13bc3ec42078d72 0x8de04086648413 0x8e6102826705a5)) (q (w 0xa16112821d05a1 0xa9623c81970945 0x1af215dcacb1549 0x4a451c42c19496) (w 0xb2e21d8b1f067a 0x2982185c591151d 0x10ec58f833d0252 0xcc629b8b8c861f))))) (q (q (q (q (w 0x25d455a8491095d 0x81c47c433789de 0x4741604345827a 0x127c1d1838e8583) (w 0x12d431784450d42 0x125a1b3c34302ce 0x26a433d8923135e 0x1cdc41f8e550fd2)) (q (w 0x338c68882c10746 0x205c63385370076 0x2b2c2c98337023a 0x1af219bcd41055e) (w 0x47419b890b198a 0x2f5c2d18c78866f 0x16ec29b82090b26 0x8264ba85510b86))) (q (q (w 0x31e44b285a317ad 0x14dc1b5cc430f22 0xdaa1b7c20909de 0x24721b5c20909de) (w 0x6c2d187a31306 0x20413a82ad01ee 0x184448089f700da 0xc541a8838908fa)) (q (w 0x6e5fc85910b72 0x91400d8a730b7d 0x89c0f4822f04b6 0xdac07481bb0aaa) (w 0x209200dc20906de 0x6c40f81e98b46 0xdbc1b580e917f2 0xc541bd8b0e8037)))) (q (q (q (w 0x442ed85df0b22 0xdac074825b0036 0x6e46f836f0aaa 0x6a074c9530bb9) (w 0x24ec168401b95fa 0x6e19b801a8413 0x1ff43628b1303d1 0x1ddc40d81f9092e)) (q (w 0x24043cb881f1032 0x168c43341e985aa 0x21843bf88050402 0x19ec4918497109e) (w 0x24040f482fd0ce6 0x242c5a3859105aa 0xf1c1e183bf0746 0xa1a0f4c3370036))) (q (q (w 0x249c17e42018a9e 0x7a41798bdd18e6 0x240410082d50746 0x7a600d83c3078e) (w 0x7a41578d4b1215 0xc2c48541e98036 0x7a600d81e91806 0x6c0f48ae71215)) (q (w 0x331c24141e995fa 0x6e00d81e9088a 0x2bda0f4c5291805 0x1762100c50706f2) (w 0x14dc2ec816f12a6 0xa1e5038afd18ce 0xcdc14385851ba9 0x111424b401b8036)))))))) (q (q (q (q (q (q (q (w 0xc2e1288b5e850f 0x125219bc4770945 0x13ac2ab436b8896 0xf36075815a86df) (w 0x1fba1facbeb0805 0x100e12888ef0126 0x33f220ec3b9092d 0x164c29e44218c22)) (q (w 0x65419b44838386 0x12ce4fc84a28923 0x1b2a25ac8f51031 0x12fe05284990c16) (w 0x13ee21d85d5087d 0x2c5a27fc25f093d 0x220c4238be50686 0x5cc3dd45018e82))) (q (q (w 0x41c08486f88a73 0x153e73088188a7b 0x203225ac803096a 0x206a2abc857027a) (w 0x94411e417b82f6 0xc2427e88328b03 0x168c01944fd860a 0x166e2fa8aa68b33)) (q (w 0x8a62ef82290a11 0x242c4a989a111c1 0xc3618682fe8b5b 0x2141dc8b0b02cd) (w 0x174e1ac8cd68b6f 0x320a2eac0d911a5 0xf8421d459b8b36 0x17ae042890e8bb7)))) (q (q (q (w 0x129623c81950949 0xdca2fac1e919a1 0x2c403e4373848a 0x2c6049839280fb) (w 0x1c92300c17d1159 0x1c72305c259115e 0x5e40bd46178cbe 0x5ee515875d0f3e)) (q (w 0x186e17f892d1a15 0xfca30ecb390291 0x34cc17f4621880e 0x18842df462d9046) (w 0x18d65d4879e8c63 0x190668c89770161 0x205c41e82510c35 0x1986423884d107e))) (q (q (w 0x19965f28c3110c9 0x2e444fa835d095d 0x2c039856a8cef 0x19fe1a18a3880e7) (w 0x6940b3468190c6 0x32cc01d41a5827a 0x1a8e1d783908d1f 0x170a353c3350255)) (q (w 0xde41cf46a9858a 0x17843d646b18742 0x17aa2f0cdcd0e8e 0x158468545eb825e) (w 0x255416785619c96 0x4f4315893912de 0x2d0a35cc44b11f2 0x2b341f1890b151a))))) (q (q (q (q (w 0xc8421c46e58642 0x11ae2358a748873 0x2c7a074c59101d1 0xf2c62046f187c2) (w 0x1c7627785c28e23 0x2da41f584cf051d 0x1c961288d8c899f 0x1cca3a1cd790a35)) (q (w 0x2543bb879702e2 0x15c62c285708ecf 0x46a238c31308e1 0x25fc506411b84ba) (w 0x1f3e4bf8e148f13 0x32aa3ebc4511cd5 0x6fc03941998332 0x6fe0d1820c80e7))) (q (q (w 0x177a106c17307b9 0xebc6f443dd8a6a 0x3f610e80fc8fd3 0x16da1a4c4bb0691) (w 0x254c16545b784a6 0x1b262d386c88597 0x4fa3f4c0890fd1 0x4f4000413f820a)) (q (w 0x214127830c8003 0x17741c28bf8861b 0x1fde4d1839c8fdf 0x203e275899709ad) (w 0x20961dd812f0411 0x15a621a85691875 0x10d421781291919 0x31bc09e8b16906f)))) (q (q (q (w 0x1dd2424c38b109e 0x111422d84411262 0x212439d48598852 0x219e14f85749093) (w 0x6ee08481070375 0x143210dc5870435 0x206440d88171a9a 0x1e7c07387aa8a1b)) (q (w 0x1f363e6843081cf 0x78e16e81e311f5 0x8042aa8d810aa1 0x58a439cbc10a56) (w 0x21f60a5814700b6 0x204a119c23302b9 0x1eb4444885d1c1e 0xae44084885909a))) (q (q (w 0x1b8439c488b8ea6 0x224639887330e8e 0x1e543d686e10f2d 0x4f440048938f3a) (w 0x30e244cc79b107a 0x82463548a1827a 0x37840b348a398d2 0x1840a548ad98d6)) (q (w 0x218c42488048297 0x146a424c79f107e 0x209a457c16d02be 0x21cc07947c98f92) (w 0x33e44a68aa691a7 0x213c340883e91eb 0x100c43246818f3e 0x243a47dc79f107e)))))) (q (q (q (q (q (w 0x2b3a47fcbc50cbe 0x2242496ccbb046a 0x30ea448c73b17ca 0x1e743ca8c55040a) (w 0x349c061493d8f36 0x376404980fb02ce 0x2ca436882e70c66 0x1d4c6cd844b06d6)) (q (w 0x20043d987ff100e 0x1caa4a2c5a71006 0x25263cb87a704b2 0x7ec48748939126) (w 0x255e643879e929b 0x211a4b6c44b1099 0x3924b9c7a70126 0x10943aa498581fe))) (q (q (w 0x1dd417688129327 0x163460c49819302 0x21f643e815c932b 0x1cba4b6c96d1079) (w 0x34d4285472f85ba 0x2404031889b02d2 0x238c3dc87970e66 0x20431c83a30292)) (q (w 0xf8c41183a10732 0x106407b841307de 0x8ac287489b902e 0xd6c710422b8a0e) (w 0x26861e185b4932f 0x205a36cc6d90a15 0x5a24d1c8230756 0xeac40640918122)))) (q (q (q (w 0x3640d78576935f 0xd7c20a843f16ce 0x26e646e83eb0062 0x125424c83a91929) (w 0x160c00381be937b 0x1d2c15c87aa800f 0x8861998220837f 0xf7623e83dd0629)) (q (w 0x19f44cd8cf505f5 0x173a17dc7230e3e 0xb143d547138e26 0x814682471f983e) (w 0x302c010872b1202 0x15da4e2c7970102 0x9cc1f78439051e 0x324423b84a08873))) (q (q (w 0x5b404a818b1866 0x81412789c51382 0x20460580210e56 0x25623b80948943) (w 0x12f43d6828f12c9 0x9fc0e687ab0b9a 0x190c13681b31916 0x33400485e70cb6)) (q (w 0x255416682d104ce 0x19cc33a801f0cc6 0x93c17f89c10c9e 0x15643c78799040a) (w 0x1cac04a80210f4a 0x175a004c445008e 0x1e743d6876d1762 0x8144fc861108ee))))) (q (q (q (q (w 0x10e460587950f4a 0x1b4a04ac021078a 0x2543d7832314ce 0x2a344a14095878a) (w 0xc8456684050292 0xe1428580088367 0x184423b83151302 0x302c45b87950f2e)) (q (w 0x299c30986d300ca 0xe741bd83148013 0x390c00445d78292 0x1282004c3631ad6) (w 0x10e43cb87951302 0x184400483638f4a 0x264fc802708ee 0x2b32250ce430bad))) (q (q (w 0x12846b589f50e2e 0x27e401340098012 0x43451b40098012 0x2f6a250c7970eda) (w 0x3964274868f1562 0x1334148465b8012 0x4141628419082a 0x25540a98794899b)) (q (w 0x19cc33a86631266 0x2cb4266810d093a 0x196c3d48ba50f4e 0x1e5c17689f90f3a) (w 0x18443d684770eda 0x1d2c15c84a08cb7 0x93c49744a18f2e 0x23340b6872b0042)))) (q (q (q (w 0x1eac3ce87970ade 0x15ec391867d0942 0x1eb43b6879705da 0x6cc01742ed8f56) (w 0xbb43d48027173a 0x18444fc84450cb6 0x167c3d542ed88ee 0xbb42cc87a28943)) (q (w 0x15ee490825e8adf 0x1c7c01380950335 0x2562b7847713f2 0x13bc18a8bfd17b5) (w 0x16fc2e185870b12 0x175a04ac56f012a 0xa3c3b8802706c6 0x11dc30889f9012a))) (q (q (w 0xbb42bd856f05da 0x15bc00482ed1ad6 0x2566348de08013 0x205a0fac58503e9) (w 0x2112176c77b05b6 0xc5c35a4363840a 0x1941c444d789ae 0x15ee0be860a8adf)) (q (w 0x30a2c4c1f50fa9 0x20d432f874102fa 0x175e41187d310e2 0x5ce3d381730f0d) (w 0x98a305c2510a95 0xba117c22f016a 0x237c4a1839f00ca 0x125c110849484c7))))))) (q (q (q (q (q (q (w 0x19cc36282ff05fa 0xb6c31588a50c46 0x196e4f880268443 0x2922114c5310451) (w 0x206a38fc2830702 0x1e7c1298085041a 0x223a3d4c8650efe 0x22941dc86c5179e)) (q (w 0x21409783bb14a6 0x1eb41ff879691bf 0xffe05188df18a6 0x9040b48cf70c05) (w 0x2544319804b00de 0x147c28e84bf14a6 0x94c23080850da2 0x1e343bc876f090a))) (q (q (w 0xffc3c38df10eda 0x12e05181870f52 0xff41d9833315e9 0x173424b81fd106a) (w 0x269c168841d0e1e 0x24e409782e508b6 0x2294362862b12aa 0x14920fec0850776)) (q (w 0x23f414284550672 0x94c2db841d0a9a 0x7f441d888f0772 0x24e44cd86530d8a) (w 0xeec315862f114a 0x1e5a0fec085025e 0x1e9c22d83b91252 0x28c0fe8c530f5a)))) (q (q (q (w 0x8c65185fc83fb 0x5a40b38115007a 0x18cc307810f0482 0x456042825312a2) (w 0x1b7c64289690eed 0x16bc19c85c71926 0x1bf420e854d0a96 0x94c04281150da2)) (q (w 0x1e343bc87810ede 0x7f43c38df10eda 0x28c0c387a90096 0x28e2d78c848097) (w 0xce419d88e70a99 0x206c1068804822b 0x1f520c3c77f0f3e 0x32ec4ad81f50526))) (q (q (w 0xb6c4e3853883eb 0xb960be830c83fb 0xcce1f18c811445 0x21ca19dc47b1999) (w 0x1c3c3fe43b38d82 0x1e5c576862b12aa 0x5b422287771032 0x20a44f18a83038a)) (q (w 0x14ac2948315094e 0xe74040850b0a22 0x14ac57741c58786 0x6ac08383e50426) (w 0xf0c54f81c51342 0xee656982d0838b 0x1941ffc95f0f71 0x287a20ec63913e2))))) (q (q (q (q (w 0x107403087b901b2 0x18e470840d98c72 0x18e43dc83ef082a 0x127c3c98cc0883b) (w 0x226c1cb85a1104e 0x7161c5881f038a 0x206441181f90b6d 0xe5e399802101b2)) (q (w 0xc54230c3e314f5 0xe5c653859d08f7 0x14440e2881b1202 0x26c45b80650a16) (w 0x10720e2c7970c72 0x7d20e2c1c5012e 0x2db407941f5925a 0x285c28740f38a52))) (q (q (w 0x4f421a43978a0e 0x93c04280c2883b 0x1d0404287a6897f 0x14762c287ee8a1f) (w 0x2184404804d1101 0x22ca28fc83110da 0x47a29ccb9f114e 0x9443f1411f857a)) (q (w 0x16be0848a04857b 0x16de1ae85b50a15 0x27d419080611449 0x253c25345c786b2) (w 0x17f628d876702da 0x1b2301c10d020a 0x27dc1a880750b6a 0x14b4285406d812e)))) (q (q (q (w 0x1b7e4928b9e8c73 0x1c3e1d1849f0cc9 0x1c7e38f8b010629 0x1dbe6228c431779) (w 0x98a3c0c6b10629 0x1e4e013878d8642 0x9c3c98b071215 0xd3c38182128f53)) (q (w 0x170a109c3bf194e 0x22e2277c4ef0fb2 0x1fac39347038102 0x1c2c02687b88fb3) (w 0x24fc37c86c30ce2 0xf8c19087808d87 0x219c2e04781959a 0xc5410d84128b83))) (q (q (w 0xd601a80828fd7 0x17fa041c1971959 0x174c59245ff8bce 0xae421280568ba7) (w 0x11145754057831e 0x63e221843f067a 0xcf436282870875 0x4a40b38a39114a)) (q (w 0x4ec00c418f831e 0x29c4c682eb018e 0x26a417f816902ce 0x19f4319860f12aa) (w 0x112c24b86d10d8e 0x23a200cc085049e 0x24ec1dd428786e2 0x244a3f7ce0706e3)))))) (q (q (q (q (q (w 0x21c4ae448d891a 0x21ce0848e1090cf 0x1da244dcd1105ed 0x239e3b088df8b42) (w 0x1da4474c59f0065 0x24be0418726924b 0x1afc2aa867d196d 0x2bfc09984330a22)) (q (w 0x25c2099c2dd08a2 0x166449dc9e31c7e 0x22a24a7c25f0ec2 0x1d543a58a370262) (w 0x16fc15780f702da 0x278c202840b082a 0x2a40cd41319242 0xc542438b03073a))) (q (q (w 0x11dc3ad87490262 0x278c49083c30fda 0x2a63b588e7129e 0x1da2098c3c30f19) (w 0xcc5d2840b8b3e 0x2a424f89f90f26 0x1d2c4338752890f 0x2a409887590eaa)) (q (w 0x1dac24383cf0e4e 0x2e9415784a302da 0x1e4e05489251a82 0xc43e785d50e9d) (w 0x1d6c4fc83e1082a 0x121c1e48a4b0f26 0x18cc4558c328063 0x2fc425186a502da)))) (q (q (q (w 0x1d8c722875b004e 0x2b821e4c0f70eb2 0x104c18b83c9095a 0x1c9c01883e3082a) (w 0x121c1d183cf1496 0x1ea2018c0a90262 0x26b446d40a988c6 0x24ea054c0a912e2)) (q (w 0x4c601880a90c22 0xf2609885990ec1 0x18444b8811d0815 0x4c401983c90062) (w 0x4c630881f48063 0x6cc013845f0629 0x153423c8a868367 0x1d9416d82f90e92))) (q (q (w 0x821e4c7550062 0xcdc086440b897e 0x9ac691445f82da 0x121e168801d009e) (w 0x4bc52a83bb1c0e 0x16ec6f688c08b33 0xe8c58284db141e 0x11dc393849f04b2)) (q (w 0x198c2cc87490106 0xb7424e8673114a 0x1d943ab874d0ed6 0x1da43a587550062) (w 0x168c3b0845f0b3e 0x9644f045998066 0x17563aa80310eca 0xe8c2ea840b0df9))))) (q (q (q (q (w 0x11e41798727093e 0x1d7c3ab874d0106 0x317c22f874b0eaa 0xb3a205cb9915fa) (w 0x198c52a83bb090e 0x4bc24e8673114a 0x1664205874905b6 0x167c3b0876908be)) (q (w 0x1d943ab874d0b46 0xcc3a587550062 0x5f4497440b8ea6 0x121e3a58755021a) (w 0x11c623884ad1481 0x118c0d9802f004d 0x230c45a41b388ea 0xcf43398511019e))) (q (q (w 0x1bf41c786070c16 0x1c9c5e184bf0d4a 0x15141d18c010eb2 0x11c43b481b3093e) (w 0x1d7c3ab874d0262 0x1d4c2058487173a 0x1d543a882510e96 0x287a0d9c0310eca)) (q (w 0x33e468c875b01ee 0xfac459875a88e3 0x1d645da8acd01ee 0x2eb433988a508e2) (w 0x1d4412881b30ed6 0x121c3a9874b0eaa 0x6ce01887650816 0xf6424f84451c95)))) (q (q (q (w 0x1c9c07b83c5082a 0x1d2c3ad8c8f1166 0x24cc45284870ea6 0x27e44bc816488e3) (w 0x11c41f58a1f01ee 0x121c205874b114a 0xf2426e876888e3 0xc043b582af12b6)) (q (w 0x19cc3798bad1906 0x1d4c3aa825108e2 0xc43b2840b090e 0x239a1e4c1b30ec2) (w 0xf2401044718366 0x11d614f85c28793 0x1dac1d18c010fb1 0x1d9455481f5093e))) (q (q (w 0x102c3a987550062 0x1d8446f81b3090e 0x15ec39344878366 0x127c3b58c0105ba) (w 0x4f42388aa903ea 0x121c3b189b90eb6 0x1d2c3aa80310eca 0x1d640d9840b0ea6)) (q (w 0x6cc1e4825f0792 0x266c2d485488063 0xbfc17d86790b96 0x21c47988aa8367) (w 0xbee1bf83d484bf 0x25621e4cbe10065 0xca1eac4470892 0x2da4019440b8a3a))))))))) (q (q (q (q (q (q (q (q (w 0x55e0ab803288e3 0x212a243c0310eb9 0x17aa043c745010e 0x118c21f417182e2) (w 0x166610483ba8a3b 0xca2d4c3c30739 0x9a416745778aee 0x2d4c01942df85be)) (q (w 0x17ae5fa80328bab 0x32ac259802719f9 0x146c086876702da 0xec72c876e8967) (w 0x1d460048cfc8e93 0x1c9e39581790e4d 0x1c9c0c5817d0e95 0x4f416e82ce8e4f))) (q (q (w 0x1ab42c78a328f27 0x1ea616e86b88b1f 0x1eaa3e7c4ad1585 0xfac01947d98fe6) (w 0x9d62ac827487d7 0xca138c2710065 0x15cc019458d8b1a 0x15d62ba80328ae7)) (q (w 0x12ba256c4ad0065 0x15b401944af8ab2 0xfce2ac83f28adb 0xca2c2c5850065) (w 0xf8c019458b8b16 0xf9e1f3803287c7 0xca1f4c3e90065 0xfbc01943f187e2)))) (q (q (q (w 0x161e2c3803287df 0x258a139c2730065 0x156438647f38ab2 0x219e4f880328e1b) (w 0x283a258c5590961 0x2b9401948a98ab2 0x22d656780329157 0xca460cadf0065)) (q (w 0x1ab401948df93f6 0x239e2ac8b648d5b 0xca479c55916f1 0x290401949259602) (w 0x27e04f8032925f 0xca3b8c7710065 0x15645d2494f9446 0x1c6e38d803292c7))) (q (q (w 0xca067c0cf0065 0x299c0194897912e 0x261e4c3803292f3 0x2cca3fdc7fb0065) (w 0x156459649a18ab2 0x25964b28032935b 0xca4e2ca850065 0x2fe401949c79896)) (q (w 0x278657080329397 0xca4f3cc5d0065 0x287c01940db81b6 0x27ce65d803293e3) (w 0xca4adc95b0065 0x235c01949fb99e2 0x27fe561803291af 0xca502cb110065))))) (q (q (q (q (w 0x15646e046e98dd2 0x28362ac8dd49413 0xca507c5591aad 0x15646eb4a179466) (w 0x288e5548032943f 0xca512cad50065 0x236c0194a2b9642 0x11ae2ac846a91b7)) (q (w 0xca518cceb0065 0x1fe40194a339922 0x9e01380328ff3 0xca51ace370065) (w 0x356401948dd91ba 0x29062ac8c489477 0x305a482c5591209 0x15c40194a458ab2))) (q (q (w 0x25d64ba80328ae3 0xca523c559188d 0x39640194a4d97c6 0x18c62ac8630949f) (w 0xca347c68f0065 0x133c01946e58dca 0x19de2ac8676899f 0xca310c5590c41)) (q (w 0x24b4019421b8436 0x24f649e8032925b 0xca3eac7d50065 0x26e401945898b12) (w 0x196e32d80329373 0xca4cac9950065 0x10e40194a5195f6 0x78e0f180328873)))) (q (q (q (w 0xca19dc33b0065 0x1fac01940d981b2 0x17062e080328fd7 0xca3c0c7810065) (w 0x118401941f583ea 0xcce199803288c3 0xca52acb8f0065 0xef4019471f8e3e)) (q (w 0x298e71f8032877b 0x23a20e2c1c50065 0x24ec01945598ab2 0xfe61fc803291d3) (w 0xca054c0a90065 0x11ec01941318262 0x1d263a4803288f7 0xca259c4b30065))) (q (q (w 0x163c019493b9ac2 0xce3e780328b1f 0x20323e7c9f919f9 0x28a4410409d813a) (w 0x299e40c87970ffa 0x4fc539c4cd0b85 0xd0c2b44a75858a 0x14fe314853e8ad3)) (q (w 0x165a314c0671a11 0x165e2ef85dd0a6a 0x1dda2eec55f0b95 0x1f5e41088170fae) (w 0x29e6527828f13fd 0x1a9e2a586a70a91 0xfac1bc89b906c9 0x37c2ba4a7b91ba)))))) (q (q (q (q (q (w 0x8b417b40df81c2 0x98c1f1814894fb 0x2efc25142638826 0x22944b5825e950b) (w 0x2a362328026950f 0x2a344b8892511d1 0x24b64a9892c951b 0x1d0a547c47d0661)) (q (w 0x266c2a447438a3a 0x2a6e64182510cf2 0x8940f382810cd9 0x2a9c4778c83057a) (w 0x266c368867d0756 0x21a20f3cc290d96 0x27f4414466d99fe 0x1c645a449fd9302))) (q (q (w 0x3032551c67d153f 0x38b43e34aa9888a 0x2ae648080971563 0x308a55ec5a307d5) (w 0x224c4ba81f509b6 0xf8c5a187a711a2 0x1942088abd0b46 0x644010824f0da6)) (q (w 0x1eac3d187970e56 0x2b0601580dd0d92 0x171c1518a1f0b7d 0x1cac61980570f56) (w 0x1b4c03289430746 0x2b0401580210f2e 0x136c32b45c781ba 0x232c26881c70f4e)))) (q (q (q (w 0x171c25744d19722 0x30cc02b87ab09a2 0x1b4c03289430746 0x1e5c1278ac10056) (w 0x20406e80210e56 0x224c151895a89a3 0x1eac26883eb0dca 0x250c61983a300ae)) (q (w 0x1cac3cb81911582 0xac01086d300ca 0xc84131402b81ba 0x196288854880af) (w 0x524131c009093d 0xabc2df81be8643 0x2d7c4f787aa89a3 0x1c9c4a484d10b3e))) (q (q (w 0x1e9c24f83a3078a 0xf8c203840513c6 0xc8608287970642 0xf5c04b8a2d0ced) (w 0x1e8c3d5878d1596 0xf8c20385a30b3e 0x184c36983210626 0x2aec24b44d181ba)) (q (w 0x256c14f89648b8f 0x2ab214fc5ab051e 0x37430986d309a2 0x1e7c01583a08dcb) (w 0xae20886e50642 0xac04b88e30735 0x104436984d10dca 0x2eb2015c0dd0c26))))) (q (q (q (q (w 0x1f5429e893f04a2 0xf8c38487b51686 0x22942d185a10ce6 0x1d3c36a817902d2) (w 0x1ee40dd802f037a 0x20404b8b5d0372 0x184c06e80f70742 0x144c10741bb820a)) (q (w 0x17b426186490a92 0x6845d688071012 0x142c2618064837b 0x152a032c5e11102) (w 0x142c1cc85110746 0x256c6dc88fd0bca 0x76c10c81bd00ca 0x148c1578281008e))) (q (q (w 0x320c45b809b131e 0x194c4cd89eb11de 0x5a445286730c5e 0xa7c6e640658102) (w 0x20643fe81c50182 0x5ec03285231036 0x184c07b83a30292 0xe645a18081020a)) (q (w 0x223a032c021113a 0x174416e82af12b6 0x38ec406891d1312 0x41407b80651046) (w 0x2d0c010865f0102 0x2edc26d854c80cb 0x71c6c6899b037b 0x5a44c785230c5e)))) (q (q (q (w 0x1e34374817b0746 0x3dc1f5806500ae 0x184c45b8081020a 0xac0dd80210cbe) (w 0x10dc3c640579686 0x174c1028d8e80cb 0x76e25885a31012 0x2402032c52300ca)) (q (w 0x23cc032816d0856 0x26c32f805700c2 0x184c07b8b430042 0x15e040802b0376) (w 0x2252032c8e11301 0x1e2c42d894116c2 0xabc0b085bf0336 0xf6448e898905aa))) (q (q (w 0x5a4315896f020a 0x207a0b0c0f70056 0x28640b08823037a 0x71c0b4862f1336) (w 0x167c2d18021131e 0x101c202806100b2 0xac0dd83e10812 0x15c1f180f70102)) (q (w 0x206c0ba877682c3 0x2e4450441bd9032 0x19415784af084e 0x56c0de891d1312) (w 0xe8c0b0819f07ae 0x263c0e383e3020a 0x101c202806100b2 0x15c18983e10812))))))) (q (q (q (q (q (q (w 0xac01080f70376 0x1d9a032c3990102 0x125a0b0c16d02b6 0x6f45c1824f1bf6) (w 0xe640cf83a302b6 0x229432f86c51432 0x840b0816900ca 0x41407b806100b2)) (q (w 0xf84040802b0376 0x26c02b84050812 0xe8401581bb0c26 0x16609e820680af) (w 0xd6c39c87311b76 0x202200bc33d002e 0x1966c785a311fa 0x19603283e30629))) (q (q (w 0xd643da83450f85 0xcf41ec806506ba 0x214300862f0ca6 0x5e1ec8017049e) (w 0x21440c83450ff9 0x5c3dc873306b6 0xc200bc33d07b2 0x19648087270e52)) (q (w 0x141404dc6770f01 0x1ac40328017005e 0xac309810500ae 0x22ca00bc0f701ba) (w 0x5c010405980b2 0x5e02b861312fa 0x2822032c5a31011 0xf8c15586310136)))) (q (q (q (w 0xa8c06e839f11c6 0x15c1ad8017012e 0x16455e87c2802f 0x1d3c36a81790f6a) (w 0xcf400b87b9005e 0x3dc309810500ae 0x5e01580dd07b2 0xae02f806902b5)) (q (w 0xbfa017c1931221 0x104400b405793d2 0x27f44c087fc802f 0x1cec697849680bf) (w 0x267c04a843080d3 0x5b4015851a8137 0x3762c28a148057 0x1ba0b0c64d0765))) (q (q (w 0x17dc0528167029a 0x28c120406f8c1a 0x181436e806f0caa 0x145c28a868b0c76) (w 0xfec2a5854d0972 0xf2037c253022a 0x68401180c70bfe 0x9040b48167014e)) (q (w 0x2544319860f021e 0x121424b806f0dfa 0x130c0e6403d84a6 0x31c0ee85ef0c8a) (w 0x29c2a681a10046 0x266c120816902ce 0x1b2c4a886330c1e 0xf6129803d0da2))))) (q (q (q (q (w 0x140c037c2050ffd 0xc24182865113be 0x28c47e87fe8147 0x2b3400b8bb48147) (w 0xc1c182841c814b 0xc1c18281ea821f 0x105407b8b72822b 0x20bc2108756829b)) (q (w 0x5f40c081790e6a 0x1cd4656882e833f 0x1e64259817d0302 0x20aa0ddc16d102a) (w 0xd644ea41dd814a 0x62457441eb87d6 0x20bc3bc889f0756 0xc0c222846308de))) (q (q (w 0x26e43c44189860a 0x29fc4af867113f2 0xb6c5aa420787d6 0x12cc3ff8779040a) (w 0x20cc40a81290286 0xa7e45a883a8433 0x11ea190c5a11061 0x168441c439991be)) (q (w 0x81c41883990737 0xe662338a94840f 0x2ad4338835f0455 0x230453f84ad1456) (w 0x36443bc439f87d6 0x3dc52887990ffe 0x81c41784150ce2 0x20ea1d0c95f07d6)))) (q (q (q (w 0x20cc1478a430ae2 0x18cc1f583090742 0x227c34f89df0d4a 0x20d41828207105e) (w 0x7d21d0c9c70606 0x20cc521883b0312 0x205418483a1073e 0x20bc44f869f13be)) (q (w 0xc0c41a8305040e 0xe864bc8670873f 0x290c41d81890f12 0x1a7c4ef88151066) (w 0x20e42d0883114fe 0x81c417889f073e 0xc2441a8303060a 0xd7c374418987d6))) (q (q (w 0x12b4515867113ce 0x16844188a7f0312 0x6261f5839f1072 0x53622283a30299) (w 0x6040a689f70741 0x279454c81290f32 0x20bc40a835911b2 0x62441583eb040e)) (q (w 0x1f9c1288218873f 0x16bc338835b10ce 0x624415839f0872 0x62640a883507d6) (w 0x4a44fb814d0f31 0x25fc4cb88671abe 0x20bc40a8ca106b6 0x5361f58189040e)))))) (q (q (q (q (q (w 0x27c407b86410fcd 0xc1418187990302 0x20ac103882f102a 0x257c338414d829a) (w 0x2ada0a6c14d138e 0x20bc0c681150896 0x1d243478ce30746 0x281c41d82c50ede)) (q (w 0x293c49289751a82 0x6260a6882d09d2 0x63618383050b8d 0x5400780130ce1) (w 0x20ec3bc89950662 0x634222844b089a 0x338441787350322 0x53441688151496))) (q (q (w 0x310c497400f8746 0x20ec3bc89950662 0x20b4222844b089a 0x6043cc4191829a) (w 0x20b440a8191031a 0xc0c1c6418d829a 0x43c3cc4191860a 0x1ffc0c8869f12de)) (q (w 0x63441783c31056 0xe8c0a6882d001e 0x140c03787e6801f 0xc0c5f8869f13be) (w 0x5344168309060a 0x29bc256883303ba 0x2ca2007c3a3001e 0x2e74338406f8896)))) (q (q (q (w 0x9cc3c88bd10422 0x6362568a6f04e2 0x11142258971105d 0x70c6178511147a) (w 0xb740c6894f138a 0x205418383051076 0x6243ff814d105a 0x27ec4694189895a)) (q (w 0x6260a684ad0312 0x1f9c3cc819f1c1d 0x12f40a6882d102a 0x112c01487e6831b) (w 0x53441683070612 0x5b409987788053 0x20bc24f84a708ee 0x20cc0c6883b0052))) (q (q (w 0xc1441587ff0312 0x3c0a6882d102a 0x74c1e4400f814a 0x814373810e8053) (w 0xe2c00d41338f32 0x20e40fa80270313 0x3c418814d0b42 0x6045a487fe831b)) (q (w 0x1afc33e844b102a 0x20b408a89330e32 0xc8441c8799029a 0x20bc007818d1076) (w 0x24cc0b68aa2822b 0x9c21789210d7e 0xc1c18288e9088a 0x3c0a6882d102a))))) (q (q (q (q (w 0xe6c0c6883b022a 0x3e3ff800f1062 0x4563cc81bb0689 0x1cd45d98aa1053d) (w 0xe8c0a488e3105e 0x20b440a839d0fee 0x20ac3ff800f029a 0xc140408114801f)) (q (w 0x1ffc0a6882d060e 0x6ec07b8058822b 0xc141f184150f32 0x53441687ff060e) (w 0x3c1ae83a080b3 0x1644158613022a 0x3c0998832801f 0x20b43ff8309060a))) (q (q (w 0x20c2007c7e7029a 0x3c41c85a1014a 0x2c43f3400f9056 0x20b408786bb0d42) (w 0xc0c00787ff029a 0x3812007c799060a 0x168c418405985b6 0x456052810f801e)) (q (w 0x4ce1a98a59087d 0x5365c08b9306be 0x4a4097882d0ef2 0x20ac0498a61068a) (w 0xc1418187ff022a 0x20543cc8181060e 0x944051418d905e 0x332414140a3902a)))) (q (q (q (w 0x13f45de8511038e 0x20e44a889df106a 0x167c352869f0146 0x45441580b10126) (w 0xc0c0c68833095e 0x43c3cc800f060a 0x11940c2400f8fce 0x33e41dd882d0ef2)) (q (w 0x298407b81290ffe 0x1a94319800f0c82 0x1e6418283030726 0x28c04987988147) (w 0x11dc30140a383ba 0x3c08ac16d0946 0x3e08787e70146 0x802051c5050791))) (q (q (w 0x175424f410f8292 0x6141a78314830b 0x43e06784ad021e 0x1dc457b8395093d) (w 0x12b4067810f0626 0x12b44f040a38146 0x9c40e8822a821f 0x28a0c2c4ad149a)) (q (w 0x59a051c10f1566 0x313a046c08d0276 0x30ea087c00f01f2 0x1a844eb80b1098a) (w 0x167209dc3430d76 0x1f5c52e881b151a 0x16720c6c797027a 0x8140c688290ae2)))))))) (q (q (q (q (q (q (w 0x13dc71583d9051e 0x6363cb813d0852 0x127a0c8c5a3103d 0x206c399819f9802) (w 0x298c4148a5d1c06 0xf64411859d0ae2 0x4ec7158027031a 0x10a41c58797027a)) (q (w 0x64427b828f103e 0x7d209dc343040a 0x33842aa418d804e 0x2bf45cc8bdc8377) (w 0x15743e641d18a62 0x4f43bb860308a2 0x9920eec7fd0f2e 0x29d40bd844b1346))) (q (q (w 0xc540ee898b1036 0x208c0e888290a22 0x2f5423d88170a5a 0x77629980a50fca) (w 0x1772100cb93180d 0x1fbc0b3862b12aa 0x1ddc301805f025e 0x20644af87b90402)) (q (w 0x14443cb8bd503ba 0x2e743fe81d11052 0x1f94299847b014a 0xffa0eecb9917ba) (w 0x112c50d8819180e 0x2abc40d89a3158a 0x150426d8579070a 0x35042e185bf1046)))) (q (q (q (w 0x20a428880a5173a 0x77415f81c303a2 0xcbc02a8c9e8387 0x35452980c7004a) (w 0xeac0498abf0dde 0x2cec0b24025801e 0x31e45e816680ab 0xbfc16a89530bbd)) (q (w 0x13ec1f08c0081ab 0x4423181d1893e 0x81e1e3832283bb 0x11fa073c0e70e95) (w 0x8240b242198c4e 0x1ccc0bb879684cb 0x224a0bbc7270eaa 0x4f4132428391a2))) (q (q (w 0x7fe08381fe853f 0xa20c5c18b1351 0x28940d54029864e 0x14bc06783570607) (w 0x12b449783151782 0xccc35643058052 0xc1e256801107de 0x155a184ca550629)) (q (w 0x197c47f8bc5072e 0x7dc45780b70cca 0x4c17b818503e2 0x12b44e880a3138a) (w 0x22b205bcbff0042 0x1984049824311e2 0xa6c457862900be 0x15cc0e38579163a))))) (q (q (q (q (w 0x2dc0e0827109ea 0x196c010852b17fe 0x33c1c08b8500ba 0x6ac033806b0422) (w 0x7ec1898029060e 0x28c25683091782 0x2ad44ff801280d7 0xc245e08211095a)) (q (w 0xc0c182806b095a 0x12b41848bc10052 0x344c0b2406b93e2 0x2d8a05bc00f02d2) (w 0xc5c53440cf81e6 0x163c2c68a1681e7 0x33e06788d2830b 0x168c2388a250359))) (q (q (w 0x138c0f981228357 0x59a0e0c0eb032a 0x1e9c0b98d330d66 0xddc5a64173911e) (w 0x1f4c0b98151131a 0x18ac4aa86231a66 0x1e1c4478a3703c2 0x59c45286730c5a)) (q (w 0x18b40b982230f4e 0x1e9c0b388a50ce6 0xfb429e841482a3 0x78467441738022) (w 0x19f42fc82ff05fa 0x7ce12289c083e3 0x2e7a0fbcbcd02a1 0x17aa111c44b124e)))) (q (q (q (w 0xc34010429b81fe 0x6560ca8a8485ef 0x10e27181c10085 0x7061a185271875) (w 0x17c2181c00f0bdd 0x3c22e4307801e 0xcce00786848643 0x1a22188c00f0621)) (q (w 0x3c4ac4357801e 0xe36007868a86ef 0x178a1c9c00f0c75 0x3c2f34395801e) (w 0xa2600782888737 0x4da1cfc00f0e01 0x3c3f84137801e 0xece00789ba8743))) (q (q (w 0x2bd21ebc00f1835 0x3c64943ff801e 0x10260078c8a880b 0x132208c00f1929) (w 0x3c665404d801e 0x109e0078ca2883b 0x34da215c00f0a49 0x3c061445d801e)) (q (w 0x119e00789128187 0x17a2137c00f04dd 0x3c4de447f801e 0x8860078220890b) (w 0x12fa00cc00f0031 0x3c1ea44b3801e 0x1236007848c87ab 0x1872007c00f0079)))))) (q (q (q (q (q (w 0x214007403d8786 0x1ccc41087971036 0x12e669e82fe801f 0x202a25fc35b10cd) (w 0x1ff4406881306c2 0x13ec1bf89f686c3 0x12fc0a183eb0022 0xc5453b83f8898b)) (q (w 0x440a184fb098a 0x20821fcc4bf07d6 0x12fe3d2873f061a 0x1e5c395824f03b1) (w 0xb9401041d98042 0xb744cb87a31332 0x202440f873d1102 0x29465083f90b46))) (q (q (w 0x1cec186879e898b 0x27d40ed44d19036 0x1e5c3ca84f596aa 0x18409483f906b6) (w 0xc3427a873089fb 0x18409483f906b6 0x2a0227ac65f09fa 0x76c404888104a2)) (q (w 0xd6c2d189f51ba6 0x13141fc80610252 0x27d440f44fd8042 0xfe41ad84fd0b46) (w 0x66408644fd80c2 0x66627e851b0ece 0x13f62d180a50f45 0xfe44e080a503b5)))) (q (q (q (w 0x142c0e181da8a07 0x1ddc0b882051042 0xd6c28187fd0e66 0x8343c5417187f2) (w 0x1fcc2cf8dc51022 0x1d020b8c3f902e2 0x208c4068787041a 0x197c0b884fc83b7)) (q (w 0x20404b80630042 0x17c30184c507f2 0x5c41ad8b9682e3 0x387c0b8c9970332) (w 0x13d400788228333 0x238c0a48c0305aa 0x27dc3fb83a31216 0x10ec00b83e10bfa))) (q (q (w 0x27d425885d312a6 0x5c41fc835b008e 0x66403081430042 0x3c64e8dee801f) (w 0x5c6555800f035e 0x20a20ccc3eb087d 0x8363d6886b0302 0x60c0c0808310d5)) (q (w 0x20a20c0c7ad1052 0x1eb40c0874702fa 0x606193877282fb 0xefc29585b70425) (w 0x130431f82408307 0x84e6f3854d0986 0x85e0f08217174d 0x14e1668053059d))))) (q (q (q (w 0xc9e17182850b9d 0x17b21adca0b1041 0x310c11543f9872a 0x13061d5818e8877) (w 0x1316225892b11f1 0x4aa27ac44511b9 0xc0461482810672 0xa0633986c505fe)) (q (w 0x140e6a082971595 0x1416178847d0b2d 0x23ba28bc3b507a9 0x9741b74525855e) (w 0x19bc0d882ee8a4f 0x112c2248467091a 0x1a341bb41b181f6 0xe441c7831f067e))) (q (q (w 0x6c424b86c512d6 0x44418082fd04aa 0x23447c816901f6 0x108c20f867d0c66) (w 0x29b20d8c3ab02ea 0x95c12a84e50856 0x152c112828085df 0x19cc17782ff0a9a)) (q (w 0x59c18f88a50006 0x112c216868d0dba 0x42c24b83770726 0x1bf41c8838f17e6) (w 0x107c0d886a50da2 0x1c3ab0846 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(1,10962522410937311888044401097798999773889823973390),(2,36271648864107700828045351),(3,2312457168329683110406533138440232),(4,15101304862),(7,14698537099),(9,98967590600843),(10,98967590600851),(11,14161666199),(12,170157800778035604002375252347094693044241),(13,139104932995150),(16,46),(18,18777475346039407842486787209001435167),(19,121510666289266),(20,129208119517298),(21,8265132248550264102945),(23,66496713050082214595928203),(24,15100739608),(25,1121525515335147634),(26,673463562802440916150704545799),(29,1121528813870252205),(30,9335174024063186772175),(33,557121380504172481232619307142),(36,76171477229674284435521568),(37,76171182081769100989030417),(38,2535581007247792759326507889188896),(40,827043686533867342118183862342),(41,1414163272303001611),(42,19647258430245742634549270),(43,11806997150253881720864),(44,11584848044704326213661),(47,16912711741),(50,15435980858),(52,871585958248666644077842006032),(53,129208119640178),(54,936862535705043083),(55,37783396411922195417628704),(57,53199119357152700186869899),(62,66498631664601462463430801),(63,9334975834338937225364),(65,15100780689),(67,9150512881256066441231),(70,10551947481160811274251),(72,10551893412126692392967),(74,119857236664347),(76,9187564045425672847533),(77,856730677777242087376860889119),(78,131951865233469),(79,1139527814250438770),(81,1058472921126355058),(82,1892559),(84,1139543212379873394),(85,71334740848004539675189385),(86,62871780292669494613074056),(87,91282533384915406173888526),(88,12322780866295170981919),(89,53199119357155448965939336),(91,1002817873374779577945752330262),(93,554660008236503444125805297800),(95,126458669998286),(96,309514329630138465305336471574),(97,8782530966035846037480816169443342),(98,139104395567134),(99,19647110820264355939172366),(103,9335137998015014060238),(105,4787193425973211725245748555784332),(106,96723400684641543954759712),(107,954879131560116373),(108,120406120742976),(109,128107802738802),(110,1139547611030405234),(111,134150821666930),(113,1121522763401855126),(115,106394622720037812900724766),(116,1139547609620979900),(120,64078972100324597892792456),(121,60147638590538854070566944),(126,60486364449180741304786930597185806368),(133,12986944727088460570656),(134,10470228001),(135,15089589791725851959306),(137,282282671486287056044931940383),(138,1843233),(139,36574175444396339576037408),(141,1085494515131949201),(142,1139547611097522389),(143,6678442016945168629896),(144,126458870571104),(146,1445699466153213966),(149,297137347494716231541116469282),(150,50180425894265383641185104880162127906),(152,139104932864114),(153,71032509456153477932859530),(155,14942272545964605792262),(157,69517182640943952485113903),(159,136905305669785),(163,14631010459),(164,123709286916303),(165,119857170497679),(166,1058466322781020314),(167,136354878717985),(168,41875550031800872488483635652976656398),(169,940939013525403965817992208413),(171,1032479775902164654429017956383),(176,1085496717980836020),(181,18136064199188363872485390),(183,126458670039246),(184,8670960626971927199878),(185,131956093378672),(186,3579078221848289452046),(187,10201727009),(189,15033630753),(190,16912449569),(191,309514329630174494103362068497),(192,15571148935),(193,132506923425997),(194,9150643533480057020530),(195,8264843959343528419342),(196,139104932995279),(197,11806208971939372015633),(198,1139547609553813618),(199,542281209391555010140188172302),(200,15435980864),(202,123708950945945),(204,120960977158258),(207,123709823811729),(210,2312459644815663473041492838440974),(211,194621209362531),(212,91819019944070),(213,1017933921571094631),(214,98416089710726),(215,124804368777350),(217,309521583996838996413585424416),(219,14905419600110310195234),(220,92918531571846),(221,1085497266796888209),(222,67707889381440897778180110),(223,1116976274834137118),(224,7383693401798483610300884095459404),(225,1121526615115620416),(226,8671005656366835449920),(230,1324114368224616454),(232,8302025745494313156753),(234,126455112851590),(236,1360215739990261774),(237,72541305209608670076461070),(238,9335065931620184891531),(241,309519467786282299260091490318),(242,11142342353119804121105),(243,1382800026556064457905028199057750219362140188),(244,1139543212648177852),(245,1139539913039536242),(248,8782565638935674197615564604915744),(249,53497365864918742206775310),(250,139104932823154),(251,5111761478491317442441850055294990),(252,50032074285083),(254,19647221536763092773609498),(255,127008291545235),(256,129207314391179),(259,132505043869831),(260,1292566082363932698),(261,136905574113449),(262,138553498501153),(263,10994736881380184383498),(265,34155954793723862473629710),(267,34458075464564892984762386),(268,9298167940976811278486),(269,9187518997333362139250),(271,1117019161760940129),(272,47688082829932397421023843468236267546),(273,309514329630138468605683499040),(276,1139539913509404845),(277,1058470170803470504),(279,72543223819644666194804872),(281,76170444013849974603464852),(283,43223045924703183296651290),(284,11585361481450729627674),(285,94902890714776554564698127),(303,100955857835763100998164497),(305,15101198366),(306,18136064199188913963876374),(310,1378164161628233746),(311,1022662088029581465168818470943),(312,12148170866),(313,12013690994),(314,98968060182643),(317,1080992561818869790),(318,94909384761408148256284698),(320,4594116865210905763658227894359473756846702624),(321,76171182054740908705054750),(322,1414190210337841178),(323,2515288693821595278891962281033762),(324,63140865398124028221031242144504447048),(325,896344759624742151614636867626),(327,15705358563),(328,1121512318041374870),(330,7583834161),(333,10268860530),(335,27505276271257128777539606),(336,136904768807138),(338,139103321694353),(349,1121530463808798926),(350,279805884528870633537433624608),(352,9335174030111239102689),(356,29319808793399880902377501),(357,626463856315019162407330373646),(367,11585073224685896048666),(370,2398346971400487780369),(374,927827290380279867),(379,2398346963154150572049),(381,1080985420631228560),(385,1823976541990764550),(386,139103993389170),(387,1841990940500246534),(388,13691437170),(389,34155991687204313848209440),(390,19647258389713345988214801),(391,5131994389537594796814371133841422),(392,1805998431794724936),(399,1468229558448218118),(400,307039356319764441765379637276),(401,114363102011527),(402,127008761307271),(403,114859537981668596111482906),(408,1139543211641249949),(409,1787984033285242952),(411,15100805277),(413,1139527816330846322),(418,27506087995559712257204238),(419,7343049349592778218679346689310730),(420,57491484122092335728539755907505143818),(421,12175328519691929477130),(427,1824012830304206920),(429,128647155802155),(432,623994323982499126950670753824),(433,8634004010904221769771),(434,8634067138824709456076),(435,557105359801759038414996586510),(437,12987070831177367224352),(439,1085494517749383337),(440,11621714496409299034126),(441,9335137998015349202993),(443,1747451636638908488),(451,5534505157856636559374),(454,1837523629186318408),(457,1769969634775760968),(458,1751918947952836614),(459,581900130225930512271197724686),(460,76473745650166570784825548),(461,1769933346462318598),(463,36272091640008665385730100),(464,15089702383366206349318),(473,255045873156951779398740230154),(476,37783211921946417352228890),(477,10551803340134145040398),(478,9335106467318923386994),(484,1058472919313989746),(486,66496823744058005826723980),(490,14315123814493904920648),(491,18943669410322057190275958781101072418),(494,1139543211104501917),(495,15032860705),(497,14295916658),(498,13691437203),(499,120410819158130),(500,117112149532786),(501,14698569842),(503,14161174642),(504,120410684416114),(505,981901281160478835),(506,4746638510286148659715899820072974),(507,34458075608697675058839570),(508,247603725516224686323537100806),(511,33853944816845430664527916),(513,279798327561762288056119066655),(514,14942425704640249831496),(516,36573953939340721308172335),(517,1139547608681250930),(520,15053106169082507141192),(523,8855419053355559501905),(526,14942074387581001416719),(528,139103321661585),(531,14351832620417824284678),(533,37480722275694266527842348),(539,120410550648986),(540,128656753188978),(541,1058456975187476648),(558,15052993577442286829597),(559,15100739617),(560,16711852146),(563,15052993577442018426905),(565,9335169526510470668403),(568,124259512238194),(569,423402998674928286149736914961),(570,136904768381079),(571,15101304989),(573,16711778418),(574,16980353181),(575,36271464338120168576712728),(577,9335174029561348718773),(578,1010265462141132823407404638240),(579,10201333784),(582,16617317561419300461217300369379508230),(583,119860391796882),(584,15100780697),(585,138555109982332),(589,109412398870107956041179215),(590,1441214007528095776),(592,16643940382),(594,1139534414742790297),(597,14295441555),(598,129208120270962),(599,15705333875),(600,15436898419),(601,1072086299564918101250582765585),(602,1441271737995706424),(604,6491118808599484406086204083363854),(607,70727473587163584075661338),(608,542281209981927381692559122446),(610,309514329630138465305336471566),(614,136904835915929),(615,8634062612682207576178),(616,67705158993091014865190938),(619,827014072463315075702471385119),(620,1040455772897853591),(625,720662262310920328),(626,13282196222757367775272),(627,4427745561524495081490),(631,136905372598441),(633,76171477306278366437572811),(634,120410080165981),(636,1139539913509396685),(637,990912328638890130),(638,13892476958),(639,126458938392782),(640,39881586467469552325583787078661169178),(641,136905372786869),(642,139104395632797),(646,4746638510286148659719198354956302),(647,1080943082922696719),(651,117269973917192983598030929),(652,708169410360348741612343779360),(653,15033663521),(654,1139534415481421978),(655,5111736740242307566282292647551008),(657,14508844018487257410486286),(658,11806749435231946006560),(659,1085494517749325969),(668,309512515282083774287235506198),(671,37782326473739374294351901),(674,123709823811791),(675,111234162421339913628229664),(679,119857237147681),(683,1080983764852793371),(684,991347),(685,139104932921525),(686,4612203982417885093917),(688,517286689366230118061172669833153459150879),(692,7343088965789655503642497999257626),(693,435805674616520401644369838214),(694,134705409843314),(695,71334740861516985543000203),(697,134155586650226),(698,134154512908402),(699,124258908258418),(701,34155069282443883503108113),(703,1085466478122246202),(704,11142342363015744405542),(705,34458075442046894512341010),(706,139104933027954),(707,136905641074802),(708,1139547607003398258),(709,139104664330354),(710,139104664068210),(716,148570637919755583192276615182),(717,279807093454649707523289243680),(718,16644882496),(722,213863065600102),(724,1085491219147604110),(725,1117024664419352673),(726,9335137998014544224463),(727,14094557319),(730,114363102224523),(731,1062978718636040331),(734,16980386000),(736,9187577554573878026354),(740,9150620974240502358075),(744,136355549855856),(745,129207784661199),(746,71335294367430789385797746),(747,130875075059018910893596686),(749,120960977641674),(754,136355147202666),(757,10067533938),(761,15089887040847405711394),(762,1139543212648005808),(763,3514655),(765,27808651491857247890653210),(766,10470211617),(771,911220587444230069240163860512),(773,13577312604387119996975),(776,16980386013),(777,1695879),(778,1765424249612419078),(779,11142914397690499817514),(781,309520072249192106574746091552),(783,14206428078128464511811598),(784,1103501769634365555),(786,815239504021627030),(793,3547423),(794,1135030266030170142),(795,14647165183078376472610),(796,1085496716369961130),(798,219910379552870),(800,23879015370789649801011222),(803,3350823),(805,3219755),(807,19647258394225192691089440),(809,3481903),(811,34155991687194967395319822),(812,74957828291418468139728920),(815,131951059410991),(817,3383611),(818,1080987069696835665),(819,1745043),(821,1711498158918041660),(822,9298276029017134923869),(830,3547457),(831,264946674421302465400494309390),(832,4746638510286148389512016805707790),(833,215512333041766),(835,222109402808422),(838,3187015),(840,1837524727892598790),(841,3187019),(842,3219787),(844,3318091),(846,1558361475654434842),(848,3481935),(849,12322933991431280402446),(851,61146921975065661993044060364001869858),(852,16712007833),(853,123159932780577),(854,76171477279255118197964914),(855,127558852591785),(858,12322785372643577421855),(859,16712106135),(860,2535585955985303143781221217329166),(862,1121528814205984976),(864,1085496717980950733),(865,41875550224929795667250472380984057888),(868,126452830773345),(870,279807093454708262015361998880),(871,3219811),(873,80273610948638),(874,1035908187906162790),(876,1062978718233239690),(879,13023964301730452537376),(880,309514329630138468605683433504),(881,34156139382775536758947882),(884,1058472919582457970),(888,139102919499930),(891,139104597278781),(892,1080944184179867760),(895,1121523866068074694),(897,1058459725644046351),(898,810742502202245148),(899,224308426063974),(900,1116972981198831736),(901,1053922586415644778),(902,1062974317032202355),(903,1080984870673580113),(904,579423948580465089406480007313),(905,37782916774041237999403034),(906,15503999111),(907,14832787659),(909,1121528814138876018),(910,136905372401833),(911,1121528813869990002),(912,91281499948405366939050026),(914,8855491033430806093867),(918,132505983885488),(919,37782916774043986778521632),(929,1139531116342100001),(932,9187564043225106022514),(936,123705326968862),(947,10470162465),(951,9187564043223227007144),(964,1053963273782313099),(969,94905288935630121780789279),(980,2535585955985303166299219354181646),(983,1058460275534078091),(984,24181431293125797785845777),(986,80273610948666),(988,80273610948672),(989,11806208973589243494429),(991,927821796849270862),(993,981864992377716826),(995,1008886590141939808),(996,136354475212833),(998,27808651527870649867649038),(999,123709756219537),(1000,1053962164874338334),(1004,1116976276981882910),(1006,100955857835763100998164494),(1008,1135006073687965820),(1009,34155991763778153507848224),(1012,4169432591649756012561),(1013,1121523314902794354),(1014,15101288656),(1017,16643940416),(1018,11806479223652350337056),(1019,1067469673812541582),(1020,14698045554),(1021,990912325082046578),(1031,1085494517749563561),(1042,18136064199188913963900942),(1051,856711332602670283501880361034),(1057,136354878570574),(1060,579423646275164624718456815648),(1068,66196141712057802028720186),(1075,120410080493682),(1081,10134569024),(1086,66498963705985443386523794),(1090,5111746641952664290868051273179168),(1093,1116976274834145337),(1096,5111761499046967536022721348763664),(1099,14698463346),(1100,119860592492571),(1101,9298280541963484111028),(1104,104576031409769848825667615),(1105,539789007449265794708884676622),(1106,3383583),(1107,2629919),(1108,1135044010866016371),(1109,9298276030116244635762),(1110,10552519480644684996622),(1111,8265132240304329556001),(1112,9150666047626010296409),(1113,10551947470165694996502),(1114,1139547610761887858),(1116,1058459725644046478),(1117,5050916748228279694518374927654944),(1119,1008859099196284955),(1121,3383599),(1122,12986944725439260139551),(1123,1035947767907999771),(1124,34156139369260888915304480),(1126,15100747921),(1127,8892312527214696603738),(1130,37783396411922745173434400),(1131,139103388999794),(1133,139102516559986),(1134,120960977551474),(1135,123709756645490),(1136,1139544862318485724),(1137,116562259992721),(1138,1085496716705276043),(1139,9335169523761758765171),(1140,1085493969134780530),(1141,14020088509750529499165),(1142,309519165923712734181814820878),(1143,11806425149669892284448),(1144,2482463),(1145,119860996128883),(1146,18777536180887004683810397234389057567),(1147,13288808583),(1148,10551947470165694996494),(1149,4868332964277222529890815106695200),(1150,11142315338119512449038),(1151,594273483849566670856806195226),(1152,15033565217),(1153,15200626076826045120544),(1154,9298280541963484291187),(1155,5301854223),(1156,1135043461982617785),(1157,132505379938511),(1158,8892366588004559020166),(1159,14508844018487257410519054),(1162,309514328670813196232205615135),(1163,995363693812990016),(1164,1139543212648366288),(1165,1139544860908748956),(1166,19647258394216945615552526),(1167,264946674421302480245042307086),(1169,3514721),(1170,1121528813870293106),(1172,29319845686888028321480733),(1174,1139547609620652146),(1175,139103389261938),(1176,707150362641645626),(1177,3383643),(1178,3407841001077535926276414782881841),(1179,2842939),(1180,3416379),(1181,136901345615986),(1182,896338411952406284201147883550),(1183,1134987379708313724),(1186,296760454659185583062250184679708034334751),(1187,29319845722916825407553568),(1189,6775072593529606585026371066912782),(1190,51683349887643250088689678),(1192,3547439),(1193,16980353243),(1194,3416445),(1195,1008919572671488015),(1198,309512515282083774287235506190),(1199,1794195),(1200,1139543212446843085),(1201,9298280541963484373107),(1203,1085491219280551951),(1204,19647258394225192422604814),(1205,3383631),(1206,9298140911124588765262),(1207,3416411),(1208,132506252443860),(1209,1080977167783157775),(1210,139104932921458),(1211,2744607),(1212,1204338),(1213,1139543210634641553),(1217,1035913683047817277),(1218,7748434236364347834515),(1219,16711590002),(1220,19647110820264355939139598),(1221,1080987619922919581),(1222,114859759342597481028821024),(1223,14508844000472858901004302),(1224,262466865186225991416331452422),(1225,684613670324084800),(1226,1139531664151781490),(1228,126454307012635),(1229,3481969),(1230,34156139261156903793066016),(1231,1135030266030686301),(1232,9298280541413661376627),(1233,1080977166776803392),(1234,3383659),(1235,94905289007684416478355482),(1236,11806208971939372072977),(1237,19647110820272602746191886),(1238,1135044010866090099),(1239,1080917242319331386),(1240,109416679050661412314103857),(1241,101716705247376),(1242,37783211921949166198521888),(1243,14698569932),(1244,129207382007922),(1247,11142315338119445266446),(1248,19647258394225192691040270),(1249,1085484072388919469),(1251,14697947250),(1252,136347495784491),(1253,1139547610761625714),(1254,129207784136843),(1255,761196308224721041),(1257,1139543212648317098),(1258,139102919475402),(1260,32644945066126123295170586),(1261,139104060407989),(1262,109411771653779054783848495),(1263,3416427),(1264,15168348274),(1265,132506252443855),(1266,1058466323049865370),(1267,120407999996018),(1268,131951059542065),(1270,14020088508102268911676),(1272,14698070130),(1273,1139547609687883890),(1275,114363102093451),(1276,15101305051),(1279,136904365744242),(1280,1117025214578606288),(1281,103915929870492),(1282,1032495794575179479632694444058),(1283,16712081577),(1284,16644882547),(1286,126457662562382),(1287,136353267212366),(1288,16711614569),(1289,16710967353),(1290,136905574187238),(1294,13577312604388663763017),(1296,1139539913039519898),(1297,1121528264047370354),(1299,8892393622246639878282),(1300,94904624852840169098043423),(1301,124259511984242),(1303,27808651491856696322809878),(1304,74962293205176722878677106),(1305,1013424829016227954),(1306,8634067138824910782578),(1308,24181431311140196295327758),(1309,9335174026808475754610),(1311,9003002016999626956948),(1312,9298280541413661450355),(1313,13356005721448725102666),(1314,8486484175187554713715),(1315,1135041810433212531),(1316,1121528813870252208),(1317,132506252378321),(1318,1058473471284396146),(1319,1121528813870030962),(1320,1058466319492538482),(1321,29319698112917294823981070),(1322,14295416946),(1323,1121531012893655225),(1324,950372784764706954),(1325,127007687565462),(1326,12765709902292852490266),(1327,29319845736440270149648410),(1328,23879015370781403396653070),(1329,126458133069938),(1330,1139539913509298381),(1331,11585609240453465915439),(1333,29319698112917294823981078),(1335,132506655146153),(1336,12987052816778052313120),(1337,136904701313177),(1338,16712073369),(1339,1720499),(1340,1121528814071357554),(1341,990912328572190834),(1342,138551150149809),(1343,15503868039),(1344,37781330205425513064038426),(1345,15101198493),(1347,15237370936287136309265),(1348,11806208973589042167833),(1349,309517654397557380915957006361),(1351,139104395567261),(1352,130306826453197),(1353,122105197422654854925770786),(1354,9335174029561348980940),(1355,4612208486017445355549),(1357,34156139369243294849949728),(1358,34155991763780352531103776),(1359,1020159315623764066093530308640),(1362,15436759246),(1363,111225344855148633803726895),(1364,12987503185538090393632),(1368,1008886590141939745),(1370,136904701657257),(1372,8265073670418691309601),(1381,136905574195431),(1384,70427603630808318149271692),(1390,139102986313901),(1400,3514715),(1401,5050916748228279694518374927663136),(1403,8707921672962785788108),(1406,16980582581),(1409,15101173963),(1410,309519165813032273038830600224),(1418,127000640020519),(1420,1878069771875614780),(1421,11806461196059701379097),(1428,37783396411922745173442592),(1429,11843219566322291834911),(1432,1139547606466494494),(1436,1139547611030405333),(1442,1228883),(1443,1139547610761879756),(1447,1008921229322182800),(1450,19647258443765338347929626),(1451,1878069771875745852),(1452,13577366650333239771216),(1455,34155991687204313848217632),(1459,98416425255046),(1464,15503376519),(1465,29319845686869884500394006),(1466,127558852821063),(1467,13577366650333038387277),(1470,139104060145821),(1472,120410080518298),(1476,1558327940617035802),(1477,1622169),(1480,127008761307302),(1481,14832853149),(1482,1139539913106366621),(1484,16711999657),(1485,123616834470152191827386402),(1486,1892487),(1487,11806479192865622130720),(1489,1080943079298834479),(1492,1135026959375114270),(1493,1139539913106604205),(1494,11806479192865622065184),(1495,136905372786914),(1500,96718677547955175890878481),(1501,113808983597131),(1502,1121528813870399654),(1506,113259361722383),(1507,13577312602188029493265),(1508,1022604971449958754996294475818),(1509,113260167282715),(1510,131951865233435),(1513,12322934001327489499150),(1514,113253993013263),(1516,98967590600762),(1517,98967590600734),(1519,1139547611097038878),(1527,1139543212648366256),(1528,12322906976431257542726),(1529,12322906976431257542670),(1533,2957607),(1535,129208119345182),(1536,123709286916241),(1538,990912328102027403),(1539,1058466873409249419),(1540,1008923428546789520),(1541,932325396946477086),(1542,12987016787981905813536),(1544,13577348635934797389872),(1545,1085466478122246174),(1550,13355929156955920621615),(1551,15771574302),(1552,129758144315435),(1555,129206643695786),(1556,12987016787981637378080),(1557,9298086833846011830353),(1561,10133684248),(1562,9298240006262598221958),(1563,1116991675178483832),(1565,13355924648408021327914),(1569,124806650757288),(1570,98967590600871),(1579,127001244287006),(1580,136904432885932),(1584,1053941280395296874),(1585,2292167328366708793777896890294289),(1586,98967590625448),(1587,927840490828922958),(1593,1008905284121591904),(1595,225322920576877649162462814222),(1596,1035926881885814886),(1601,11806425149670160719904),(1602,1621361843598065703),(1604,2398328957001978265617),(1607,86441553675605619815735313),(1611,91284746525813397331984424),(1618,1139539912234213546),(1620,1085496717511073962),(1623,13577312602188029632529),(1624,34458075608697675394416658),(1626,106390084321065885076029457),(1628,11585483105583132950578),(1630,1121528814205984849),(1639,9335169526511208923343),(1648,132505379938449),(1649,132505379643537),(1650,11585037196439035723823),(1652,6368958896100940945220405467365416),(1654,72845455256526777952116878),(1655,101167016362023),(1660,86441553765684210439553055),(1661,11142306355109513519118),(1674,1121528812259319953),(1676,10551893420373096783894),(1677,136905573703833),(1682,7859263322892843270280),(1684,23878683284360327426474001),(1685,11142761224169368928294),(1686,104576695564622343550132250),(1688,1008927826593300624),(1693,8043708243427744768027),(1695,1059696320886729280101571313679),(1696,136905372786872),(1698,626446022704158281875865084041),(1699,72845418363038630533013646),(1700,66498483964537087903039633),(1701,139104932765880),(1703,66196547657538609962229900),(1704,264946673867810079443064709137),(1705,8080601732130087682126),(1706,136355146301483),(1714,8855491110951476633678),(1717,16644882462),(1718,1080962878159519856),(1719,539769061058762446553242501160),(1720,594245071879327059109264850984),(1722,9298212975316300472413),(1723,123159127375905),(1724,1139531116342124698),(1729,309517351944682983435171766286),(1730,86446239810682816666394656),(1731,12322861933837510909966),(1732,113253590360079),(1733,94909975115782900746747951),(1734,1080992560945946667),(1735,128658296430698),(1737,15571148998),(1739,981883686357368922),(1740,871584749913088801011032358944),(1741,1116976276981882938),(1742,9298275989428407902297),(1743,9298275991627162722397),(1744,9298086840441269624910),(1745,9298239962829606887517),(1748,940910601039015841510602686524),(1749,74961075593972016821092472),(1751,1139543212648317100),(1752,1135026961186545691),(1753,1085481873164558512),(1754,8117414155483744403483),(1756,16644882490),(1757,86446239531406310368337942),(1758,15234949258),(1762,136349106462736),(1765,86447051521447660141928462),(1766,1135035757279698987),(1767,126458467917914),(1768,136355548913776),(1769,131956831314032),(1772,86446239810629487265308694),(1773,1117019710979915896),(1774,1720391),(1775,1139543212648317117),(1777,74961481197161656525832312),(1778,12322888955985366671374),(1786,136354878668890),(1788,128103306305670),(1798,119857236893723),(1799,2312459644815663563120083462258719),(1810,138553901154425),(1811,126450683093025),(1817,94909827478717237681414170),(1818,648571678091763770),(1820,103916265373852),(1829,12765561280206010277919),(1830,27808651527885493341773846),(1838,128657893703713),(1841,7181131819),(1846,10551947481162623221791),(1848,32342160285471893740584991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa0d8ca930041 0x125c553841f0846 0x30c36886fd1852 0xbbe1d5809304a2) (w 0xcfe15f82c31b2d 0x18520fcc1f91031 0x349420a442d8736 0xd545c040f181e2)) (q (w 0x14f61d7891e8a67 0x1f222a0c28f1155 0x389c430454b8b3e 0x163e22f817a8ae3) (w 0x5b448083370ecd 0x5ec041810c8b2f 0xcda2cbc597007e 0x117c08180f102da))) (q (q (w 0x362cb800d02da 0x5ec2d082c50f91 0x40c0938b710ae2 0x340b6817b0b2e) (w 0xfb40a0843c801b 0x3c46028ab081e3 0x146a081c51b001a 0x5f2081c1031726)) (q (w 0x146c1f681410e86 0xd54077831482fb 0x834558846f0056 0x146c0bd800d02fa) (w 0x3b453e417d8206 0x57e038802f02be 0x1c41aa8d4f0629 0x240428d817b02da)))) (q (q (q (w 0x5741468232887b 0x3ac1f689851726 0x340b6843d1562 0x5762e2851b02f6) (w 0x5740a181411561 0x3428d810302fa 0x11940b684a28207 0x1f3c3b3415d8206)) (q (w 0x40e081815d021a 0x112086c8e30739 0x11605a80b903de 0x10ba0aec9770d69) (w 0x1a7c4b788a10c6a 0xfca0becbf10686 0xc4c1bf8383079a 0x3bc0178ab083df))) (q (q (w 0x7bc18a82190cce 0x240428d800d02da 0x152a017c17b020a 0xfcc18983d1120a) (w 0x3974035802f01c2 0xf7c1d185c502fa 0xc5c6bb81030d56 0x5ec082800d0652)) (q (w 0xf42017c3d9022a 0xfcc310831311c2 0x138c0708d4482fb 0x5f60be806a83df) (w 0x86617982f10025 0xd0c34f896f106e 0x1c40be8e5d17e2 0x83423e81ef1562))))) (q (q (q (q (w 0x5b41ec89cf005e 0x1aac480851b0746 0xca418b8d770206 0x4540bd8105001a) (w 0x4540bd8105082a 0x5f64ec8020805f 0x2e2a0f7c3e30825 0xbe08a817b005e)) (q (w 0x5ec471810514a9 0x15c42d1802f1202 0x15d2106c02f014a 0xa361f182338b0e) (w 0xf140bb81950ecd 0x53a017c02f041a 0x13c4354414f822a 0x2b402080131a8e))) (q (q (w 0x146c0bd816d012e 0xa6c55841779202 0x34013893b02ee 0x6560b684a702f6) (w 0x48c67182c70029 0x5607f80eb0956 0x1b418a85951a35 0x345400a8ab102ee)) (q (w 0x146c006847d1482 0x5b4253817b1202 0x352200ac16f032a 0x12ac20a831501c2) (w 0x15c20b7c0ff01d6 0xbc0b684a70b46 0x3bc055831482ef 0x4c0b1848f0462)))) (q (q (q (w 0x2e40208a7d02be 0x2ac455c8071015a 0x240428d817b02da 0x41419484188157) (w 0x7d449d829b0156 0x40c006801502ee 0x5b401784a702f6 0x28405c4015829e)) (q (w 0x3840ac829314fa 0x340b684150246 0x3ac07f8011005e 0x11f418a807b014a) (w 0x5f203dc0150956 0x5ba055c3890a22 0x240203dc16d00f6 0x340b6807b0086))) (q (q (w 0x10e07f85fd01fe 0x11f42a584cd1359 0x5408180a5004e 0x29ca03dc1150a36) (w 0x152c00a80ad858a 0x28fc0f740e1822a 0x3ac055831481d7 0xd0c14c82930246)) (q (w 0x1041168e5d0026 0xb5405a80b90dd2 0x21f4094814b00ce 0xbc0b6815b0056) (w 0x35dc08186ab07be 0x2ac40388015014a 0x240428d800d0086 0x56070807b022a)))))) (q (q (q (q (q (w 0x10405e81ed024d 0x8d42b780b88057 0xac10c801314fa 0xbc0b68105062a) (w 0x340218ab100e2 0x3bc076807b1202 0xae08a851b002a 0x4c18a823101a5)) (q (w 0x52c05a80b90082 0x3b4077802b115e 0x2ac4038807b002a 0x5b408a851b1202) (w 0x10c0178103001a 0x255c340400d8b1e 0xae09b8a92802b 0x82017c95303e9))) (q (q (w 0xbfa020c6331a32 0x10041ab404385b2 0x46424a810b0362 0x18643628a890602) (w 0x1b7c1b540718ce6 0x2ae237877e80f7 0xaf205ac4ad019d 0x22fc42740b989b6)) (q (w 0x2f4540886a817b 0x3860b986f881a7 0x3ae0d181a10485 0x3b640c8cf9102d) (w 0x3be12187250481 0x39b207fc4451409 0x20443c5844d0442 0x21d43ed885b10d2)))) (q (q (q (w 0x25428d859f0fe6 0x218c22682208207 0x1434000886f0f0a 0x277c49c809507ea) (w 0x18bc32980eb0c56 0x8aa000c51b115a 0xf64537833d030a 0x2d44cf809b0866)) (q (w 0x25425e8001095a 0x22b4315896f0042 0x6c417f40018a36 0x16413c845906ae) (w 0x884538845505b6 0x206442d877d096a 0x4428884f1006 0x194c33986c501d6))) (q (q (w 0x18ac31788a51272 0xe2c0108093115a 0x608180950a36 0x225204dc31714c1) (w 0x14a45be41038f52 0xbfc1b98c36822b 0x45416a82f105e6 0x35542b48a28822b)) (q (w 0x84408813d110e 0x46408a81028233 0x24e44b789df0ce6 0x24c67c862b114a) (w 0x21a43e488110042 0x42cf87f310b6 0xcc44ed8c428207 0x30c4ef89b08247))))) (q (q (q (q (w 0xc5c05886a50d3e 0x29bc27584a90d5e 0xd0c4ca833117b2 0x201c3d9880b004e) (w 0x24c00081f9027a 0x40c1c580b50042 0x2f6418b880e824f 0x26541988a610746)) (q (w 0x202c013834317e6 0x18bc350838b016a 0x97439f414b82ce 0x1ad41d183ad06de) (w 0x318427586af062e 0x218c01389950662 0x18bc350814b1c1e 0x12f405a812702ce))) (q (q (w 0x24c08180010716 0xe1c40541278042 0x112c4a2810500d6 0x7e409e8db11022) (w 0x52e049838b017a 0x204c03581051289 0x53e40287fd1022 0x56641381e31129)) (q (w 0x36743b582b900e1 0x1b1453881e310ee 0x20a4212836a80e3 0x3dc08280710eaa) (w 0x1c6362815900d6 0x257408282b9090d 0x206c434886b00d6 0x24c1c5814f00e2)))) (q (q (q (w 0x2014696880a80e3 0x221c6ba88d4829f 0x53c70788631042 0x194c0758071110a) (w 0x18ac31788a512de 0x24c093814b02ce 0x40c1c584bd0042 0xb540f94071801a)) (q (w 0x1d6a093c5df0aa6 0x27c33e82d51636 0x307418a86eb0676 0x12a409385110a6a) (w 0x8142758a6f0126 0xcc442a8d970042 0xe2c01380b5132a 0x22943398b1a813f))) (q (q (w 0x3dc0828dd90eb6 0x8c21382d0824f 0x230c3318dd9137e 0x35bc3fa8673114a) (w 0x7c43688a7106ee 0x8144e0824b048e 0x24c093806b10aa 0x2ca422984570042)) (q (w 0xe2c04f885d05ba 0x216c40188510f82 0x1c442786ab1032 0x2042000c0010206) (w 0x132c5f740238b3e 0x176450184070826 0x18442ef89db11ce 0x46408a8529019e))))))) (q (q (q (q (q (q (w 0x24e44b789df0ce6 0x8467c862b114a 0x41c5859f0fe6 0x54c3c540718046) (w 0x24e44b789550106 0x33e4172862b1b8a 0x1fcc44a82dd0042 0x8c038813d0b3e)) (q (w 0x1a42038c00d0002 0x2c45f9826f0656 0x3224352867301f6 0x1cc4259818b049e) (w 0x124404187531116 0x840498d830eea 0x202c1a180a91026 0x12f440387b30ffa))) (q (q (w 0x27e00080710146 0x12fc15c88cd0061 0x2a444282dd12ba 0x24c7078821110e) (w 0x12f404f813d0042 0x403880a30716 0x12443ad4071801a 0x27e40c854f02f2)) (q (w 0x228c69480830e71 0xb740108093040a 0x206440180a910ba 0x167c0518855013e) (w 0x6038800110b6 0x236a038c0a5141e 0xa7a04fc3e314ee 0x104c07b856d0dee)))) (q (q (q (w 0x258418a40a98832 0x25ea054c0a90996 0x29bc633831504b6 0x27c67080a911ae) (w 0x354439b8205004e 0x211440088170042 0x2a60008071016a 0x2a205ac4eb0d5d)) (q (w 0x25b459440a9814a 0xae40fe4103909a 0x21143bd8031040a 0x20fc0518083119a) (w 0x8418687370206 0x205c42682dd1096 0x1c400088011132 0x152038c0a50152))) (q (q (w 0x216a054c09500be 0x29441e41038b3e 0x6006800100e2 0xeac038c1170041) (w 0x2044402880d0233 0x87414041279002 0x266c329854d047e 0x1f6c1d5825111ea)) (q (w 0x167c6e8862f114a 0x12f4010809319f2 0x167c434414b941e 0x213a0a5c14b029f) (w 0x20f442d88570232 0x49e00081270296 0x266c657832f0255 0x18bc06382d905ae))))) (q (q (q (q (w 0x9641d787b10af6 0x4f4043874511f2 0x2cac24e412b8fb6 0x20c3c582db0297) (w 0x167c25e888d0256 0x49c0008023141e 0x111c21541038206 0x1b4437e84950d4e)) (q (w 0x94452980c3076a 0x40e0528102824f 0x33ba095c44f1321 0x34081415b81ee) (w 0x44c44141038fe6 0x1ec447830502bf 0x12f445887650572 0x219442b880d0206))) (q (q (w 0x57a0b1c001111a 0x12f40b1810500d6 0x442b880d108e 0x12f4089415f8206) (w 0x57c051888302c7 0x4423880d10ae 0x464402415f8206 0x15320b6c8011022)) (q (w 0x1c1a0b7c3ab0502 0xb6416b816f1736 0x22944cd8673093a 0x5de25e88b30c5e) (w 0x3dc0b1806b110d 0x1f6c425886902ee 0x414243417790ea 0x23bc43182b900d6)))) (q (q (q (w 0x19cc08c80211c1e 0x5dc25e88b3114a 0x44c431417982da 0x5e407b806b0232) (w 0x4660b68177097a 0x12540db844706ad 0xec41da85b3056e 0xb5c010811711de)) (q (w 0x19cc362849d05b2 0x19720bcc7bd1082 0x1024064826d0606 0x84128808b1452) (w 0x7407b806b108a 0x229433188f91166 0x4643de883f02f2 0x1c208cc16d02ee))) (q (q (w 0x46442d884f082e 0x1c60af81030002 0x222a08cc0830129 0x19044c483171716) (w 0x57c0108d8904a2 0x1c4051880b0686 0x46434e416d8206 0xebc18b87310836)) (q (w 0x1a9435f838f0162 0x846c482510186 0x202c1a1816d01ee 0x28c0af88070f66) (w 0x1e1208cc10300e2 0x37341d18763094a 0x31dc30382b905b6 0x23bc6418887175a)))))) (q (q (q (q (q (w 0x8470782510126 0x18bc452899b0ce6 0x1c4051815f097a 0x46473681190206) (w 0x1cdc6a880208233 0xb74176884d054a 0x198c73182d082db 0x21140b6849d0ce6)) (q (w 0x57c08c88011132 0x46608180710146 0x21745e382a50e71 0x1bf416e80950b62) (w 0x30c4e0890f0806 0x841288093040a 0x20f4401885b10aa 0x57c08c87c110a2))) (q (q (w 0x29408180710146 0x2040d2802080e3 0x19cc3318e328233 0x4144c9415f893a) (w 0x1b14035881b1852 0x33e441088a50146 0x206425e87e51c1e 0x209c08188170ffa)) (q (w 0x29400080711046 0xb6c17b4001801a 0x12cc0104071825e 0x40e22284970da2) (w 0x1e2c0818c071bb5 0xeb40c783ed00e2 0x1f6c4088869010e 0x167c5078dc510ea)))) (q (q (q (w 0x19ac28540718002 0x18c603835f088a 0x115c24b40878142 0x119c2424103874a) (w 0x40c15885f302db 0x33b46a78ce082ef 0x30dc03cc19300f2 0x1da432c811b04ee)) (q (w 0xb745cf808702ee 0x4541258247112a 0x194c33986c50972 0x18ac31788a512aa) (w 0x4a401087db10ea 0x14a437888e6810f 0x2a4c4b4417988de 0x5ee15a82b1039a))) (q (q (w 0x40c0bec48d0909 0x5ec5cf867b1246 0x43c1cd83030c86 0x2820bdc2dd01f6) (w 0x189461b40a18402 0x46c0c980a100f2 0x5e444a817b0ed2 0x2e74043816901ee)) (q (w 0x4bc09c81350f16 0x21d450784bd0252 0x1e62cf80210fb6 0xd5c1a5831b14c1) (w 0x116410186990606 0xbfc549826b08aa 0xb7c02c822105a2 0x19cc315893905b6))))) (q (q (q (q (w 0x1962043c167114a 0x92c123826902ee 0xb745d68b9f059e 0x21c3c58115112a) (w 0x229449c86730d8a 0x10a403c81670c56 0x1f6c43a8a0f09ee 0x84049859f0042)) (q (w 0x167c507881110d2 0x2e02038c0710002 0x5ba03ccc070266 0xfb438440878de6) (w 0x301c21f8b9d0143 0x4a44838166822b 0x11bc04388a5022a 0x12f416c82db0f16))) (q (q (w 0xa1208ac88d0fb6 0xdd42158321025e 0x3034614833907f6 0x198c4cd89230a9a) (w 0x267433986790cf6 0x13dc2148115093a 0x22341d588750b8a 0x42cf888d052a)) (q (w 0x456507802300e2 0x136c35281c709ad 0xb7458280c312d2 0x223444a83ab04a2) (w 0x167c04988750fb6 0x45401180710042 0x2f4a038c14f141e 0xe5c061833d0d4a)))) (q (q (q (w 0x1ecc4038d8904a2 0x24bc18a41158756 0x4ce00084ad09f2 0x12b41f589e10d59) (w 0x1c4099c0010266 0x19cc021808680e3 0x29344e680da8087 0xa423882a916ce)) (q (w 0x289a014c4ad00d6 0x3c1ac85290b5a 0x1fcc0528070810f 0x176c4b840718266) (w 0x257c6ed414f93f2 0x27e4000416f86be 0x19cc45283ba82f3 0xb6c010849d0126))) (q (q (w 0x1c240bc8c070f16 0x1c4408895f173a 0x5bc0a7888d0002 0x167c00080711096) (w 0x53e16e830c80e3 0x4ca0b7c737109a 0x4cc3f980a500e2 0x35541dc4071801a)) (q (w 0x1e2c024812f0abe 0xeea024c59f112a 0x1e2c0978221120e 0x283c43a87db10d2) (w 0x4ce22280230b3e 0x212c4438093137d 0x616026802082f3 0x152c0008b930265)))))))) (q (q (q (q (q (q (q (w 0xc541f080008267 0x1c4000846b06ca 0x1246cf88688317 0x8c0c5805f0b3e) (w 0x26da011c13300e2 0x1260a1843f0a66 0x28453f8de3087d 0x5dc5cf40a18092)) (q (w 0x65633986c50317 0x12bc2cf87150141 0x403881330046 0x11ac4db83648047) (w 0x4bc16d815e8143 0x230c11f41339022 0x355404982510086 0x212c4088869111a))) (q (q (w 0x12f42cf80210fb6 0x1fcc006802300e2 0xc940ff87088047 0x1c4000800f095e) (w 0x2e440ff81a882bf 0x57a0d8c325001e 0x8e011815f8ab2 0x254c0498ddd061d)) (q (w 0x12520f6c3eb0042 0x10142e6831107fa 0x1b44391863d0d0e 0xea41d2824703e2) (w 0x3554049818f1382 0x7b444a82dd0042 0x204443a84bd07d6 0x4011884b10d2)))) (q (q (q (w 0x296a0f7c0710f92 0x3c1f581b11b7a 0x8c00081ef0363 0x17c22d8b2883df) (w 0x40f687751026 0x201440081ef0046 0x125402086d083e7 0x3dc08284451b36)) (q (w 0x29fc49889f10332 0x7cc400842907d6 0x10640280010046 0x63c0f9cd890041) (w 0x30a0fec80107d6 0x7fe010809304a2 0x111446e8db306c9 0x1b1417e85b3092a))) (q (q (w 0x22941d182450ce6 0x24c68c818f123a 0x1c40f6805f0042 0x401183eb03de) (w 0xbb47318264841b 0x1c410688451796 0x3dc4f8420d8082 0x8c000820d0433)) (q (w 0x1e240d788aa841b 0x2e4c10eca350ff6 0xfac53f81ed045b 0x111446a884c8463) (w 0x8c46a981991af2 0x1040f78071041a 0x8c00083eb14fe 0x255c1b889a683df))))) (q (q (q (q (w 0x8363bf812f0042 0x20fc0f6886b045a 0xfac53f81ef10c6 0x104011800100e2) (w 0xeec222822083df 0x5cc3c38bcd09f6 0x63c1d587d310e2 0x9445aa422d8126)) (q (w 0xbb44238205046b 0x8b611688451796 0x1e240d681af08e1 0x8fe1f5846f0ff6) (w 0x841f58a7f045a 0x213212cc0710002 0x255468c8da905ba 0x366436886c70c66))) (q (q (w 0x111420a80f7020a 0xfac53f822d043a 0x403882590042 0x9660f780410046) (w 0x81412882190a45 0x218c432802112ae 0x402081ef04b2 0x106006802300e2)) (q (w 0x6860d085810fa5 0x401181b10081 0x17c41287768083 0x401181ed0462) (w 0x1c441087fd040a 0x1043f28bd5102e 0x401181b1001a 0x1e2c1b88d8a8047)))) (q (q (q (w 0x24c6948dc5032e 0x225416e80211aaa 0x283c4fc80a10946 0x239a020c59f1022) (w 0x1a9c44a86f10a22 0xb6416e82d70252 0x30c4e0890f0dfa 0x24c128840308ee)) (q (w 0x4cc0108d550f16 0x1f6c4088041111a 0x12f42cf8a0f10ea 0x1fcc03880230002) (w 0x118c53d849e8083 0x402080230143 0x133c48482ac8267 0x13ec6de827301be))) (q (q (w 0x6643c4821d1156 0xfac53f89f9146a 0x8c038813301bf 0x37a011c0010082) (w 0x5e440840418142 0x8e006802280e3 0x401181b102be 0x8e30986c88003)) (q (w 0x1e4a050c4490719 0x198c49989550ac2 0x37e16e86730cea 0x30442a68225050d) (w 0x137415982b705f2 0x1d943af874d0ec2 0x20c39e41338572 0x5e60008a0882bf)))))) (q (q (q (q (q (w 0x6c6094844103f1 0x7b641489170bbd 0x37d20f7c0011b71 0x40f78225827a) (w 0x1e2c23781988463 0x9660978129112a 0xfac4408d791331 0x1dfa12dc1290b42)) (q (w 0x2aa12ec51d1af2 0x96c12c40ab88c6 0x5e4000823103de 0x27c408486c88463) (w 0x177c2b68dde84b3 0x1d1212dc52911c2 0xb54500830d19c2 0x14a447085df0b16))) (q (q (w 0x131c61d42698042 0x9a42f28d5500e2 0x18ac31789df0ca6 0x21fc425802719f2) (w 0x27da038c02110b6 0x27c10f8a311216 0x333a136c9790c26 0x21a213bc28f125e)) (q (w 0x9dc134826d0c22 0x24c109407180e2 0x212c446826984a2 0x223443f83ab0042) (w 0x1724641426d9096 0x22943a286730106 0x21fc1288cf918c6 0x21a4010884b111a)))) (q (q (q (w 0x184c2d5428184da 0xcec23c8544850b 0x8417282d50b92 0x15d42c680f4850f) (w 0xfbc08388db01ca 0x1ebc0a3870904e6 0x10841e280830646 0xa1443482870e8a)) (q (w 0x396038885b0502 0x1d1416d81970f15 0xef46a88b55094e 0x94407288871aaa) (w 0xa0414288690042 0x2254038888d10b6 0x7bc11881790002 0x1b64005890c80e3))) (q (q (w 0x280418a83790826 0x96c47085df0b16 0x214a005c0270a52 0x168442185e51c1e) (w 0x2e010800b01cb 0x9dc0c1809f0629 0x1d84210873c813f 0x27c00540f590c2)) (q (w 0x2182005c1790002 0x4cc1d183ab094a 0x320c47786070b92 0x842e885a104a2) (w 0x22944cd86731086 0x210a04fc4f70c5e 0x27e04f8167120e 0x404f80e50041))))) (q (q (q (q (w 0x8c40f780710016 0x3dc1f240e582f2 0x20402a86d51172 0x31c2e483230f5e) (w 0x1cf415c8083078a 0x1684430828701ea 0x1562e8802104a2 0x1cf45aa81970b91)) (q (w 0xef46a88205094e 0x8412880550bca 0x1744429802310c2 0x2c0bc80010b42) (w 0x39411881ef00e2 0x2e00080711c4a 0xb2a011c5291401 0x11c2011c0230746))) (q (q (w 0x8c14785e50472 0x24c0b3862b1272 0x8e010884307d6 0xfac2d781ad08e1) (w 0xa3c02aca2b001e 0x8e011808700e3 0x21a2043c4631371 0x21e043809f04da)) (q (w 0x35541288093121d 0x26c20d409f8042 0x8fc46e8109067a 0x24e402c878308de) (w 0x99c1f581670c56 0x1684483828f08e2 0x17444218087013e 0x36f42f540238046)))) (q (q (q (w 0x3c2d78055035e 0x7bc24983eb0046 0x2c11881790002 0x303422289b88017) (w 0x21a448381588047 0x9c42d85c511d2 0x95c00340558716 0x2eb4641827904aa)) (q (w 0x229449c86730f26 0x14e445982650c56 0x2232003c13d05ba 0xb7400080550296) (w 0x5e4408885b0016 0x99c07f89e280ab 0x24e40ab879310d2 0x4f416e88b30c56))) (q (q (w 0x2eb4064821680b3 0x19cc3c982d1173e 0xb7431588a51272 0x25e46d54087827a) (w 0x87c36384970746 0x1714434866d02ae 0x1c5c20a409b90b6 0x184c04d89e30b52)) (q (w 0x3dc04381670102 0x4f416e887500b2 0x30d202cc81110b6 0xe741ae834f07ca) (w 0x184c04d8a33013f 0x3dc04381670102 0x212c02c888d000e 0x21d40bc84f700aa))))))) (q (q (q (q (q (q (w 0x204416e885b027a 0x156000800b0b8a 0x1666dc813d1b9d 0x1be16e806f0241) (w 0x9c474809b9b9e 0x320a072cdb90716 0x24c2e88167114e 0x36e416e80e50042)) (q (w 0x5e4005805500b2 0x25e451840e58002 0x210c39e820711ca 0x164010830d0b42) (w 0x27a07acdb905ba 0x28cc0b380810c26 0x21b400380f7010e 0x13dc2e885a11086))) (q (q (w 0x3d404d8dcf0b8a 0x402c80e51b72 0x1560bc80550016 0x21a202cc4f30b51) (w 0x1c244fb8059043e 0x212c21c83c7040e 0x17440b38cf90102 0xc3412880870e8a)) (q (w 0x27240108a8104ca 0xb742e2887510b6 0x2d5c315409b8bca 0x16840898852813f) (w 0xf0c08c805881cb 0xa540d9405990a6 0x210c02c85d10a26 0x1684429806f01ca)))) (q (q (q (w 0xb742e285e50136 0x2c00081ef044a 0x150202ac17900aa 0x1e2c384846906be) (w 0x266423b886080b3 0x42402c82590b42 0x1fe44f888670332 0x4097812907d6)) (q (w 0x7bc02a81790b8a 0x11142e640598016 0x15d414785791372 0x2554167826708e2) (w 0x592037c3eb1272 0xb74037862b0432 0x5e400081ef00b2 0x2e22005c0550016))) (q (q (w 0x156225862b12de 0x19d202cc22102cd 0x2fc244406f82ae 0x279c52884fb1952) (w 0x28ba008c3eb0022 0x26e22580c11776 0x34000800b0b39 0x29244d98d408003)) (q (w 0x2f144e0400b8076 0x309c16a81fb0042 0x2fbc1e9824503d2 0x302445440bf9232) (w 0x427480bf0016 0x16ec2c88ce0817f 0x140c3b740e59232 0x1dba07ac03b0a4e))))) (q (q (q (q (w 0x226c503807d0132 0xabc14b840d0152 0x10546a08acb01ee 0x3d46708963120a) (w 0x2fc00084e901ca 0x26608e831480fb 0x1f4054c4af175d 0x156c3b7407d8002)) (q (w 0x2fe274803b0a4e 0x2fe05f811d19c1 0x3fe48282ab0829 0x2bdc55a852d1889) (w 0xcc2568a4d02c2 0x13a44ba403389d2 0x44e2778748820f 0x97c03441198002))) (q (q (w 0x22944b589231b0a 0xc0401086730cf6 0x3504157871f048a 0x1f408c83a3020e) (w 0x293c3b740698002 0x403e803b0a4e 0x2494670403b80d2 0x1f4034803b0233)) (q (w 0x155c063403b8002 0x844f48bc50616 0xec33285bf055e 0x3192034c00109b6) (w 0x141c284837b0452 0xc54479852f0996 0x13b403485930b22 0x35c03f40698002)))) (q (q (q (w 0x31c20a8129012a 0x2f1462c8a750546 0xc5401089e90542 0x164c2e182af0076) (w 0x403485bb0b22 0x155c280885680d3 0x25ac35a80ae80fb 0x153437e86f312a2)) (q (w 0xc5c01089e9178a 0x16fc2c884db11e6 0x27a45af407f8002 0x1f426d807f055e) (w 0x12bc52b800080fb 0x212403e85c30b76 0x401d866500d2 0x254407580c280d3))) (q (q (w 0x1f4c438801880fb 0x25b203fc857111e 0x153454e86f3150e 0x844f4889100fe) (w 0x15ea057c03b0cca 0x1cec435886505ba 0x35e402883f017a 0x11fc4d58111131d)) (q (w 0xdd419c83fb000a 0x1bf430588c5092e 0x12dc03e807f0da2 0x27a40578bc51122) (w 0x35c25e85a70042 0x1a4000803b0cca 0xb545be809c80d3 0x35c422387cc80ff)))))) (q (q (q (q (q (w 0xbfc16781e10ace 0x19cc544807f05fa 0x14c431588a51272 0xe941d48cf9042a) (w 0x20346b6876512e6 0x2be20b8557108e 0xac42f98467024d 0x35e12880c7056a)) (q (w 0x2b74117847d0339 0x85406b80810176 0x1ef444c8c670eb2 0x169c1d583b11082) (w 0x13b41d185c5097a 0x13dc010803b082e 0x1a401d80af0002 0x35e010800109da))) (q (q (w 0xd1449c85671451 0x25cc67c83430c56 0x476423880d1106 0xbb405d847d15b9) (w 0x8144878b550102 0x200444c8c67108a 0x841d183ab04a2 0x13b45ce8df901ae)) (q (w 0x40348afd015a 0x37e401080d7023a 0x105c57e8b9d015a 0x3f2034c0010076) (w 0x19cc2a486370dda 0x229437e82b50562 0x94448780c3018e 0x85401089570a32)))) (q (q (q (w 0x2bf40568c73090e 0x1f1440284ed09b6 0x219405e883f10be 0x1a441f8865074e) (w 0x472034c03b0002 0x1252057c417015e 0x3e4246839507aa 0x23c45289231166)) (q (w 0x31c339867b0116 0x20043de88990eb2 0xed412888ef1082 0x105c01080af0756) (w 0x2be0008b99015a 0x844ab8251018d 0xec05780bd10ca 0xda42c985c3055e))) (q (q (w 0x1a42dd8591062a 0xc0f340698002 0x201c3d9880d0ea6 0x164435b40038126) (w 0xe4418b88f30832 0xc67c862f0d42 0x171425e85a702ea 0x148a001c093015a)) (q (w 0x9441778111040a 0x215c10a82bd0616 0x1f044288d970eb6 0x171404980031006) (w 0xe0568afd1732 0xac454e85f30141 0x854211841f056a 0x319c15e830b04a2))))) (q (q (q (q (w 0x210442387bd0eb2 0x2bf45cc8003107a 0x23bc6e54003815a 0x1ad4352867d0c66) (w 0x123446240a18126 0x23c45289231bb2 0x31c339867b0116 0x22643ac825111de)) (q (w 0xda405088470f7a 0x16444798315062e 0x136c2e185bb055e 0xe0568003096e) (w 0x14c419e8c2118ed 0x31cc00a8a3904a2 0x20fc42780bd10ca 0x840018957100a))) (q (q (w 0xec0348b9915fa 0x241c35c40038002 0xeac447880d05ba 0xb7406f849c802b) (w 0x211c400884d12da 0x5620b801500d3 0x21ac43282dd0295 0x286402883f109e)) (q (w 0x112c24b81ff0da1 0x1ecc4018813101a 0x241c26240af900e 0x35e42b888f0177) (w 0x1b8445287df0085 0x169c010825119f2 0x43c04840fd897a 0x1042048c1390742)))) (q (q (q (w 0x9bc35a8b05065e 0x248c24b802104a2 0x1274339867b12d6 0x1f04428885d05ba) (w 0x2be05780d701fa 0x5405780691079 0xec00080030142 0x564d788008007)) (q (w 0x223c010897303c5 0xb74037849c80d3 0x5403483ab109a 0x1c8401040af882e) (w 0x23424d82eb041e 0x254431989a5093a 0x1b4436281a70cfa 0x1a0c24b86cf0c96))) (q (q (w 0x204c400880d0896 0x23625e80010b4e 0x1dac43b842307a9 0x4140608a6b16e6) (w 0x2222060c13d01ee 0x30403581630176 0x1b82035c4bd0b4a 0x1ac42640bb852a)) (q (w 0x169c04680690176 0x2d6402840698002 0x1a541c9832d0672 0x125c08184530d06) (w 0x25ac4cd8923118a 0x127433986790cf6 0x20f442e885705ba 0x2bc034880310a2))))))))) (q (q (q (q (q (q (q (q (w 0x63425e85a70142 0xe000803b0006 0x277c45085630381 0x18ac736403b92de) (w 0x111c19986ed0076 0x168c6c7886d1ce2 0xee1d283a90a86 0x363c1a189071471)) (q (w 0x194506803b027a 0xee25885c5019e 0x2832028c5a31101 0x14416e86b9120e) (w 0x2f6201dc03b00ca 0x1cc46718a07130e 0x1a65318801075a 0x30c0b3831d0055))) (q (q (w 0x1ecc4038d890d6a 0x263401086331002 0x1b1c33e896b12aa 0x1a424b86d10d8a) (w 0x634409844b1012 0x281c4c387e08057 0x1a65318c2b19c6 0xd5c1208a891525)) (q (w 0x111c264831908fe 0x1a424b86b514a6 0x1a8433986c50216 0x33e431788a50ca6) (w 0x4f42d380210126 0x1f7c43b8881109a 0x2d147254069831a 0x34fc4598af101ee)))) (q (q (q (w 0x78c0ab80210c56 0x1a422582dd027a 0x4001803b0056 0xee2d188528057) (w 0x11ea034c02b0006 0x56a035c5550a56 0x233c48e896904e2 0x338c19f806b048a)) (q (w 0x24c1d183ad0e72 0x1a946f2408d8042 0x286049807d12d2 0x93c0358ce10e71) (w 0x298c04680a1048a 0xb7441e885110a6 0x84401818d10ba 0x2be1488414811b))) (q (q (w 0x41405dc71d01c5 0xabc0bb875b0183 0x5f206bc8510f82 0x4e40e5842d0742) (w 0x37640b389bf0192 0x245433988a51186 0x1b4408180d7173e 0x2704125824703e2)) (q (w 0x214c0108093040a 0xb7441e88510f82 0x2154401818d10ba 0x40018069011a) (w 0x944021402b8056 0x22942d18dd30f96 0x1942d3802119f2 0xac0008003141a))))) (q (q (q (q (w 0x1f7201dc0030076 0x1b144b586d10c66 0x3624128821280d3 0x84046c80d1002) (w 0x223a06bc809002a 0x84c02140e383ea 0x3ac07183ab04a2 0x18bc45281e30ca6)) (q (w 0x38e2d38cf90126 0x213416e806f1759 0x38c423825103ea 0x406b80270042) (w 0xee01d802b0006 0x20f442b82690041 0xac01d8853082e 0x168c430402b8006))) (q (q (w 0x914670806a8077 0x21ac16e8bad09a2 0x22943398a63031a 0x401d80210a32) (w 0x2f441f8003100a 0x1464010406b8056 0x7d44358007010e 0x1ac43285a3004e)) (q (w 0x2184402800109ee 0x213c41f885f0006 0x21c14f40078056 0xb740108519040a) (w 0x217c402818d10d6 0x4431884f107e 0xc01580070076 0x2eac05a843a8007)))) (q (q (q (w 0x125c19e8317088a 0x1a943688d870d6a 0x91439883a30186 0x2fbc07289190ab6) (w 0x8427487b3100e 0x258c482843e800f 0x17c5ce89308057 0x24c2035c81315e6)) (q (w 0x1ac22d87750302 0x427484290056 0xa400080071026 0x1e40080211b12) (w 0x1ae5658a470829 0x1e00380a90001 0x1c7c0fe857f1c69 0x1dba037ca4f1002))) (q (q (w 0x293c2c2892d0416 0x4003806e810f 0x153462c8a10800f 0x30c17786fd042a) (w 0x362408a82510ea6 0x201c2e2802114ea 0x5440688010f66 0x2e7442c406f89ee)) (q (w 0x1b441c78497067a 0x8412880c30d4a 0x7cc40687b3100e 0x2004000806f1026) (w 0x1be0018007002a 0x153418b84db0dfd 0x30c35286fd0d6a 0x201c0108d8904a2)))))) (q (q (q (q (q (w 0x1bc25788010f66 0x1c00a880d0002 0x1c00a81fd0006 0xc5c6c940078006) (w 0x35200ac6a50d6a 0x9141d180150cfa 0x842948bef1232 0x2a037c4e90152)) (q (w 0x18cc00a83a301ea 0x4a4010809302ce 0xc03784e90056 0x6046a9400b8002) (w 0x2ef2037c4e90056 0x368206ac4af01fe 0x6c42688bb00de 0x1c00080030016))) (q (q (w 0x6e56e82608017 0x35b4037c35f1755 0x5cc5ce8afd0df2 0x6bc0378c4281c7) (w 0x254c5ce895f15fa 0x254c071406f89da 0xc52075c3ab1732 0x18cc0b381291442)) (q (w 0x3ac0c7801507c2 0x400180210126 0x4c52c84c0802b 0x13e411480e30456) (w 0x13b4037895315fa 0xc0108093002a 0x67456840138002 0x6c37c804900ea)))) (q (q (q (w 0xeac0b989530e2a 0x2ad453a83a30cca 0x44a98a95095e 0x16c2b588fe802b) (w 0x11045e6819d00c2 0x363437c83550092 0x71c26c829080b7 0x9441858657055e)) (q (w 0x8438a801b00b6 0x44a98a95156a 0x540c7800307da 0x840498a7509b6) (w 0x2c00984af0006 0x1643c340158002 0xa8202dcbcd0037 0x400984af002a))) (q (q (w 0x2e4c0fb40138016 0x368c0a84015888a 0x2e740704075979a 0x13dc00a80750092) (w 0x1f437e4015920e 0x944582854d10ee 0xeac01080e38126 0x1d200ac4db002a)) (q (w 0x1be401080930402 0x13dc1d5807582e6 0x13dc03a40eb8302 0x1a4c1bb40758302) (w 0xcb41b6834b07f6 0x1ad41c788c5092e 0x30d435286d1008e 0x130425b83ed00fa))))) (q (q (q (q (w 0x84049825101c6 0x540c080eb00ea 0x4c00580070852 0x16a00ac00309ee) (w 0x21c43e984451726 0x2f346d1801a80b7 0x38200dc8710fa6 0x3e40bd40758e2a)) (q (w 0x6c024807481d7 0x8404984af00b6 0x1c0058013002a 0xeac071401b8006) (w 0x1c26d80210036 0x22940ca401b8026 0x3ac12582471a32 0x1d9416e80471382))) (q (q (w 0x21c46c6888f00ea 0x24c25784bd0fa6 0x1a945ba86b480b7 0x94407184b700fa) (w 0x1aa4049805b0756 0x5400d84af0042 0x1c00180010026 0x2bf463340138016)) (q (w 0x13b403789530452 0x6e62c85c2802b 0x8aa02dc35f1756 0x1efc1af805b156a) (w 0x540c0855b12be 0x157c65c401592a6 0x11145c9805b8b9a 0x4a403c8bca80eb)))) (q (q (q (w 0x10441da82bc80f3 0x10b424685cd0042 0x742af826b060e 0xb440b282cf009e) (w 0x2ddc03a807902ce 0x22943de884109b6 0x19d44aa86730cc6 0xb7424e86791336)) (q (w 0x213200ec015109a 0x16a027c01500ea 0x257c61a8c071b42 0x255400e8181009e) (w 0x127433986750cc6 0x211c00a884d05ba 0x177c29d8c66802b 0x1594672401d8906))) (q (q (w 0x127433986631792 0x254c54a801d05aa 0x8142578ab5108e 0x213200ec021108a) (w 0x54422801d030a 0x2c00988471082 0x2e00380030002 0x24c5488cbd031d)) (q (w 0x4e1f5802108f6 0xfac5c9822d0041 0x241c26040158052 0x4c00a878901c2) (w 0x401483eb14fe 0xc541f3821a802b 0x1c6c61a81d30792 0x8ac1a9835f005e))))))) (q (q (q (q (q (q (w 0x12b455a8a2b13fe 0x1c0058014803b 0x29fc6a940158006 0x11146d083eb0332) (w 0xa6043884d1176 0x9fc0d38053068d 0xccc1cf86d70d2e 0x151c22b8453080a)) (q (w 0x266c4918da90b96 0x19ec33189a512aa 0x127433986750cf2 0xbc42682dd1aca) (w 0x21144208029108e 0x1c005801d002a 0x10a400085a7097a 0x89c2fa40078006))) (q (q (w 0x2e6ef89d31b5e 0x1f2c3c1899900b1 0x11bc2d1801590da 0x3a41ee4029888a) (w 0xab2027c2d51306 0x1b541618109039e 0x2a3c024827518f2 0x26642cc40538a0a)) (q (w 0x24c02780530f06 0x2c6c782050b46 0x257c01480210962 0x4010809300ca) (w 0x13e1f08aa48053 0x5600a845b0f05 0x6ea029c20902cd 0xc545c9844106fa)))) (q (q (q (w 0x1cf412280530252 0xb7400a8d291382 0x168c6c78881040a 0x12c402783150d82) (w 0xa403280210126 0xd2a014c003000e 0x1a6c606813906da 0x1b440b388fd17a6)) (q (w 0x2294461896b04de 0x24c128804300fa 0x374c43687cb0042 0x10a400085a70b46) (w 0xc003802901ae 0x11d2014c007141a 0x2a92027c9f101b6 0x161415d405987d6))) (q (q (w 0xc5c44b405b87d6 0x27c419e80f70c82 0x2c203ac3eb0886 0x11b418b88dd067a) (w 0x16203cc3150836 0x1e0018029000e 0x48c4af8c070371 0x91439d818708de)) (q (w 0x2fbc07285290302 0x255c05484e90016 0x6a005c0010042 0x19c1af89cd0c72) (w 0xac0c0895f0f8e 0x3dc035401b89d2 0x2ef40e3861f0a06 0x6c43184af040a))))) (q (q (q (q (w 0xc005802112ae 0x2e00388050002 0x2ac1f68c070f8d 0x4a4097825d0efe) (w 0x31c15785c28037 0x8412881810036 0x13e42888b468037 0x6c26d806f0a92)) (q (w 0x217c128807d0dfa 0x3ec1fc401b8042 0xad416c8139026a 0x270448785230562) (w 0x6c431820511f6 0x29d44ab82510eba 0x219442f87c50042 0x1dfc0a688628037))) (q (q (w 0x59c1dd88fd0252 0x230c010895704a2 0xb7424e8673114a 0x2c432801b10d6) (w 0x1c40280030002 0x28d2005c0070076 0x1cec5248ce11726 0x8144e08d29048a)) (q (w 0x8416e820d12ae 0x218c41f808710d6 0xcf427a401b803a 0x25540d38a4313da) (w 0x19cc33a86cf134a 0x21ac16e849d0d06 0x12f440285a7005e 0x6c432801d10c6)))) (q (q (q (w 0x1c0058059100a 0x38e2001c0030002 0x103c29885bf02aa 0x164407486f107c2) (w 0x13e44a98315168e 0x11442af853e800f 0x237c3f5400b952e 0x26dc20a401b87d6)) (q (w 0x2f1c58a86a28053 0x20345d187310482 0xe7c0da83fe805f 0x204c65a880c80cf) (w 0x134a035c8030e62 0x248c011408789b6 0x94c0448cfa8047 0xf0c3f640898fd2))) (q (q (w 0x2e2ae800a8157 0x9a058c3cf0e79 0x36e0fa80d780b2 0x2994071cb390629) (w 0x198c3398a9e81cb 0x3ae1ff828881d3 0x3d63fe80030f29 0x144435340fb87be)) (q (w 0x3fe1cc831481fb 0x3fe07f834d13a9 0x22d2084c1a30341 0x19ec28889231552) (w 0x1b32085cc830b36 0x27cc4e584450a22 0x1e9c3cd810b05aa 0xd9a085c7970f3e)))))) (q (q (q (q (q (w 0x20640fc881717aa 0x632088c8210f2e 0x6a45de405b80b6 0x37c5d64115835e) (w 0x4861898398823b 0xc5201ec03d0b79 0xfa411941238cce 0x4ce0008d6a824f)) (q (w 0x12c40728135814a 0x2204225811c81cb 0x374c2d1825110a6 0x47601084b10ba6) (w 0xea09cc5a30f45 0x6440728139023a 0x28ec2c4403b80ca 0x1b62072c1f50902))) (q (q (w 0xdfc297840b0b6a 0x11840728ca5069e 0x4d457e81eb03ea 0x3c4af87b481cb) (w 0x136c2e0411d8c26 0x161c1f18a9d082a 0x4d41ce83150746 0x1f4368806a828f)) (q (w 0x9444038081012e 0x1ae01087fd101a 0xe8c1e080190e61 0xd74035839d028e) (w 0x203412888070f66 0x200c22580210ffa 0x25e43da406b9026 0x2014072811d00d6)))) (q (q (q (w 0x1ae01d86130f2a 0x36204bc03b01c9 0x142c1ce81fb046a 0x17c2448a9106fe) (w 0x49c4f281290282 0x38461a827307e2 0x84007835902e2 0xc2206cc1350c26)) (q (w 0x15464787331172 0x20640e2809b01ee 0x1e5c40d882903f2 0x11ec09a40558042) (w 0x142a072c03b0137 0x22e43fb874708e6 0x152208ec34f0626 0x194c28882410986))) (q (q (w 0x7ec37e862f0a16 0x20463b807d11f2 0x220443b885d023a 0x476128834f0f5a) (w 0x1ce428581fb03c9 0xd3c18988b90fee 0x142c2888a9a824f 0x27044b481fb0986)) (q (w 0x55c42981270102 0x230c33a82dd069e 0x49e1288bad0ce6 0xa0c45c89791815) (w 0x49e010811d024e 0x2f447c870309a1 0x2294093879f109e 0x47416e8bad0ce6))))) (q (q (q (q (w 0x364010805504a2 0x39401d806b012e 0x20445c850e817b 0x2194447885703c6) (w 0x15407280bd0f4e 0xec035809701b2 0xf401dc0a50042 0xf1439e4055826a)) (q (w 0x290416e849f061a 0x4d42d18881118e 0x174c02a819100ca 0x4e401d80210962) (w 0x25e06e813480d7 0x30d423d83850b6d 0x288c4bc85450292 0xec309806b00aa))) (q (q (w 0xee00680a5026a 0x168c07f83ed0da9 0x4d401d800f0c26 0x1ae026888080ab) (w 0x2f66c785a30a3d 0xec010819100aa 0x156007861301c2 0xe5452f85170931)) (q (w 0x28a407c848d0ace 0x229433189231166 0x28a206cc6730cf6 0x194420e893904d6) (w 0x23bc15a812d036e 0x22c16b82d901b2 0x1d841b48b55011e 0x218442988c718ee)))) (q (q (q (w 0x4fc07187cb10da 0x363c2d18251040a 0x8401d81351ba6 0x4e402a819100ca) (w 0x64405e8dd280ab 0x15602a803b0042 0x3c51581ab0da9 0xec038408b8c26)) (q (w 0x15406e40bd80aa 0x9340db40d9826a 0xecc4df823d083a 0x392c49b8a6681c3) (w 0x20643fe80cb0192 0x34449c8a6681c7 0x38c0b28e4d0c56 0x34640c81f90ffa))) (q (q (w 0x125450e834107ed 0x248c379843114ba 0x194432a88c312de 0xb8c17080d101c2) (w 0x20a4289844b0e26 0x10e43dc804701b2 0xd6c40d81f91032 0x2074411881f1042)) (q (w 0x8430987fd0f6e 0x38e01d8055017a 0x160426184c70dc5 0xa2424a40e584a2) (w 0xec4491895501ff 0x2a7437d86f5076a 0x32c218411d8a92 0x10744528933016e)))))))) (q (q (q (q (w 0x3fa05bc08f026e 0x32e36287191206 0x32c46180b701dd 0x130c27084df036e) (w 0xd8417582e7023a 0x25c40985130896 0x2024402880304a2 0x1ecc403880b101a)) (q (w 0x25e01081350b4e 0xed41d889330691 0x11c09e86730c36 0x21545d682dd0dc2) (w 0x218c444870b1aea 0xc241a8810c816f 0x392a065c10514aa 0xe344b7844707b6))) (q (q (w 0x1f8c0b283b50c56 0x32c3b5846701f2 0x145426181c90be6 0x11c072858101c2) (w 0x243c04088770fbe 0x35443a38251040a 0x160c0eb81d48197 0x3dc06482af055a)) (q (w 0xb4c45988ef04ce 0x230c49c85f70ce6 0xb6406586510caa 0x21dc42e8b5505ae) (w 0x81412886131b62 0x186c42840c98042 0x32402682dd0976 0x8412886130d86)))) (q (q (w 0x21b403540c98872 0x2dc10280d30192 0xe2c12880d90872 0x38c04b86130042) (w 0x1ae01d8055017a 0xb7422580e905a1 0x155c06e888f016f 0x1ac4328d8d10ae)) (q (w 0x8405e80e3012e 0x1ae02a803b026a 0x1e9402680dd0f59 0x1e843cb87a70f3e) (w 0x4d402a806b0f2a 0x15605280210076 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031647),(1,1008919570590990367),(2,36271648864107700828045351),(3,1139547610694828251),(4,15101304862),(5,563013181447299101),(6,33),(7,14698537099),(8,5111763978252034913687305989480562),(9,5050916748231747758968175707029535),(10,38218469244230342015276947236169441294),(11,14161666199),(12,170157800778035604002375252347094693044241),(13,1121523315909550194),(14,1121525515335458930),(16,46),(17,1062223586178946012098683592736),(18,18777475346039407842486787209001435167),(19,121510666289266),(20,14698512534),(21,76171514199764863850594419),(23,61151262878702077612087610779134976014),(24,15100739608),(25,75264524660127114785833074),(26,673463562802440916150704545799),(29,16108052687),(30,1139547610359275727),(32,74962034932788728581177458),(33,560805281397808215825753889620395223695392),(34,62870046262691171625173126),(36,120960977182859),(37,76171182081769100989030417),(38,2535581007247792759326507889188896),(39,1121516715752243314),(40,138553901154419),(41,18136064199188913963876366),(42,131956429414432),(43,11806997150253881720864),(44,126458535723122),(45,1139547611097317490),(47,16912711741),(50,15435980858),(51,2434178864865911650498078105501768),(52,13023761647441990115342),(54,936862535705043083),(55,76473745627648023697580251),(56,1053968771340427378),(57,53199119357152700186869899),(58,66194370734529441240973343),(60,55499711196673488465041035570006319135),(61,309514329630174497402702463008),(62,1072086299564922611997035716622),(63,1139542662958678077),(65,15100780689),(67,127008760971369),(68,11142342383908612857873),(69,1035952173807689842),(70,72543149699350865264459823),(72,8296213653474466247241273599811609),(74,119857236664347),(76,1139547611097522380),(77,13893206130),(78,131951865233469),(79,1292601820317581372),(80,17115838884785441999624115487615746079),(81,1058472921126355058),(82,1892559),(84,1121528814071767155),(85,132506252435663),(86,16711999641),(87,136901547049110),(88,8892366595151383805968),(89,53199119357155448965939336),(90,132506654916777),(91,5050629505638896006474177167228954),(92,576914214040456032428866527264),(93,1121528813802946710),(95,1139547611097522321),(96,1121528813802946713),(97,8782530966035846037480816169443342),(98,139104395567134),(99,19647110820264355939172366),(103,9335137998015014060238),(104,579421828237216131722191822867),(106,9298280541963685781619),(107,126458669940850),(109,1139547610359119986),(110,1139547611030405234),(111,6510963002542203947807878729392159),(115,106394622720037812900724766),(116,95212095336201290183565344),(117,34712057846538332364166607396868133299494366806060),(118,708167596528753335715554918431),(120,990912328102027411),(121,60147638590538854070566944),(122,123159127212064),(125,15034073146),(126,61149295034321960945753504327458455586),(129,12987070831176561827872),(131,1139547611097522290),(132,1360219033223684131),(133,5132066196407250982662525256204318),(135,15089589791725851959306),(136,70730462464186948778319904),(137,1121528813870252146),(138,9187564043220945027206),(139,36574175444396339576037408),(140,9187564043225172942962),(141,1085494515131949201),(143,6678442016945168629896),(144,9335174029561348972757),(145,1671315),(146,1445699466153213966),(149,17614157433571938891911315331521527814),(152,139104932864114),(153,2031846),(154,2031823),(156,15435980830),(157,69517182640943952485113903),(167,309504657042841293923350167569),(169,940939013525403965817992208413),(174,10588791429714879569951),(175,1035951619890266128),(181,18136064199188363872485390),(182,8276094665860160089348510792810521),(183,41874860400153510006591727773377880090),(187,3925101312742167678799194081404364583195639833),(191,309514329630174494103362068497),(192,15571148935),(193,132506923425997),(196,139104932995279),(197,32156604310669429878189600942421055399524454105113),(199,542281209391555010140188172302),(200,15435980864),(204,120960977158258),(207,123709823811729),(210,2312459644815663473041492838440974),(211,194621209362531),(215,124804368777350),(216,990902972991135771),(221,1085497266796888209),(222,67707889381440897778180110),(223,1116976274834137118),(225,1121526615115620416),(230,1324114368224616454),(232,8302025745494313156753),(234,126455112851590),(236,1360215739990261774),(237,72541305209608670076461070),(238,9335065931620184891531),(246,8707709947697018126400),(250,139104932823154),(252,119851062648859),(265,34155954793723862473629710),(270,41875712484228992996991608041315025010),(273,309514329630138468605683499040),(283,43223045924703183296651290),(285,94902890714776554564698127),(287,9335106464016898244722),(303,100955857835763100998164497),(305,15101198366),(311,1022662088029581465168818470943),(317,1080992561818869790),(318,94909384761408148256284698),(324,63140865398124028221031242144504447048),(325,896344759624742151614636867626),(326,136903493304434),(327,15705358563),(336,136904768807138),(350,279805884528870633537433624608),(352,9335174030111239102689),(356,29319808793399880902377501),(370,2398346971400487780369),(374,927827290380279867),(381,1080985420631228560),(389,34155991687204313848209440),(399,1468229558448218118),(403,114859537981668596111482906),(408,1139543211641249949),(411,15100805277),(429,128647155802155),(432,623994323982499126950670753824),(433,8634004010904221769771),(435,557105359801759038414996586510),(437,12987070831177367224352),(463,36272091640008665385730100),(477,10551803340134145040398),(491,18943669410322057190275958781101072418),(494,1139543211104501917),(501,14698569842),(531,14351832620417824284678),(539,120410550648986),(540,128656753188978),(541,1058456975187476648),(558,15052993577442286829597),(563,15052993577442018426905),(568,124259512238194),(571,15101304989),(573,16711778418),(574,16980353181),(584,15100780697),(590,1441214007528095776),(592,16643940382),(599,15705333875),(600,15436898419),(601,1072086299564918101250582765585),(607,70727473587163584075661338),(608,542281209981927381692559122446),(610,309514329630138465305336471566),(626,13282196222757367775272),(627,4427745561524495081490),(638,13892476958),(639,126458938392782),(658,11806749435231946006560),(659,1085494517749325969),(670,2292177231887023076820097089806350),(674,123709823811791),(683,1080983764852793371),(685,139104932921525),(697,134155586650226),(699,124258908258418),(701,34155069282443883503108113),(717,279807093454649707523289243680),(724,1085491219147604110),(745,129207784661199),(746,71335294367430789385797746),(747,130875075059018910893596686),(761,15089887040847405711394),(763,3514655),(765,27808651491857247890653210),(776,16980386013),(777,1695879),(779,11142914397690499817514),(781,309520072249192106574746091552),(794,1135030266030170142),(803,3350823),(807,19647258394225192691089440),(809,3481903),(815,131951059410991),(817,3383611),(819,1745043),(830,3547457),(831,264946674421302465400494309390),(833,215512333041766),(838,3187015),(848,3481935),(852,16712007833),(860,2535585955985303143781221217329166),(862,1121528814205984976),(865,41875550224929795667250472380984057888),(871,3219811),(873,80273610948638),(874,1035908187906162790),(880,309514329630138468605683433504),(898,810742502202245148),(899,224308426063974),(901,1053922586415644778),(902,1062974317032202355),(903,1080984870673580113),(904,579423948580465089406480007313),(905,37782916774041237999403034),(906,15503999111),(918,132505983885488),(919,37782916774043986778521632),(936,123705326968862),(951,9187564043223227007144),(984,24181431293125797785845777),(986,80273610948666),(988,80273610948672),(989,11806208973589243494429),(993,981864992377716826),(995,1008886590141939808),(998,27808651527870649867649038),(1000,1053962164874338334),(1004,1116976276981882910),(1081,10134569024),(1100,119860592492571),(1101,9298280541963484111028),(1106,3383583),(1110,10552519480644684996622),(1117,5050916748228279694518374927654944),(1121,3383599),(1123,1035947767907999771),(1124,34156139369260888915304480),(1140,1085493969134780530),(1141,14020088509750529499165),(1142,309519165923712734181814820878),(1143,11806425149669892284448),(1144,2482463),(1145,119860996128883),(1147,13288808583),(1150,11142315338119512449038),(1151,594273483849566670856806195226),(1154,9298280541963484291187),(1157,132505379938511),(1159,14508844018487257410519054),(1164,1139543212648366288),(1165,1139544860908748956),(1169,3514721),(1170,1121528813870293106),(1172,29319845686888028321480733),(1177,3383643),(1178,3407841001077535926276414782881841),(1180,3416379),(1182,896338411952406284201147883550),(1183,1134987379708313724),(1187,29319845722916825407553568),(1189,6775072593529606585026371066912782),(1190,51683349887643250088689678),(1193,16980353243),(1194,3416445),(1199,1794195),(1201,9298280541963484373107),(1203,1085491219280551951),(1205,3383631),(1207,3416411),(1208,132506252443860),(1209,1080977167783157775),(1212,1204338),(1221,1080987619922919581),(1226,1139531664151781490),(1230,34156139261156903793066016),(1232,9298280541413661376627),(1233,1080977166776803392),(1234,3383659),(1235,94905289007684416478355482),(1236,11806208971939372072977),(1242,37783211921949166198521888),(1248,19647258394225192691040270),(1249,1085484072388919469),(1251,14697947250),(1262,109411771653779054783848495),(1263,3416427),(1272,14698070130),(1276,15101305051),(1281,103915929870492),(1283,16712081577),(1284,16644882547),(1286,126457662562382),(1289,16710967353),(1290,136905574187238),(1297,1121528264047370354),(1308,24181431311140196295327758),(1312,9298280541413661450355),(1314,8486484175187554713715),(1316,1121528813870252208),(1317,132506252378321),(1319,1121528813870030962),(1322,14295416946),(1329,126458133069938),(1336,12987052816778052313120),(1338,16712073369),(1340,1121528814071357554),(1344,37781330205425513064038426),(1345,15101198493),(1347,15237370936287136309265),(1349,309517654397557380915957006361),(1354,9335174029561348980940),(1357,34156139369243294849949728),(1362,15436759246),(1370,136904701657257),(1381,136905574195431),(1406,16980582581),(1409,15101173963),(1410,309519165813032273038830600224),(1420,1878069771875614780),(1428,37783396411922745173442592),(1432,1139547606466494494),(1436,1139547611030405333),(1447,1008921229322182800),(1450,19647258443765338347929626),(1472,120410080518298),(1481,14832853149),(1482,1139539913106366621),(1484,16711999657),(1486,1892487),(1487,11806479192865622130720),(1492,1135026959375114270),(1493,1139539913106604205),(1494,11806479192865622065184),(1500,96718677547955175890878481),(1502,1121528813870399654),(1506,113259361722383),(1507,13577312602188029493265),(1510,131951865233435),(1514,113253993013263),(1517,98967590600734),(1519,1139547611097038878),(1527,1139543212648366256),(1528,12322906976431257542726),(1533,2957607),(1535,129208119345182),(1536,123709286916241),(1539,1058466873409249419),(1542,12987016787981905813536),(1545,1085466478122246174),(1550,13355929156955920621615),(1551,15771574302),(1555,129206643695786),(1561,10133684248),(1562,9298240006262598221958),(1579,127001244287006),(1586,98967590625448),(1601,11806425149670160719904),(1602,1621361843598065703),(1604,2398328957001978265617),(1611,91284746525813397331984424),(1624,34458075608697675394416658),(1650,11585037196439035723823),(1652,6368958896100940945220405467365416),(1660,86441553765684210439553055),(1684,23878683284360327426474001),(1685,11142761224169368928294),(1688,1008927826593300624),(1693,8043708243427744768027),(1696,136905372786872),(1701,139104932765880),(1704,264946673867810079443064709137),(1730,86446239810682816666394656),(1732,113253590360079),(1734,1080992560945946667),(1735,128658296430698),(1739,981883686357368922),(1753,1085481873164558512),(1754,8117414155483744403483),(1757,86446239531406310368337942),(1766,1135035757279698987),(1769,131956831314032),(1798,119857236893723),(1829,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4d2035c6c30f8d 0x25e0528055007a 0x1b5205ec0a51ba5 0x184c007895f0b46) (w 0x168c5d688808193 0x36ea065c8a50ce6 0x101c1e2841501ee 0x29044d08a15093e)) (q (w 0x94406581350042 0x8403280c90322 0x29405e809700aa 0x2f605280dc812f) (w 0xec14780970115 0x11dc02f87128117 0x144c5118545088a 0x20841ad882903f2))) (q (q (w 0x2f401087fd1046 0x4d401d8055012e 0x2c646e640c98116 0xd846418b550cea) (w 0x11dc2bc805f012a 0x288c2a28a15088a 0x2f40108251026a 0x4d401d8055012e)) (q (w 0x23aa065c0c90116 0x11143c387190af2 0x15140418663142a 0xb74511874105a2) (w 0x155c42b888f1aa2 0x32c4068d8d1106 0x2f4010808b0192 0x4d401d8055012e)))) (q (q (q (w 0x22e27e8055814a 0x130c0e68bfb1909 0x193c0ef8335003e 0xb7454d899d1382) (w 0x22c05e87ad04f6 0x1e9c3d28251040a 0x169c02a87950f2e 0x34010803b026a)) (q (w 0x7c0c48050803f 0x8ec5d6403b826a 0x112c35c80df01d2 0x168c463886110a6) (w 0x19401d819105ba 0x12c409a80210ba6 0x4d40c4801e8077 0x545c980f080a3))) (q (q (w 0xefc1a6839d0102 0x218440f86d50246 0x3c2d188091102 0x3e028801f0c26) (w 0x21844298205016d 0x363c4048881118e 0x14400781910b46 0x29409a80210076)) (q (w 0x560c1809a801f 0x156007803b803e 0x5e00b82a70aed 0x2bc14e85b90ae5) (w 0x14440ea8551002e 0x1c8c1b58289140e 0x12cc00c83b70da2 0xda41df806d0e62))))) (q (q (q (q (w 0x112c21c87b508f6 0x1ff440288131006 0x184c2d387b3100e 0x840288071051e) (w 0x7c09a8055001e 0x35440368746802f 0x20a442e893f1112 0x131465887cc8033)) (q (w 0x344399808502fe 0x20643dc844b00da 0xda440e881b03f2 0x10e423d83bf0032) (w 0x14402a8071002e 0x4d4309801f001e 0x2144e0408b8042 0x1b44e18739048a))) (q (q (w 0x21543e18d97040a 0x12fa042c3bf0626 0xe7204bc70b00da 0x2a0404082451b66) (w 0xefc04b820500a6 0x281c042405385ba 0x22c16e8053027a 0x10e423d83bf0032)) (q (w 0x1540388a79002e 0x8409a861300a2 0x3e052800f003e 0x7c00a80178272) (w 0x93c04089c0802b 0x1b41a8872b073a 0x10e423d890b0da6 0x3a46728267051a)))) (q (q (q (w 0x1eb4038863505ba 0x1e94102801700a2 0x7c0108613002a 0x3c3cb8795026a) (w 0x2a0c3c1400f814a 0x168c42988810016 0x2ac1e1803d00ca 0x29409a801f001e)) (q (w 0x1b41728730802b 0x2a0c3da805f012a 0x184c3fe843908f6 0x4d401d80ab0786) (w 0x8400a8051001e 0x8dc04b4017803e 0x17c04a85a9048a 0x11ec5418b030e5a))) (q (q (w 0x2ac00b8439093e 0x8430980510076 0x7c00783c3026a 0x7c1e18263002a) (w 0x3192007c00d001e 0xd7c28582111732 0x1bc0c0855b0f72 0x207c0e183ed000e)) (q (w 0x3c40b818f0b46 0x11f45ca40158002 0x2e6457e843b002f 0x28e42d1833d103e) (w 0x205c00a81f9037a 0x56000881b001e 0x12c0ce80450e65 0x18c02e8b81086e)))))) (q (q (q (q (q (w 0x70c283850b0e1a 0x2e7461a835f14ea 0x63c2d1881f07da 0x5441484c51032) (w 0x206c4d18bd50002 0x8407d8797102e 0x301c3694015801e 0x7e237895f0033)) (q (w 0x1b4c501807305e9 0x1114288895f0bbe 0x67416d89290b36 0x2045e2801f0eda) (w 0x1bc0c0855b1296 0xeac2d187a3000e 0x3ec128879f0f36 0x2cc200fc00f0006))) (q (q (w 0xee276847d172a 0x156c5cc801717b5 0xb243b640178076 0x25ac00f879d002e) (w 0x1e8c0218a751186 0x1eac128878f0b46 0x1e7c3cd83ab022e 0x5400180fb0f4e)) (q (w 0x1db200bc00f0042 0x111422d895f0032 0x136c4918181181a 0x2c143d1867b0f3a) (w 0x1eb42d18bad0dc2 0x1e7c1d58251002e 0x54001879b0f4e 0x56007802101f6)))) (q (q (q (w 0x7d40e1801d0ba9 0x130200bc00f01b6 0x131440c801987d6 0x2f5400080171052) (w 0x1e5c40b881b1346 0x3c01087fd1046 0x8c3ce4017802a 0x1eb45d686e10cf6)) (q (w 0xeac12881330216 0x1e6c3d3879f17fe 0x5400b80030f2a 0x24d200ac00f0042) (w 0x110448788ff00c2 0x1241aa819d0362 0x13041f6835b0f72 0x205c40d8bd51046))) (q (q (w 0x48418a8953001e 0x1c543cb8001002a 0x168c40f8a75156a 0x12bc3cb80010042) (w 0x19fc40c4017802a 0x76007881703f2 0x5a42be82e1013d 0x40a00fc10f0be6)) (q (w 0x2322011c46700d2 0x7c0114025804a 0x2e740358755008e 0x924012895f14ea) (w 0x20a428988ed049a 0x168c40f801d002e 0x268c000802117aa 0x1e5c40b881b1042))))) (q (q (q (q (w 0x3d43db881d1046 0x325a00bc00f002a 0x14323830b056a 0x94420f842308ce) (w 0x1404382bc800b 0x12bc4a98a9506d2 0x7e0e383ab022e 0x145426a80050171)) (q (w 0x1e745f889dd062e 0x1d2c69581c7003e 0x29d4461896b134a 0x1eb42d187a30086) (w 0x45c128804d0f56 0x1e941d58021040a 0x1e843cd87a70f3e 0x3d400b80030f1e))) (q (q (w 0x160078015095e 0x268c5ea80190039 0x208c40b881b1042 0x1400780150006) (w 0x42c3d540178042 0xeac02681170f5a 0x1e6c3d3879f0f4a 0x5c3ca87a10f2e)) (q (w 0x3c00a80050042 0x3c1b18800800b 0x541768b54802b 0x5e00788011a76) (w 0xb743c1857b02bd 0x9c0cf40198016 0xeec3bb401d9446 0x3c3fe879717aa)))) (q (q (q (w 0x19cc29285c2803f 0x1cf42a68a8709b6 0xf8403e8c010dfa 0x2a9404982510746) (w 0x207c43689f9093e 0x168c6e98a0d0f46 0x8400780051412 0x1cc41d7808c8047)) (q (w 0x3c40688011012 0x8c02c40258042 0x3b43cb4023801e 0x1cca01dc00f0ffa) (w 0x18bc329801d0112 0x205c40f803b0b46 0x8400780051046 0x2a9201ec1330046))) (q (q (w 0x644408b39148a 0x28344048853118e 0x1400785a31ba6 0x3c00e80248033) (w 0xf40998023000a 0x14007801c804b 0x8c099803d0032 0x3c44c816e8087)) (q (w 0x1cf40a78880808b 0x7d40228213118e 0x6401280270e1e 0x197c0118133007a) (w 0x3c0108043178a 0x223c16e80a0808b 0x7d4438884710f6 0x3c013870f008a))))))) (q (q (q (q (q (q (w 0x4cc01e8019004a 0x84021865f0046 0x1c3c5e282128033 0x168c1288027003a) (w 0x643d1879b0f4e 0x140118133007a 0xf5a00cc021001e 0x20c0df876d05b6)) (q (w 0x1caa00ec78f0ea2 0x1e7400e8bc50a7a 0x307c020825118ae 0x1e543cb879b0b3e) (w 0x1400787ab0f4e 0x840008019097a 0x27e41e5849e803b 0x164448d40238052))) (q (q (w 0x17c13e40259802 0x257c3dc81dd06be 0x1ff43cb8777025e 0x1844012849e8053) (w 0x2064005882915fa 0x1ff45ce81c30052 0x7b2012c0830eee 0x159416a8c1d0a22)) (q (w 0xb4c1688367134e 0x277c012835b1042 0x1ddc315812f1272 0x1e5c40b8bd5003e) (w 0x20c245800f0ffa 0x257c4fc81d0803f 0x3f42ef40258106 0xb5402f82e90c22)))) (q (q (q (w 0x31c33982b1093a 0x22b404a86fd114a 0x1e546c487750186 0x12f400787b3100e) (w 0x4ac21a402984a2 0x23c41e877b1c96 0xf600788ad0126 0xcf457e8bab0875)) (q (w 0x2400584350f5a 0x159c01e879d0eda 0x198c49982cf04d6 0x19cc0d18203114a) (w 0x13dc1288c8316aa 0x14c42ef40099c1a 0x17c57e86110e0a 0xa400482d505b6))) (q (q (w 0xc45cc85a7004a 0x2600f8083015a 0x27e424f87111801 0xd9a005c005001e) (w 0x3624401880b012a 0x2152014c00f0f2a 0x81445287a519f2 0x9446418b550ce6)) (q (w 0x1df40498366807b 0xf416d876d0f0a 0x2c00b80291c1a 0x20c00f82510012) (w 0x1400e80210032 0x109c18f87b08013 0xdc27286db0d1a 0x29c01a8bc70072))))) (q (q (q (q (w 0xebc54386090de6 0x1edc3cb88170e66 0xba005c00f0ffa 0x1a9437e825f11e2) (w 0x200439880c3075e 0x643d988070f2a 0x5e0078bc50cbe 0x7461a81af000d)) (q (w 0x7e23b8c06800f 0xa625382fb0945 0x2e744af801f000d 0x1532003c019000a) (w 0x19cc37988ef1426 0xc5c1c88d84803f 0xbe0078bc511e6 0x1e9439f8a871089))) (q (q (w 0x25ac01788fd000e 0x1c3c00f88a51186 0xa40cd84771316 0x197c5e2800b002e) (w 0x3c05680310012 0x742d38019097a 0xa2a004c0050042 0x42449e826f002a)) (q (w 0xe8c00f88c3134a 0x44424f81a704a2 0x4c405180270d9e 0x3c00d86830e0e) (w 0x742d38019097a 0x2600480050042 0x2f5440c81a51041 0x2e00787fd0f2e)))) (q (q (q (w 0x94003865f03b5 0x844b987a7000a 0x5aa003c00f0012 0x8c5e6809d01ee) (w 0x1e9c40680050106 0x1c6c6800f12e6 0x97a00ac0210012 0x185c35286550bee)) (q (w 0xe8c00a87410bae 0x1c6c689f9093e 0x25cc3d38847000a 0x1e00780090042) (w 0x223c6a58611033d 0x1e1c17e8153055e 0x24e44118083013a 0x19cc315895512de))) (q (q (w 0x28c4068cf9114a 0x211c2ab83671106 0x215c007802112e6 0x14004801d0f4e) (w 0x1fa00ac0070032 0x2a0c44783150702 0x76c02b8bad1316 0x229433980150cbe)) (q (w 0x25cc003885719f2 0x203442387a70042 0x1400780091046 0xb447b4005801a) (w 0x2600084a0800f 0x111431a83eb0439 0x1eac3d682dd1652 0x43cf87970f2a)))))) (q (q (q (q (q (w 0xcc45ed4015801e 0x5411f8027132a 0x1244007800917fe 0x1400081330236) (w 0x2f6c00380b28013 0x40401f811f1826 0x14099811b0012 0xe8c07940078002)) (q (w 0xcc45ed8527016a 0x8fc01387d1132a 0x262cf8c1f002a 0xcdc3cf87d90f56) (w 0x14099800f0f36 0x4cc5ce80070002 0x3c004879a800f 0x1f6409987ab000a))) (q (q (w 0x1c0c981970f3e 0x1e0998b9d0002 0xb5416e83dd0f59 0x315c52a82051a52) (w 0x1eac00281050b3e 0x3c3cd81330f2a 0x1c39587970042 0x230c0ec40098002)) (q (w 0x6fc4d48c1f0ce6 0x1cac0108bc50012 0x43cb87ab000e 0x27c47064007801e) (w 0x12542f9845c8013 0x29c417e85b30566 0x91c12589230ce6 0xb445aa86690cc6)))) (q (q (q (w 0x1cac3a8879f0012 0x315c08282051a52 0x1e843c787ab0b3e 0x1db416d800f0f36) (w 0x2600087950f2e 0x664020844501cd 0x81416881291c1a 0x307c331892318ae)) (q (w 0x1eec339867b0b3e 0x840998009037e 0x1eac003876d05b6 0x3c00087970f2a) (w 0x3c0014001801a 0x1e16280ba8007 0x400282c50181 0x50c43980788013))) (q (q (w 0x44410401587d6 0x543bb8145134e 0x18ac31789390d42 0x1ff403a812902ce) (w 0x25e45318bd5102e 0x207c2d1805b1052 0x3c0108003000a 0x107c07540158002)) (q (w 0x125419383a50752 0x131449c89550d8a 0x18ac452813b0896 0x5401d81f91032) (w 0x150c2d1805b1052 0x20743fe85a7000a 0x1d545ea881b102e 0x84001881f0012))))) (q (q (q (q (w 0x13fa004c001001e 0x1400783e11496 0x2c200ac00f154a 0x33c44084ff1772) (w 0xd9c45288790ce6 0x5442988c719f2 0x168c049881f1012 0x1400784b1141a)) (q (w 0x5e06b88e8802b 0x3c0108005002a 0x30cc00340098012 0x271c36940078e96) (w 0x4002805b0022 0x62a008c00f12f2 0x248c33982470496 0x4a433486631502))) (q (q (w 0x814133804f059a 0x4414787a508e2 0x1c3cd87a10f1e 0x16c3d682dd0042) (w 0x3c3d1879f0b46 0x1e5c3ca8001000a 0xe9403340118012 0x2a2c4da8423083e)) (q (w 0x5616e807b0446 0x108c20f8521073d 0x91c4a3872f0c36 0x14440dd401985ba) (w 0x2eb42e7872b048a 0x1b1c33e89551772 0xac400c81770da2 0x150c27b8015056a)))) (q (q (q (w 0x5616e87a10f1e 0x1ec4da841f09cd 0x64674401b85ba 0x33400d82b50562) (w 0x1f441028ce50bf6 0x2ea407480150f4a 0x1eb416e80110f3a 0x1e7c2d1805b14c6)) (q (w 0x1e5c3d087950b4e 0x1c3d1800f0f36 0x1400080090042 0x1c09c8016800f) (w 0x1e0048005001e 0x34c461381b11299 0x2fbc1228099169e 0x3c05f84e91232))) (q (q (w 0x2f5400280a9000a 0x40038021001e 0x45438682a08013 0x131440c895f0056) (w 0x70c0c086bd0746 0x46002882909d2 0x59c048810302d9 0x90c32a85f71246)) (q (w 0x12bc1ad8bbd038e 0x20a435487550022 0x205c40d8bd50012 0x1427487b7103a) (w 0x4003802101f6 0x2a004c003001e 0x12f4002800f0066 0xc40b881b0026)))))))) (q (q (q (q (w 0x1400780090042 0x1dba001c0070002 0x156c50382c10a6e 0x36d43d8400989d2) (w 0x45444d831700ee 0x1dbc20987330336 0xf3c333840d057e 0x2b2c50389050746)) (q (w 0x128c24f89711a82 0x13a43548963173a 0x205c00280030012 0x2e0008007001e) (w 0x32240b4815d0e6d 0x105420980f7062e 0xe8c1e78967055e 0x258c24f8d41120a))) (q (q (w 0xc0048021001e 0x2c0028001000e 0x249452581128013 0x1c00080030012) (w 0x3145ef4003800a 0x301c08a4009800a 0x1db4274818112be 0x1e7c45d845b0c6a)) (q (w 0xc5c092400b8f5a 0x259c1578413173e 0x127c6a089050746 0x1eb406a89630016) (w 0x1c00280210012 0x1e6c3cb87950002 0x2922004c00f0006 0x34a43958c130232)))) (q (w 0x81408387ad05ba 0x2462b8a4f0042 0xc3ca87970f36 0x4002800f000e) (w 0x1a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h59 h91 h95 h97 h100 h107 h108 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4053 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,(R u34 Z2135 34),Z3357⟩,⟨⟨Z300,Z4157,Z300,Z300⟩,(R u18 Z1299 18),Z2377,Z3632⟩,⟨(R u91 Z546 91),(R (R Z1631 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z787,(R u98 Z1943 98),Z2978,Z3953⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4074 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),Z2240,Z3446⟩,⟨(R (R Z352 u79 79) u87 87),(R u95 (R u91 Z1372 91) 95),(R (R Z2483 u108 108) u111 111),Z3684⟩,⟨(R Z613 u108 108),(R u107 Z1789 107),Z2773,Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨(R u1 Z408 1),(R u91 Z1428 91),(R u59 Z2602 59),Z3745⟩,⟨Z651,Z1860,(R Z2805 u114 114),Z3914⟩,⟨(R u82 Z907 82),Z2041,(R (R Z3121 u108 108) u123 123),Z3997⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4135,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1230 u87 87) u96 96),Z2357,Z3582⟩,⟨(R u65 Z450 65),Z1507,Z2654,Z3800⟩,⟨Z722,(R Z1899 u97 97),Z2922,Z3934⟩,⟨(R u18 Z981 18),(R u107 Z2091 107),(R Z3229 u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4059 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R u98 Z2152 98),Z3392⟩,⟨⟨Z310,Z4161,Z310,Z310⟩,(R u18 Z1306 18),Z2381,Z3639⟩,⟨(R u107 (R u91 Z558 91) 107),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3854⟩,⟨Z793,Z1955,Z2995,Z3958⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4078 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),Z2276,Z3460⟩,⟨Z387,(R u91 Z1381 91),Z2488,Z3697⟩,⟨Z618,(R (R Z1795 u97 97) u100 100),Z2781,Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,(R u59 Z3073 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4111,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1186,Z2331,Z3517⟩,⟨(R u1 Z420 1),Z1440,(R u59 Z2614 59),Z3760⟩,⟨(R (R Z668 u79 79) u93 93),Z1875,(R (R Z2881 u55 55) u64 64),Z3918⟩,⟨Z924,Z2051,(R (R Z3198 u61 61) u64 64),Z4003⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1242,Z2362,Z3595⟩,⟨(R Z483 u2 2),Z1514,Z2678,Z3808⟩,⟨(R (R Z749 u31 31) u47 47),Z1905,Z2932,Z3938⟩,⟨(R u82 Z997 82),Z2100,Z3320,(R Z4022 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4063 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,(R u107 Z2211 107),Z3417⟩,⟨⟨Z318,Z4165,Z318,Z318⟩,(R u82 Z1323 82),Z2453,Z3651⟩,⟨Z575,(R u34 (R Z1729 u2 2) 34),Z2753,Z3860⟩,⟨Z797,(R (R Z1983 u47 47) u55 55),Z3003,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),(R (R Z2299 u47 47) u61 61),Z3465⟩,⟨Z399,Z1406,(R (R Z2538 u97 97) u114 114),Z3725⟩,⟨Z622,(R u34 Z1803 34),Z2788,(R Z3902 u93 93)⟩,⟨(R u18 Z887 18),Z2025,(R u59 Z3080 59),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4125,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,Z2339,Z3538⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3764⟩,⟨Z695,Z1882,(R (R Z2906 u119 119) u128 128),(R Z3922 u87 87)⟩,⟨(R u91 Z952 91),(R Z2058 u100 100),Z3220,Z4008⟩⟩,⟨⟨⟨Z275,Z4145,Z275,Z275⟩,(R u91 Z1265 91),Z2367,Z3613⟩,⟨(R Z509 u66 66),Z1545,(R (R Z2696 u100 100) u114 114),Z3823⟩,⟨Z779,(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125),Z3942⟩,⟨(R u82 Z1009 82),Z2109,Z3327,(R Z4028 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4069 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1081 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3432⟩,⟨Z333,(R u82 Z1332 82),(R (R Z2460 u47 47) u64 64),Z3668⟩,⟨Z588,Z1752,Z2761,Z3873⟩,⟨Z821,(R (R Z2005 u111 111) u119 119),(R Z3015 u114 114),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,Z1126,Z2320,Z3491⟩,⟨Z403,Z1413,(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨Z632,(R u34 Z1813 34),Z2795,Z3908⟩,⟨(R u82 Z901 82),Z2031,Z3112,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1202,Z2344,Z3553⟩,⟨(R u65 Z443 65),Z1502,(R (R Z2646 u119 119) u123 123),Z3774⟩,⟨Z718,Z1892,Z2912,Z3928⟩,⟨(R u18 Z971 18),Z2064,(R (R Z3224 u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,(R u18 Z1290 18),Z2371,Z3617⟩,⟨Z513,Z1617,Z2706,Z3830⟩,⟨Z783,(R u98 Z1932 98),Z2965,Z3947⟩,⟨Z1021,(R u34 Z2125 34),Z3339,(R Z4032 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4055 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1037,(R u34 Z2137 34),Z3372⟩,⟨⟨Z307,Z4158,Z307,Z307⟩,(R u18 Z1302 18),Z2378,Z3633⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z789,(R u98 Z1944 98),Z2989,Z3955⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4075 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2241,Z3452⟩,⟨Z353,(R u95 (R u91 Z1373 91) 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3686⟩,⟨(R Z614 u108 108),(R u107 Z1790 107),Z2776,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R u63 (R u59 Z3029 59) 63),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4108,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R u1 Z411 1),(R u91 Z1429 91),(R u59 Z2603 59),Z3756⟩,⟨Z653,Z1866,Z2859,Z3915⟩,⟨(R u82 Z910 82),Z2045,(R (R (R Z3122 u108 108) u123 123) u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1232 u87 87) u96 96),Z2358,Z3589⟩,⟨(R u65 Z452 65),Z1509,Z2664,Z3801⟩,⟨Z723,(R Z1900 u97 97),(R u59 Z2926 59),Z3935⟩,⟨(R u18 Z983 18),(R u107 Z2093 107),Z3317,(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4060 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,(R u98 Z2160 98),Z3395⟩,⟨⟨Z314,Z4162,Z314,Z314⟩,(R u82 Z1316 82),Z2435,Z3641⟩,⟨Z565,(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3855⟩,⟨Z794,Z1958,Z2997,Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4079,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z2283,Z3462⟩,⟨Z391,(R u95 (R u91 Z1384 91) 95),Z2512,Z3703⟩,⟨Z619,(R u34 Z1800 34),Z2782,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,(R u59 Z3074 59),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4112,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1187,Z2332,Z3519⟩,⟨(R u1 Z421 1),Z1455,Z2623,Z3761⟩,⟨(R (R Z670 u79 79) u93 93),Z1877,(R (R Z2883 u55 55) u64 64),(R Z3919 u79 79)⟩,⟨Z936,Z2052,(R (R Z3199 u61 61) u64 64),Z4005⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1254,Z2363,Z3596⟩,⟨Z486,Z1515,Z2680,Z3809⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1906 34),(R Z2937 u61 61),Z3939⟩,⟨(R u82 Z1000 82),(R u107 Z2102 107),Z3321,(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4064 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1070 u87 87) u93 93),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3422⟩,⟨⟨Z320,Z4166,Z320,Z320⟩,(R u82 Z1325 82),(R (R Z2456 u47 47) u64 64),Z3661⟩,⟨Z581,(R u98 Z1739 98),Z2755,Z3861⟩,⟨Z814,(R (R Z1984 u47 47) u55 55),Z3004,(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1119 82),(R (R Z2300 u47 47) u61 61),Z3467⟩,⟨Z400,Z1407,(R (R Z2539 u97 97) u114 114),Z3726⟩,⟨Z628,(R u34 Z1810 34),Z2789,(R Z3903 u96 96)⟩,⟨(R u18 Z891 18),Z2026,(R u59 Z3081 59),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,Z2341,Z3540⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3765⟩,⟨Z700,Z1886,(R (R Z2907 u119 119) u128 128),(R Z3924 u93 93)⟩,⟨(R u91 Z963 91),(R Z2059 u100 100),Z3221,Z4009⟩⟩,⟨⟨⟨Z276,Z4147,Z276,Z276⟩,(R u91 Z1277 91),Z2368,Z3614⟩,⟨(R Z510 u66 66),Z1546,(R (R Z2697 u100 100) u114 114),Z3826⟩,⟨Z780,(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125),(R Z3943 u87 87)⟩,⟨(R u82 Z1010 82),(R Z2115 u97 97),Z3328,(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4070 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3434⟩,⟨(R (R Z347 u79 79) u87 87),(R u82 Z1334 82),(R Z2461 u64 64),Z3670⟩,⟨Z590,Z1753,Z2762,Z3874⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2006 u111 111),(R Z3016 u114 114),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4101,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1132,(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z404,(R Z1418 u27 27),(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨Z633,(R u34 Z1814 34),Z2799,Z3909⟩,⟨(R u82 Z902 82),Z2034,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3991⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4131,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,Z2345,Z3559⟩,⟨(R u65 Z446 65),Z1503,Z2647,Z3793⟩,⟨Z719,Z1893,(R u59 Z2914 59),Z3930⟩,⟨(R u18 Z972 18),Z2071,(R (R Z3225 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨Z288,Z4154,Z288,Z288⟩,(R u18 Z1293 18),Z2374,Z3618⟩,⟨Z517,(R (R Z1628 u31 31) u64 64),Z2710,Z3831⟩,⟨Z784,(R u98 Z1936 98),Z2966,Z3949⟩,⟨Z1023,(R u34 Z2128 34),Z3341,(R Z4033 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4056 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1038,(R u98 Z2148 98),Z3380⟩,⟨⟨Z308,Z4159,Z308,Z308⟩,(R u18 Z1303 18),Z2379,Z3635⟩,⟨(R u107 (R u91 Z548 91) 107),(R u34 (R u1 Z1666 1) 34),Z2732,Z3850⟩,⟨Z791,(R u98 Z1948 98),Z2992,Z3956⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4076 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),Z2242,Z3456⟩,⟨Z377,(R u91 Z1375 91),(R (R Z2485 u111 111) u128 128),Z3688⟩,⟨(R Z615 u108 108),Z1791,Z2778,Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z2013,(R u59 (R (R Z3042 u27 27) u43 43) 59),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4109,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1182,Z2329,Z3505⟩,⟨(R u1 Z415 1),(R u91 Z1430 91),(R u59 Z2608 59),Z3758⟩,⟨(R (R Z665 u79 79) u93 93),Z1868,Z2875,Z3916⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2046,Z3177,Z3999⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1233 u87 87) u96 96),Z2359,Z3591⟩,⟨Z455,Z1510,Z2670,Z3803⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1901 u97 97),(R u59 Z2927 59),Z3936⟩,⟨(R u18 Z984 18),(R u107 Z2094 107),Z3318,(R (R Z4019 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4061 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R u98 Z2163 98),Z3397⟩,⟨⟨Z315,Z4163,Z315,Z315⟩,(R u82 Z1319 82),Z2446,Z3642⟩,⟨Z568,(R u34 Z1720 34),(R Z2751 u125 125),Z3856⟩,⟨Z795,(R (R Z1979 u47 47) u55 55),Z2998,Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),Z2285,Z3463⟩,⟨Z395,(R (R u91 Z1391 91) u123 123),Z2525,Z3704⟩,⟨Z620,(R u34 Z1801 34),Z2783,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,(R u59 Z3075 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4113,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,Z2333,Z3521⟩,⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),Z2630,Z3762⟩,⟨Z680,Z1880,(R (R Z2884 u55 55) u64 64),Z3920⟩,⟨(R Z941 u27 27),Z2053,(R (R Z3200 u61 61) u64 64),Z4006⟩⟩,⟨⟨⟨Z244,Z4141,Z244,Z244⟩,(R Z1259 u27 27),Z2364,Z3602⟩,⟨Z497,Z1516,Z2682,Z3813⟩,⟨Z777,(R u34 Z1910 34),Z2946,(R Z3940 u79 79)⟩,⟨(R u82 Z1007 82),(R u107 Z2103 107),Z3323,(R Z4025 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4065 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3424⟩,⟨⟨Z323,Z4167,Z323,Z323⟩,(R u82 Z1328 82),(R (R Z2458 u47 47) u64 64),Z3663⟩,⟨Z585,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2756,Z3866⟩,⟨Z816,Z1985,Z3007,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨Z146,Z4095,Z146,Z146⟩,(R u82 Z1120 82),(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨Z401,Z1411,(R u34 (R u18 Z2551 18) 34),Z3729⟩,⟨Z630,(R u34 Z1811 34),Z2793,Z3904⟩,⟨(R u18 Z894 18),Z2028,Z3091,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4128,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,Z2342,Z3542⟩,⟨(R u65 Z440 65),Z1500,(R Z2644 u123 123),Z3767⟩,⟨Z703,Z1887,(R (R Z2909 u119 119) u128 128),(R Z3925 u96 96)⟩,⟨(R Z966 u87 87),(R Z2060 u100 100),Z3222,Z4010⟩⟩,⟨⟨⟨Z277,Z4149,Z277,Z277⟩,(R Z1286 u93 93),Z2369,Z3615⟩,⟨(R Z511 u66 66),(R (R Z1547 u93 93) u96 96),(R (R Z2699 u100 100) u114 114),Z3827⟩,⟨Z781,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),(R Z3945 u93 93)⟩,⟨(R u82 Z1011 82),Z2117,Z3335,(R Z4030 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4071 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2235,Z3439⟩,⟨(R (R Z350 u79 79) u87 87),(R u95 (R u91 Z1368 91) 95),Z2476,Z3680⟩,⟨Z591,Z1765,Z2767,Z3875⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4104,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R Z2324 u111 111),Z3495⟩,⟨Z405,(R u91 Z1423 91),Z2594,Z3739⟩,⟨Z634,Z1852,(R Z2802 u114 114),Z3912⟩,⟨(R u82 Z903 82),Z2039,(R (R Z3119 u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,Z2354,Z3560⟩,⟨(R u65 Z447 65),Z1504,Z2652,Z3794⟩,⟨Z720,Z1894,(R u59 Z2915 59),Z3931⟩,⟨(R u18 Z973 18),Z2083,(R (R Z3226 u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨Z289,Z4155,Z289,Z289⟩,(R u18 Z1296 18),Z2375,Z3619⟩,⟨(R (R Z536 u27 27) u43 43),(R (R Z1629 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3832⟩,⟨Z785,(R u98 Z1937 98),Z2972,Z3951⟩,⟨Z1025,(R u34 Z2131 34),Z3351,(R (R Z4050 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4057 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1039,(R u98 Z2151 98),Z3382⟩,⟨⟨Z309,Z4160,Z309,Z309⟩,(R u18 Z1305 18),Z2380,Z3637⟩,⟨(R u107 (R u91 Z554 91) 107),(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3852⟩,⟨Z792,(R u98 Z1949 98),Z2994,Z3957⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4077 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),(R Z2247 u43 43),Z3458⟩,⟨Z378,(R u95 (R u91 Z1379 91) 95),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3690⟩,⟨(R Z616 u108 108),(R u107 Z1792 107),Z2779,Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),Z2014,Z3071,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z194,Z4110,Z194,Z194⟩,Z1184,Z2330,Z3506⟩,⟨(R u1 Z417 1),Z1436,(R u59 Z2609 59),Z3759⟩,⟨(R (R Z667 u79 79) u93 93),Z1874,(R (R Z2880 u55 55) u64 64),Z3917⟩,⟨Z917,Z2047,Z3197,Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,Z2361,Z3594⟩,⟨Z463,Z1513,Z2671,Z3806⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1903 u97 97),(R u59 Z2928 59),Z3937⟩,⟨(R u18 Z985 18),Z2096,Z3319,(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R Z2166 u108 108),Z3399⟩,⟨⟨Z317,Z4164,Z317,Z317⟩,(R u82 Z1322 82),Z2448,Z3644⟩,⟨Z574,(R u34 Z1723 34),(R (R Z2752 u119 119) u125 125),Z3857⟩,⟨Z796,(R (R Z1982 u47 47) u55 55),Z3001,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1114 82),(R (R Z2297 u47 47) u61 61),Z3464⟩,⟨Z398,Z1394,(R (R Z2537 u97 97) u114 114),Z3706⟩,⟨Z621,(R u34 Z1802 34),Z2787,(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R u59 Z3079 59),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4124,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1190,Z2338,Z3536⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),Z2636,Z3763⟩,⟨Z694,Z1881,Z2897,Z3921⟩,⟨(R u91 Z951 91),Z2057,(R (R Z3201 u61 61) u64 64),Z4007⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4143,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u91 Z1264 91),Z2365,Z3604⟩,⟨Z498,Z1525,Z2691,Z3816⟩,⟨Z778,(R u34 Z1916 34),Z2948,Z3941⟩,⟨(R u82 Z1008 82),(R u107 Z2106 107),Z3325,(R Z4026 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4067 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3427⟩,⟨Z330,(R u82 Z1329 82),(R (R Z2459 u47 47) u64 64),Z3665⟩,⟨Z587,Z1746,Z2757,Z3868⟩,⟨Z818,Z1991,Z3010,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨Z158,Z4097,Z158,Z158⟩,(R u82 Z1121 82),Z2307,Z3489⟩,⟨Z402,Z1412,(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨Z631,(R u34 Z1812 34),Z2794,Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),Z2029,(R Z3097 u64 64),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4129,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,Z2343,Z3543⟩,⟨(R u65 Z441 65),Z1501,(R (R Z2645 u119 119) u123 123),Z3773⟩,⟨Z715,Z1888,(R (R Z2910 u119 119) u128 128),Z3926⟩,⟨Z970,(R Z2063 u100 100),Z3223,Z4011⟩⟩,⟨⟨⟨Z281,Z4151,Z281,Z281⟩,Z1288,Z2370,Z3616⟩,⟨Z512,(R (R Z1548 u93 93) u96 96),Z2700,Z3829⟩,⟨Z782,(R u34 Z1924 34),(R (R Z2964 u123 123) u125 125),(R Z3946 u96 96)⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3337,(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4073 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2236,Z3445⟩,⟨(R (R Z351 u79 79) u87 87),(R u91 Z1370 91),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3682⟩,⟨Z612,(R Z1770 u43 43),Z2768,Z3877⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z406,(R u91 Z1424 91),(R u59 Z2596 59),Z3741⟩,⟨Z643,Z1854,(R Z2804 u114 114),Z3913⟩,⟨(R u82 Z906 82),Z2040,(R (R (R Z3120 u108 108) u123 123) u128 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4133,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1229 u87 87) u96 96),Z2356,Z3561⟩,⟨(R u65 Z449 65),Z1506,Z2653,Z3799⟩,⟨Z721,Z1898,(R u59 Z2916 59),Z3932⟩,⟨(R u18 Z974 18),(R Z2088 u43 43),(R (R Z3227 u125 125) u128 128),Z4015⟩⟩,⟨⟨⟨Z293,Z4156,Z293,Z293⟩,(R u18 Z1297 18),Z2376,Z3620⟩,⟨(R u107 Z542 107),(R (R Z1630 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z786,(R u98 Z1942 98),Z2977,Z3952⟩,⟨Z1027,(R u34 Z2132 34),Z3352,(R Z4051 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
